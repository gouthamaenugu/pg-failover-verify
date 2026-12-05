import unittest
from unittest.mock import Mock, patch

from pg_failover_verify.kafka_client import Record
from pg_failover_verify.live import SOURCE_TERMINAL, capture_sink, consume, produce
from pg_failover_verify.reconciler import canonical_json, terminal_offsets_digest
from pg_failover_verify.wal_capture import WalChange, WalMessage, WalTransaction


class LiveOrderingTests(unittest.TestCase):
    def setUp(self):
        self.conn = Mock()
        self.kafka = Mock()
        self.order = WalChange(0, "public.orders", "INSERT", "order_id[integer]:41 status[text]:'ready'")
        self.terminal = WalMessage(0, SOURCE_TERMINAL, '{"marker_seq":1,"run_id":"active"}')

    def test_source_confirms_only_after_full_acks(self):
        events = []
        self.kafka.produce.side_effect = lambda _topic, p, _records: events.append(("produce", p)) or 8
        txns = [WalTransaction(1, 100, (self.order,)), WalTransaction(2, 200, (self.terminal,))]
        with (
            patch("pg_failover_verify.live.topology", return_value={"active_tli": 2}),
            patch("pg_failover_verify.live.peek", return_value=txns),
            patch("pg_failover_verify.live.acknowledge", side_effect=lambda _conn, _slot, lsn: events.append(lsn)),
        ):
            emissions, terminals = produce(self.conn, "source_slot", self.kafka, "orders", "active", [0, 1])
        self.assertEqual(events, [("produce", 0), 100, ("produce", 0), ("produce", 1), 200])
        self.assertEqual(emissions[0]["conn_tli"], 2)
        self.assertEqual([marker["next_offset"] for marker in terminals], [9, 9])
        self.assertEqual([marker["source_terminal_lsn"] for marker in terminals], [200, 200])

    def test_source_send_failure_does_not_acknowledge_partial_transaction(self):
        change = WalChange(1, "public.orders", "INSERT", "order_id[integer]:42 status[text]:'ready'")
        self.kafka.produce.side_effect = [12, OSError("network lost")]
        with (
            patch("pg_failover_verify.live.topology", return_value={"active_tli": 1}),
            patch("pg_failover_verify.live.peek", return_value=[WalTransaction(1, 100, (self.order, change))]),
            patch("pg_failover_verify.live.acknowledge") as ack,
        ):
            with self.assertRaises(OSError):
                produce(self.conn, "source_slot", self.kafka, "orders", "active", [0, 1])
        ack.assert_not_called()

    def test_sink_db_effect_and_barrier_precede_matching_offset_commits(self):
        events = []
        self.conn.execute.side_effect = lambda query, args: events.append(("db", args))
        self.kafka.fetch_offsets.side_effect = [{0: 4, 1: 8}, {0: 6, 1: 9}]
        self.kafka.commit_offsets.side_effect = lambda _group, _topic, offsets: events.append(("offset", offsets))
        self.kafka.fetch.side_effect = [
            (6, [
                Record(4, None, canonical_json({"kind": "order", "run_id": "active",
                                                "payload": {"order_id": 41, "status": "ready"}})),
                Record(5, None, canonical_json({"kind": "terminal", "run_id": "active",
                                                "partition": 0, "source_terminal_lsn": 200})),
            ]),
            (9, [Record(8, None, canonical_json({"kind": "terminal", "run_id": "active",
                                                "partition": 1, "source_terminal_lsn": 200}))]),
        ]
        result = consume(self.conn, self.kafka, "orders", "group", "active", {0: 6, 1: 9},
                         source_terminal_lsn=200)
        self.assertEqual(result.committed_offsets, {0: 6, 1: 9})
        barrier = {"run_id": "active", "terminal_offsets_digest": terminal_offsets_digest({0: 5, 1: 8})}
        self.assertEqual(events, [
            ("db", (41, "ready")), ("offset", {0: 5}),
            ("db", ("fov_sink_barrier", canonical_json(barrier).decode("ascii"))),
            ("offset", {0: 6, 1: 9}),
        ])

    def test_sink_rejects_terminal_at_wrong_source_cut(self):
        self.kafka.fetch_offsets.return_value = {0: 8}
        self.kafka.fetch.return_value = (9, [Record(8, None, canonical_json({
            "kind": "terminal", "run_id": "active", "partition": 0, "source_terminal_lsn": 199,
        }))])
        with self.assertRaisesRegex(RuntimeError, "source terminal LSN"):
            consume(self.conn, self.kafka, "orders", "group", "active", {0: 9},
                    source_terminal_lsn=200)
        self.conn.execute.assert_not_called()
        self.kafka.commit_offsets.assert_not_called()

    def test_sink_wal_export_uses_decoded_barrier_commit_and_confirmed_drain(self):
        barrier = {"run_id": "active", "terminal_offsets_digest": terminal_offsets_digest({0: 8})}
        txns = [
            WalTransaction(5, 300, (
                WalChange(0, "public.orders_sink", "INSERT", "order_id[integer]:41 status[text]:'ready'"),
            )),
            WalTransaction(6, 500, (WalMessage(0, "fov_sink_barrier", canonical_json(barrier).decode()),)),
        ]
        with (
            patch("pg_failover_verify.live.topology", return_value={"active_tli": 1}),
            patch("pg_failover_verify.live.peek", return_value=txns),
            patch("pg_failover_verify.live.acknowledge") as ack,
            patch("pg_failover_verify.live.confirmed_lsn", return_value=500),
        ):
            effects, observed, drain = capture_sink(self.conn, "slot", "active")
        self.assertEqual(effects[0]["commit_lsn"], 300)
        self.assertEqual(observed, {**barrier, "commit_lsn": 500})
        self.assertEqual(drain, {"run_id": "active", "sink_capture_complete": True, "drained_lsn": 500})
        ack.assert_called_once_with(self.conn, "slot", 500)
