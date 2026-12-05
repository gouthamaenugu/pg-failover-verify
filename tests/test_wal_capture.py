import unittest
from unittest.mock import Mock

from pg_failover_verify.wal_capture import (
    WalChange, WalMessage, WalReceiptId, format_lsn, independent_source_oracle, lsn_int,
    order_payload, originTimeline, parse_history, parse_test_decoding, slot_is_ready, standby_slot_ready,
)


class WalCaptureTests(unittest.TestCase):
    def test_wal_transaction_commit_lsn_and_cross_table_ordinal(self):
        marker = '{"run_id":"réplay","marker_seq":1}'
        data = [
            ("0/30", 77, "BEGIN 77"),
            ("0/30", 77, "table public.orders: INSERT: order_id[integer]:41 status[text]:'réady'"),
            ("0/35", 77, "table public.other: INSERT: x[integer]:5"),
            ("0/50", 77, "table public.orders: INSERT: order_id[integer]:42 status[text]:'can''t'"),
            ("0/58", 77, f"message: transactional: 1 prefix: fov, sz: {len(marker.encode())} content:{marker}"),
            ("0/80", 77, "COMMIT 77"),
        ]
        (transaction,) = parse_test_decoding(data)
        self.assertEqual(transaction.xid, 77)
        self.assertEqual(transaction.commit_lsn, 128)
        self.assertEqual([entry.ordinal for entry in transaction.entries], [0, 1, 2, 3])
        self.assertEqual(order_payload(transaction.entries[2]), {"order_id": 42, "status": "can't"})
        self.assertEqual(transaction.entries[3], WalMessage(3, "fov", marker))

    def test_conflict_update_has_effect_do_nothing_has_no_effect(self):
        (txn,) = parse_test_decoding([
            ("0/1", 18, "BEGIN 18"),
            ("0/2", 18, "table public.orders_sink: UPDATE: old-key: order_id[integer]:41 "
             "new-tuple: order_id[integer]:42 status[text]:'C:\\path\nline'"),
            ("0/3", 18, "COMMIT 18"),
        ])
        self.assertEqual(order_payload(txn.entries[0]), {"order_id": 42, "status": "C:\\path\nline"})
        self.assertEqual(parse_test_decoding([]), [])
        (empty,) = parse_test_decoding([("0/6", 19, "BEGIN 19"), ("0/7", 19, "COMMIT 19")])
        self.assertEqual(empty.entries, ())

    def test_delete_truncate_and_nontransactional_message(self):
        (txn,) = parse_test_decoding([
            ("0/1", None, "message: transactional: 0 prefix: foo, sz: 1 content:x"),
            ("0/3", 21, "BEGIN"),
            ("0/4", 21, "table public.orders: DELETE: order_id[integer]:22"),
            ("0/5", 21, "table public.orders,public.aux: TRUNCATE: cascade"),
            ("0/6", 21, "COMMIT"),
        ])
        self.assertEqual(txn.entries[0], WalChange(0, "public.orders", "DELETE", "order_id[integer]:22"))
        self.assertEqual(txn.entries[1].operation, "TRUNCATE")

    def test_decoder_rejects_partial_or_inconsistent_transactions(self):
        for rows in (
            [("0/5", 9, "COMMIT 9")],
            [("0/6", 10, "BEGIN 10")],
            [("0/4", 9, "BEGIN 90")],
            [("0/5", 9, "BEGIN 9"), ("0/6", 10, "COMMIT 10")],
            [("0/5", 9, "BEGIN 9"), ("0/6", 9, "message: transactional: 1 prefix: fov, sz: 0 content:x")],
        ):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                parse_test_decoding(rows)

    def test_timeline_history_multiple_generations_and_inclusive_fork(self):
        forks = parse_history(5, "# a comment\n1  0/30007A8  promotion\n\n2\t0/40000AB\tanother")
        first, second = lsn_int("0/30007A8"), lsn_int("0/40000AB")
        self.assertEqual(forks, {2: (1, first), 5: (2, second)})
        self.assertEqual(originTimeline(5, forks, first), 1)
        self.assertEqual(originTimeline(5, forks, first + 1), 2)
        self.assertEqual(originTimeline(5, forks, second), 2)
        self.assertEqual(originTimeline(5, forks, second + 1), 5)
        self.assertNotEqual(WalReceiptId("1234", 2, second + 1, 0),
                            WalReceiptId("1234", 5, second + 1, 0))
        self.assertEqual(WalReceiptId("1234", 1, first, 2).as_json(), ["1234", 1, first, 2])

    def test_history_and_lsn_validation(self):
        for history in ("", "2 0/80 fork", "1 0/80 first\n2 0/40 second", "1 broken", "1 0/2\n1 0/4"):
            with self.subTest(history=history), self.assertRaises(ValueError):
                parse_history(4, history)
        for value in (True, -1, 2**64, "1/123456789", "invalid", None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                lsn_int(value)
        self.assertEqual(format_lsn(lsn_int("AC/0400CD")), "AC/400CD")

    def test_standby_slot_readiness_and_independent_oracle_query(self):
        self.assertTrue(slot_is_ready(True, True, False, None))
        for values in ((False, True, False, None), (True, False, False, None),
                       (True, True, True, None), (True, True, False, "wal_removed")):
            self.assertFalse(slot_is_ready(*values))
        conn = Mock()
        conn.execute.return_value.fetchone.return_value = (True, True, False, None)
        self.assertTrue(standby_slot_ready(conn, "a_slot"))
        self.assertEqual(conn.execute.call_args.args[1], ("a_slot",))
        conn.execute.return_value.fetchone.return_value = None
        self.assertFalse(standby_slot_ready(conn, "a_slot"))
        conn.execute.return_value.fetchall.return_value = [(41, "ready"), (42, "pending")]
        self.assertEqual(independent_source_oracle(conn),
                         [{"order_id": 41, "status": "ready"}, {"order_id": 42, "status": "pending"}])
        self.assertIn("FROM public.orders", conn.execute.call_args.args[0])
