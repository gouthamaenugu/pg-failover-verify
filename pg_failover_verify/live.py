"""Bounded CDC producer and sink consumer for the local PG18/Kafka lab."""

from dataclasses import dataclass
import os

from .kafka_client import EARLIEST, KafkaClient
from .reconciler import canonical_json, digest, read_json, terminal_offsets_digest
from .wal_capture import (
    WalChange, WalMessage, connection_history, format_lsn, lsn_int, order_payload,
    parse_test_decoding,
)


SOURCE_TERMINAL = "fov_source_terminal"
SINK_BARRIER = "fov_sink_barrier"
PRODUCER_CRASH = 71
SINK_CRASH = 72
KAFKA_HOST = "kafka"
SINK_HOST = "pg-sink"
DB_PASSWORD = "fov-lab-postgres"


def pg_dsn(host):
    return f"host={host} dbname=postgres user=postgres password={DB_PASSWORD} connect_timeout=3"


def connect(host):
    import psycopg

    return psycopg.connect(pg_dsn(host), autocommit=True, options="-c statement_timeout=20000")


def emit_message(conn, prefix, message):
    conn.execute("SELECT pg_logical_emit_message(true, %s, %s)",
                 (prefix, canonical_json(message).decode("ascii")))


def flush_lsn(conn):
    return lsn_int(conn.execute("SELECT pg_current_wal_flush_lsn()::text").fetchone()[0])


def confirmed_lsn(conn, slot):
    row = conn.execute("SELECT confirmed_flush_lsn::text FROM pg_replication_slots WHERE slot_name = %s",
                       (slot,)).fetchone()
    if row is None or row[0] is None:
        raise RuntimeError(f"missing logical slot {slot}")
    return lsn_int(row[0])


def _decode(conn, slot, end_lsn, *, feedback):
    if feedback:
        query = "SELECT lsn::text, xid::text::bigint, data FROM pg_logical_slot_get_changes(%s, %s, NULL)"
    else:
        query = "SELECT lsn::text, xid::text::bigint, data FROM pg_logical_slot_peek_changes(%s, %s, NULL)"
    return parse_test_decoding(conn.execute(query, (slot, format_lsn(end_lsn))).fetchall())


def peek(conn, slot, end_lsn=None):
    return _decode(conn, slot, flush_lsn(conn) if end_lsn is None else end_lsn, feedback=False)


def acknowledge(conn, slot, end_lsn):
    _decode(conn, slot, end_lsn, feedback=True)
    if confirmed_lsn(conn, slot) != end_lsn:
        raise RuntimeError(f"slot {slot} failed to confirm the acknowledged transaction")


def receipt(timeline, txn, entry, payload):
    return {
        "conn_tli": timeline, "commit_lsn": txn.commit_lsn, "ordinal": entry.ordinal,
        "correlation_key": str(payload["order_id"]), "payload_sha256": digest(payload),
    }


def topology(conn):
    sysid, tli, forks = connection_history(conn)
    return {
        "sysid": sysid, "active_tli": tli,
        "forks": {str(child): {"parent_tli": parent, "fork_lsn": at}
                  for child, (parent, at) in forks.items()},
    }


def _matching_marker(entry, prefix, run_id):
    if isinstance(entry, WalMessage) and entry.prefix == prefix:
        message = read_json(entry.content.encode("utf-8"))
        if message["run_id"] == run_id:
            return message
    return None


def capture_source(conn, slot, run_id):
    tli = topology(conn)["active_tli"]
    effects, payloads, terminal = [], [], None
    for txn in peek(conn, slot):
        for entry in txn.entries:
            if isinstance(entry, WalChange) and entry.table == "public.orders":
                if terminal:
                    raise RuntimeError("source effect after its terminal marker")
                payload = order_payload(entry)
                effects.append(receipt(tli, txn, entry, payload))
                payloads.append(payload)
            marker = _matching_marker(entry, SOURCE_TERMINAL, run_id)
            if marker:
                if terminal:
                    raise RuntimeError("repeated source terminal marker")
                terminal = {**marker, "commit_lsn": txn.commit_lsn}
    return effects, payloads, terminal


def produce(conn, slot, kafka, topic, run_id, partitions, *, stop_after_transaction=False,
            crash_after_ack=False):
    """Peek first; advance source feedback only after every output of the commit is acknowledged."""
    tli = topology(conn)["active_tli"]
    assigned_terminals, emitted = [], []
    for txn in peek(conn, slot):
        emitted_effect = False
        for entry in txn.entries:
            if isinstance(entry, WalChange) and entry.table == "public.orders":
                payload = order_payload(entry)
                row = receipt(tli, txn, entry, payload)
                record = {"kind": "order", "run_id": run_id, "payload": payload, "source_receipt": row}
                partition = partitions[(payload["order_id"] - 41) % len(partitions)]
                offset = kafka.produce(topic, partition, [(None, canonical_json(record))])
                if crash_after_ack:
                    print(f"Producer acknowledged partition {partition} at offset {offset}", flush=True)
                    os._exit(PRODUCER_CRASH)
                emitted.append(row)
                emitted_effect = True
            marker = _matching_marker(entry, SOURCE_TERMINAL, run_id)
            if marker:
                for partition in partitions:
                    record = {"kind": "terminal", "run_id": run_id, "partition": partition,
                              "source_terminal_lsn": txn.commit_lsn}
                    offset = kafka.produce(topic, partition, [(None, canonical_json(record))])
                    assigned_terminals.append({
                        "run_id": run_id, "topic": topic, "partition": partition,
                        "source_terminal_lsn": txn.commit_lsn, "terminal_offset": offset,
                        "next_offset": offset + 1,
                    })
        if emitted_effect or assigned_terminals:
            acknowledge(conn, slot, txn.commit_lsn)
        if (stop_after_transaction and emitted_effect) or assigned_terminals:
            break
    return emitted, assigned_terminals


_WRITES = {
    "append": "",
    "nothing": " ON CONFLICT (order_id) DO NOTHING",
    "update": " ON CONFLICT (order_id) DO UPDATE SET status = EXCLUDED.status",
}


@dataclass(frozen=True)
class Consumption:
    terminal_offsets: dict[int, int]
    committed_offsets: dict[int, int]


def consume(conn, kafka, topic, group, run_id, limits, *, mode="append", seal=True,
            source_terminal_lsn=None, crash_after_commit=False, drop_dup=False):
    """Apply committed writes, then checkpoint offsets. Terminal offsets wait for the WAL barrier."""
    committed = kafka.fetch_offsets(group, topic, limits)
    terminal_offsets = {}
    for partition, end in sorted(limits.items()):
        offset = committed[partition]
        if offset < 0:
            offset = kafka.list_offsets(topic, partition, EARLIEST)
        while offset < end:
            _, records = kafka.fetch(topic, partition, offset)
            if not records:
                raise RuntimeError("Kafka fetch stopped before the sampled end offset")
            for record in records:
                if record.offset != offset or record.offset >= end:
                    raise RuntimeError("non-contiguous Kafka fetch or changed end offset")
                message = read_json(record.value)
                if message["run_id"] != run_id:
                    raise RuntimeError("unexpected Kafka record run ID")
                kind = message["kind"]
                if kind == "order":
                    if partition in terminal_offsets:
                        raise RuntimeError("Kafka effect after its terminal marker")
                    payload = message["payload"]
                    order_id, status = payload["order_id"], payload["status"]
                    copies = {41: 0, 42: 2}[order_id] if drop_dup else 1
                    for _ in range(copies):
                        conn.execute("INSERT INTO public.orders_sink VALUES (%s, %s)" + _WRITES[mode],
                                     (order_id, status))
                        if crash_after_commit:
                            print(f"Sink committed order {order_id} before OffsetCommit", flush=True)
                            os._exit(SINK_CRASH)
                    kafka.commit_offsets(group, topic, {partition: record.offset + 1})
                elif kind == "terminal" and message["partition"] == partition:
                    if message["source_terminal_lsn"] != source_terminal_lsn:
                        raise RuntimeError("Kafka terminal does not match the source terminal LSN")
                    terminal_offsets[partition] = record.offset
                else:
                    raise RuntimeError("invalid Kafka record kind or terminal partition")
                offset += 1
    if seal:
        if terminal_offsets.keys() != limits.keys():
            raise RuntimeError("missing sink-consumed Kafka terminal")
        emit_message(conn, SINK_BARRIER, {
            "run_id": run_id, "terminal_offsets_digest": terminal_offsets_digest(terminal_offsets),
        })
        kafka.commit_offsets(group, topic, {p: at + 1 for p, at in terminal_offsets.items()})
    elif terminal_offsets:
        raise RuntimeError("producer must pause before publishing the run terminal")
    return Consumption(terminal_offsets, kafka.fetch_offsets(group, topic, limits))


def capture_sink(conn, slot, run_id):
    tli = topology(conn)["active_tli"]
    effects, barrier = [], None
    for txn in peek(conn, slot):
        for entry in txn.entries:
            if isinstance(entry, WalChange) and entry.table == "public.orders_sink":
                effects.append(receipt(tli, txn, entry, order_payload(entry)))
            marker = _matching_marker(entry, SINK_BARRIER, run_id)
            if marker:
                if barrier:
                    raise RuntimeError("repeated sink WAL barrier")
                barrier = {**marker, "commit_lsn": txn.commit_lsn}
    drain = None
    if barrier:
        acknowledge(conn, slot, barrier["commit_lsn"])
        drain = {"run_id": run_id, "sink_capture_complete": True, "drained_lsn": confirmed_lsn(conn, slot)}
    return effects, barrier, drain


def kafka_client():
    return KafkaClient(KAFKA_HOST)
