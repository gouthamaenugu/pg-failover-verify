#!/usr/bin/env python3
"""Run the bounded drill matrix inside the Compose runner service."""

import argparse
from contextlib import ExitStack
from pathlib import Path
import subprocess
import sys
import time
from uuid import uuid4

from pg_failover_verify.cli import compare_parity
from pg_failover_verify.kafka_client import API_VERSIONS, KafkaError
from pg_failover_verify.live import (
    PRODUCER_CRASH, SINK_CRASH, SINK_HOST, SOURCE_TERMINAL, acknowledge, capture_sink,
    capture_source, confirmed_lsn, connect, consume, emit_message, flush_lsn, kafka_client,
    peek, pg_dsn, produce, topology,
)
from pg_failover_verify.reconciler import (
    AGREE, INVALID_INPUT, UNKNOWN, VIOLATION, Topology, canonical_json, digest, read_json, write_bundle,
)
from pg_failover_verify.wal_capture import independent_source_oracle, lsn_int, standby_slot_ready


PG_NODES = ("pg1", "pg2")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def wait_for(description, check, *, timeout=120, exceptions=()):
    deadline = time.monotonic() + timeout
    last_error = None
    while True:
        try:
            value = check()
            if value:
                return value
        except exceptions as error:
            last_error = error
        if time.monotonic() >= deadline:
            raise RuntimeError(f"Timed out waiting for {description}") from last_error
        time.sleep(0.5)


def roles():
    states = {}
    for host in PG_NODES:
        with connect(host) as conn:
            states[host] = conn.execute("SELECT pg_is_in_recovery()").fetchone()[0]
    if list(states.values()).count(False) == 1:
        return (
            next(host for host, standby in states.items() if not standby),
            next(host for host, standby in states.items() if standby),
        )
    return None


def new_slot(conn, name, *, failover=False):
    conn.execute("SELECT * FROM pg_create_logical_replication_slot(%s, 'test_decoding', false, false, %s)",
                 (name, failover))


def insert_order(conn, order_id):
    conn.execute("INSERT INTO public.orders VALUES (%s, %s)", (order_id, f"status-{order_id}"))


def prepare(primary_host, sink, slots, mode):
    with connect(primary_host) as source:
        source.execute("CREATE TABLE IF NOT EXISTS public.orders (order_id INT PRIMARY KEY, status TEXT NOT NULL)")
        source.execute("TRUNCATE public.orders")
        new_slot(source, slots["producer"], failover=True)
        new_slot(source, slots["oracle"], failover=True)
    sink.execute("DROP TABLE IF EXISTS public.orders_sink")
    key = "" if mode == "append" else " PRIMARY KEY"
    sink.execute("CREATE TABLE public.orders_sink (order_id INT NOT NULL" + key + ", status TEXT NOT NULL)")
    new_slot(sink, slots["sink"])


def arm_standby(primary_conn, standby_conn):
    from psycopg import sql
    from psycopg.conninfo import conninfo_to_dict

    conninfo = standby_conn.execute("SHOW primary_conninfo").fetchone()[0]
    require(conninfo_to_dict(conninfo).get("dbname") == "postgres", "standby primary_conninfo requires dbname=postgres")
    for parameter in ("sync_replication_slots", "hot_standby_feedback"):
        require(standby_conn.execute(f"SHOW {parameter}").fetchone()[0] == "on",
                f"standby must enable {parameter}")
    slot = standby_conn.execute("SHOW primary_slot_name").fetchone()[0]
    require(bool(slot), "standby must use a physical replication slot")

    def active_replica():
        row = primary_conn.execute(
            "SELECT active FROM pg_replication_slots WHERE slot_name = %s AND slot_type = 'physical'", (slot,)
        ).fetchone()
        return row and row[0]

    wait_for("active standby physical slot", active_replica)
    primary_conn.execute(sql.SQL("ALTER SYSTEM SET synchronized_standby_slots TO {}").format(sql.Literal(slot)))
    primary_conn.execute("SELECT pg_reload_conf()")
    wait_for("synchronized_standby_slots configuration",
             lambda: primary_conn.execute("SHOW synchronized_standby_slots").fetchone()[0] == slot)
    return slot


def prime_failover_slots(source, standby_conn, logical_slots, run_id, *, timeout=120):
    deadline = time.monotonic() + timeout
    pulse = 0
    while True:
        pulse += 1
        source.execute("SELECT pg_current_xact_id()")
        source.execute("SELECT pg_log_standby_snapshot()")
        with source.transaction():
            source.execute("SELECT pg_current_xact_id()")
            emit_message(source, "fov_primer", {"run_id": run_id, "pulse": pulse})
        for slot in logical_slots:
            source.execute(
                "SELECT count(*) FROM pg_logical_slot_get_changes(%s, NULL, NULL)",
                (slot,),
            )
        primer_lsn = flush_lsn(source)
        # Wait briefly for a slotsync cycle before pulsing again if autovacuum moved xmin.
        sub_deadline = min(deadline, time.monotonic() + 18)
        while time.monotonic() < sub_deadline:
            replay = standby_conn.execute("SELECT pg_last_wal_replay_lsn()::text").fetchone()[0]
            if (
                replay
                and lsn_int(replay) >= primer_lsn
                and all(standby_slot_ready(standby_conn, slot) for slot in logical_slots)
            ):
                return primer_lsn
            time.sleep(0.5)
        if time.monotonic() >= deadline:
            raise RuntimeError("Timed out priming synced permanent failover slots")


def standby_coverage(standby, required_lsn, slots, minimum_confirmed):
    def covered():
        for slot in slots:
            if not standby_slot_ready(standby, slot) or confirmed_lsn(standby, slot) < minimum_confirmed[slot]:
                return None
        replay = standby.execute("SELECT pg_last_wal_replay_lsn()::text").fetchone()[0]
        return lsn_int(replay) if replay and lsn_int(replay) >= required_lsn else None

    return wait_for("synced permanent slots and replay coverage", covered)


def switchover(primary, standby):
    subprocess.run(
        [str(Path(sys.executable).with_name("patronictl")), "-c", "/workspace/docker/patroni.yaml",
         "switchover", "fov-s1", "--leader", primary, "--candidate", standby, "--force"],
        check=True, timeout=90,
    )

    def promoted():
        return roles() == (standby, primary)

    import psycopg

    wait_for("promoted primary and demoted standby", promoted, exceptions=(psycopg.OperationalError,))
    return standby


def _current_bounds(kafka, topic, partitions):
    return {p: kafka.list_offsets(topic, p) for p in partitions}


def _offsets_ready(kafka, topic, partitions):
    try:
        kafka.fetch_offsets(topic, topic, partitions)
    except KafkaError as error:
        if error.code not in (14, 15, 16):
            raise
        return False
    return True


def _start_topic(kafka, topic):
    def metadata():
        try:
            return sorted(kafka.metadata(topic))
        except KafkaError as error:
            if error.code not in (3, 5, 6):
                raise
            return None

    partitions = wait_for(f"Kafka leaders for {topic}", metadata)
    require(len(partitions) == 2, "lab requires a two-partition Kafka topic")
    wait_for("Kafka group coordinator", lambda: _offsets_ready(kafka, topic, partitions))
    return partitions


def _crash_worker(kind, expected, **config):
    process = subprocess.run(
        [sys.executable, "-B", str(Path(__file__).resolve()), "--worker", kind],
        input=canonical_json(config), check=False, timeout=90,
    )
    require(process.returncode == expected, f"{kind} worker ended with unexpected status {process.returncode}")


def _worker(kind):
    config = read_json(sys.stdin.buffer.read())
    topic, run_id = config["topic"], config["run_id"]
    kafka = kafka_client()
    if kind == "producer":
        with connect(config["primary"]) as conn:
            produce(conn, config["slot"], kafka, topic, run_id, config["partitions"], crash_after_ack=True)
    else:
        with connect(SINK_HOST) as conn:
            limits = {int(p): end for p, end in config["limits"].items()}
            consume(conn, kafka, topic, topic, run_id, limits, mode=config["mode"],
                    source_terminal_lsn=config["source_terminal_lsn"], crash_after_commit=True)
    raise RuntimeError(f"{kind} failed to reach its crash point")


def _assert_producer_replay(kafka, topic, partition, start):
    _, records = kafka.fetch(topic, partition, start)
    payloads = [read_json(record.value) for record in records]
    replayed = [record["source_receipt"] for record in payloads if record["kind"] == "order"]
    require(len(replayed) == 2 and replayed[0] == replayed[1], "Kafka did not replay the same source receipt")


def save_case(out, name, source_rows, sink_rows, kafka, boundaries, expected, *, lean_bin, metadata=None):
    path = out / name
    write_bundle(path, source_rows, sink_rows, kafka, boundaries)
    parity = compare_parity(path, lean_bin=lean_bin)
    pg_parity = compare_parity(path, pg_dsn=pg_dsn(SINK_HOST))
    report = parity["report"]
    record = {"report": report, "parity": parity["differences"], "pg_parity": pg_parity["differences"]}
    if metadata:
        record["drill"] = metadata
    (path / "drill.json").write_bytes(canonical_json(record) + b"\n")
    require(parity["parity"] and pg_parity["parity"], f"{name} parity failed")
    require(report["exit_code"] == expected, f"{name}: unexpected report {report}")
    print(f"{name}: {report['verdict']}")
    return report


def drill(output, lean_bin):
    import psycopg

    kafka = kafka_client()

    def broker():
        try:
            return kafka.api_versions()
        except (OSError, KafkaError):
            return None

    versions = wait_for("Kafka ApiVersions", broker)
    for api, version in API_VERSIONS.items():
        require(api in versions and versions[api][0] <= version <= versions[api][1],
                f"broker does not support Kafka API {api} v{version}")

    primary, standby = wait_for("Patroni primary and standby", roles,
                                exceptions=(psycopg.OperationalError,))

    def ready_sink():
        with connect(SINK_HOST) as conn:
            return conn.execute("SHOW wal_level").fetchone()[0] == "logical"

    wait_for("logical PG18 sink", ready_sink, exceptions=(psycopg.OperationalError,))
    session = uuid4().hex[:12]
    previous = None
    cases = (
        ("clean-promotion", "append", AGREE),
        ("paused-producer", "append", AGREE),
        ("producer-crash", "nothing", AGREE),
        ("sink-crash-append", "append", VIOLATION),
        ("sink-crash-do-nothing", "nothing", AGREE),
        ("sink-crash-do-update", "update", VIOLATION),
        ("drop-dup-41-42", "append", VIOLATION),
    )
    for index, (name, mode, expected) in enumerate(cases):
        run_id = f"{session}-{name}"
        topic = f"fov-{session}-{0 if name == 'paused-producer' else index}"
        partitions = _start_topic(kafka, topic)
        slots = {kind: f"fov_{session}_{index}_{kind}" for kind in ("producer", "oracle", "sink")}
        producer_slot = slots["producer"]
        pre_promotion, details = [], {}
        with ExitStack() as stack:
            sink = stack.enter_context(connect(SINK_HOST))
            prepare(primary, sink, slots, mode)
            source = stack.enter_context(connect(primary))
            if name == "clean-promotion":
                standby_conn = stack.enter_context(connect(standby))
                slot = arm_standby(source, standby_conn)
                prime_failover_slots(source, standby_conn, (producer_slot, slots["oracle"]), run_id)
                with source.transaction():
                    insert_order(source, 41)
                    insert_order(source, 43)
                pre_promotion, markers = produce(source, producer_slot, kafka, topic, run_id, partitions)
                require(len(pre_promotion) == 2 and not markers, "first transaction did not precede promotion")
                source_cut = flush_lsn(source)
                minimum_confirmed = {name: confirmed_lsn(source, name) for name in
                                     (producer_slot, slots["oracle"])}
                replay = standby_coverage(standby_conn, source_cut,
                                          (producer_slot, slots["oracle"]), minimum_confirmed)
                details.update(synchronized_standby_slot=slot, standby_replay_lsn=replay,
                               required_source_lsn=source_cut, standby_slots_ready=True,
                               pre_promotion=topology(source))
                # Close both connections to allow quick restart/rewind by Patroni.
                source.close()
                standby_conn.close()
                primary, standby = switchover(primary, standby), primary
                source = stack.enter_context(connect(primary))
                details["post_promotion"] = topology(source)
                require(details["post_promotion"]["active_tli"] != details["pre_promotion"]["active_tli"],
                        "Patroni switchover did not create a new timeline")
                require(all(confirmed_lsn(source, slot) >= at for slot, at in minimum_confirmed.items()),
                        "a logical slot regressed after promotion")
                replica = stack.enter_context(connect(standby))
                details["post_promotion_synchronized_slot"] = arm_standby(source, replica)
            else:
                insert_order(source, 41)
            insert_order(source, 42)
            emit_message(source, SOURCE_TERMINAL, {"run_id": run_id, "marker_seq": 1})
            source_rows, decoded, terminal = capture_source(source, slots["oracle"], run_id)
            with connect(primary) as oracle:
                independent = independent_source_oracle(oracle)
            require(sorted(decoded, key=lambda row: row["order_id"]) == independent and terminal is not None,
                    "independent source oracle does not match retained logical WAL")
            source_history = topology(source)
            if pre_promotion:
                history = Topology.from_json(source_history)
                replayed = {history.receipt(row): row["payload_sha256"] for row in source_rows}
                require(all(replayed.get(history.receipt(row)) == row["payload_sha256"]
                            for row in pre_promotion), "pre-fork transaction changed across observations")
                source_rows.extend(pre_promotion)
            boundaries = {
                "run_id": run_id, "topic": topic, "partitions": partitions,
                "ancestry_valid": True, "unique_correlation_keys": True,
                "source_capture_complete": True, "source_wal": source_history,
                "sink_topology": topology(sink), "source_terminal": terminal,
            }
            details["source_oracle"] = independent
            if name == "paused-producer":
                prior_markers, prior_barrier, prior_drain = previous
                prior_offsets = kafka.fetch_offsets(topic, topic, partitions)
                require(all(prior_offsets[m["partition"]] == m["next_offset"] for m in prior_markers),
                        "missing prior-run group checkpoint")
                emitted, terminals = produce(source, producer_slot, kafka, topic, run_id, partitions,
                                             stop_after_transaction=True)
                require(len(emitted) == 1 and emitted[0]["correlation_key"] == "41" and not terminals,
                        "pause must precede order 42 and its terminal")
                consumption = consume(sink, kafka, topic, topic, run_id,
                                      _current_bounds(kafka, topic, partitions), seal=False)
                require(consumption.committed_offsets[partitions[1]] == prior_offsets[partitions[1]],
                        "paused partition lost its prior-run committed offset")
                sink_rows, barrier, drain = capture_sink(sink, slots["sink"], run_id)
                require(barrier is None and drain is None, "unexpected current-run sink cut")
                prefix = save_case(
                    output, "paused-prefix", source_rows, sink_rows,
                    {"terminals": prior_markers, "committed_offsets": consumption.committed_offsets},
                    {**boundaries, "sink_barrier": prior_barrier, "sink_wal": prior_drain},
                    UNKNOWN, lean_bin=lean_bin,
                )
                require(not prefix["sealed"] and not prefix["violations"], "paused prefix was overclassified")
            if name == "producer-crash":
                before_flush = confirmed_lsn(source, producer_slot)
                before_broker = _current_bounds(kafka, topic, partitions)
                _crash_worker("producer", PRODUCER_CRASH, primary=primary, slot=producer_slot,
                              topic=topic, run_id=run_id, partitions=partitions)
                after_broker = _current_bounds(kafka, topic, partitions)
                require(confirmed_lsn(source, producer_slot) == before_flush and
                        after_broker[partitions[0]] == before_broker[partitions[0]] + 1,
                        "producer crash failed to preserve its exact acknowledgement window")
                details.update(crash_status=PRODUCER_CRASH, unadvanced_confirmed_flush_lsn=before_flush)
            _, markers = produce(source, producer_slot, kafka, topic, run_id, partitions)
            require(len(markers) == len(partitions), "producer did not drain through every run terminal")
            if name == "producer-crash":
                _assert_producer_replay(kafka, topic, partitions[0], before_broker[partitions[0]])
            limits = _current_bounds(kafka, topic, partitions)
            require(limits == {marker["partition"]: marker["next_offset"] for marker in markers},
                    "Kafka end offsets do not match acknowledged terminals")
            if name.startswith("sink-crash"):
                before = kafka.fetch_offsets(topic, topic, partitions)
                _crash_worker("sink", SINK_CRASH, mode=mode, topic=topic, run_id=run_id,
                              limits={str(p): offset for p, offset in limits.items()},
                              source_terminal_lsn=terminal["commit_lsn"])
                count = sink.execute("SELECT COUNT(*) FROM public.orders_sink").fetchone()[0]
                require(count == 1 and kafka.fetch_offsets(topic, topic, partitions) == before,
                        "sink crash failed to preserve the database commit/checkpoint window")
                details.update(crash_status=SINK_CRASH, unadvanced_group_offsets=before)
            consumption = consume(sink, kafka, topic, topic, run_id, limits, mode=mode,
                                  source_terminal_lsn=terminal["commit_lsn"], drop_dup=name == "drop-dup-41-42")
            require(consumption.terminal_offsets == {m["partition"]: m["terminal_offset"] for m in markers}
                    and consumption.committed_offsets == limits, "sink checkpoint mismatches broker terminals")
            sink_rows, barrier, drain = capture_sink(sink, slots["sink"], run_id)
            boundaries.update(sink_barrier=barrier, sink_wal=drain)
            kafka_evidence = {"terminals": markers, "committed_offsets": consumption.committed_offsets}
            count = sink.execute("SELECT COUNT(*) FROM public.orders_sink").fetchone()[0]
            details["sink_final_row_count"] = count
            report = save_case(output, name, source_rows, sink_rows, kafka_evidence, boundaries,
                               expected, lean_bin=lean_bin, metadata=details)
            require(report["sealed"], f"{name} did not seal")
            kinds = {(w["kind"], w["correlation_key"]) for w in report["violations"]}
            if name == "drop-dup-41-42":
                require(kinds == {("missingEffect", "41"), ("duplicateEffect", "42")} and
                        count == len(independent) == 2 and report["row_counts"]["counts_equal"],
                        "drop+dup failed to expose row-count blindness")
            elif name in {"sink-crash-append", "sink-crash-do-update"}:
                require(kinds == {("duplicateEffect", "41")}, "sink crash had unexpected WAL effects")
                require(count == (2 if mode == "update" else 3), "unexpected final sink row count")
            if name == "clean-promotion":
                previous = (markers, barrier, drain)
                conflicting = dict(pre_promotion[0], payload_sha256=digest({"status": "conflict"}))
                save_case(output, "conflicting-pre-fork", [*source_rows, conflicting], sink_rows,
                          kafka_evidence, boundaries, INVALID_INPUT, lean_bin=lean_bin)

            for conn, slot_names in ((source, (producer_slot, slots["oracle"])), (sink, (slots["sink"],))):
                for slot in slot_names:
                    conn.execute("SELECT pg_drop_replication_slot(%s)", (slot,))
    print(f"All drill cases completed in {output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("/runs"))
    parser.add_argument("--lean-bin")
    parser.add_argument("--worker", choices=("producer", "sink"), help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        _worker(args.worker)
    else:
        stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
        output = args.output / f"{stamp}-{uuid4().hex[:8]}"
        drill(output, args.lean_bin)


if __name__ == "__main__":
    main()
