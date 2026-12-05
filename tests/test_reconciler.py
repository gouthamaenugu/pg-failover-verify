from copy import deepcopy
from hashlib import sha256
import json
import random
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from pg_failover_verify.cli import compare_parity
from pg_failover_verify.reconciler import (
    AGREE, INVALID_INPUT, MEMBERS, UNKNOWN, VIOLATION, canonical_json, digest,
    member_digest, reconcile, terminal_offsets_digest, write_bundle,
)
from pg_failover_verify.sql_baseline import sql_baseline


def effect(key, commit_lsn, *, tli=1, ordinal=0, payload=None):
    return {
        "conn_tli": tli, "commit_lsn": commit_lsn, "ordinal": ordinal,
        "correlation_key": key, "payload_sha256": digest({"order": key} if payload is None else payload),
    }


def fixture():
    source = [effect("41", 20), effect("42", 40, tli=2)]
    sink = [effect("41", 112), effect("42", 117)]
    boundary = {
        "run_id": "current", "topic": "orders", "partitions": [0, 1],
        "source_capture_complete": True, "ancestry_valid": True, "unique_correlation_keys": True,
        "source_wal": {"sysid": "11", "active_tli": 2, "forks": {"2": {"parent_tli": 1, "fork_lsn": 25}}},
        "sink_topology": {"sysid": "12", "active_tli": 1, "forks": {}},
        "source_terminal": {"run_id": "current", "marker_seq": 1, "commit_lsn": 90},
        "sink_barrier": {"run_id": "current", "commit_lsn": 120,
                         "terminal_offsets_digest": terminal_offsets_digest({0: 2, 1: 10})},
        "sink_wal": {"run_id": "current", "sink_capture_complete": True, "drained_lsn": 120},
    }
    kafka = {"terminals": [
        {"run_id": "current", "topic": "orders", "partition": p, "source_terminal_lsn": 90,
         "terminal_offset": offset, "next_offset": offset + 1}
        for p, offset in ((0, 2), (1, 10))
    ], "committed_offsets": {"0": 3, "1": 11}}
    return source, sink, kafka, boundary


class ReconciliationTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="s1-test-")
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name)
        self.source, self.sink, self.kafka, self.boundaries = fixture()

    def write(self):
        write_bundle(self.path, self.source, self.sink, self.kafka, self.boundaries)

    def report(self, expected):
        self.write()
        report = reconcile(self.path)
        self.assertEqual(report["exit_code"], expected, report)
        self.assertEqual(sql_baseline(self.path), report)
        return report

    def test_agree(self):
        report = self.report(AGREE)
        self.assertTrue(report["sealed"])
        self.assertEqual(report["unknown_reasons"], [])
        self.assertEqual(report["row_counts"], {
            "source_count": 2, "sink_count": 2, "counts_equal": True, "exact_violation_count": 0,
        })

    def test_empty_sealed_workload(self):
        self.source.clear()
        self.sink.clear()
        self.report(AGREE)

    def test_harmless_redelivery_and_prefix_replay(self):
        self.source.append({**self.source[0], "conn_tli": 2})
        self.sink.append(dict(self.sink[0]))
        self.assertEqual(self.report(AGREE)["row_counts"]["sink_count"], 2)

    def test_drop_dup_row_count_blindness(self):
        self.sink[:] = [self.sink[1], effect("42", 117, ordinal=1)]
        report = self.report(VIOLATION)
        self.assertTrue(report["row_counts"]["counts_equal"])
        self.assertEqual(report["row_counts"]["exact_violation_count"], 2)
        self.assertEqual(report["violations"], [
            {"kind": "duplicateEffect", "correlation_key": "42", "at_least": 2},
            {"kind": "missingEffect", "correlation_key": "41"},
        ])

    def test_paused_with_prior_run_offsets_then_resume(self):
        current = deepcopy(self.kafka["terminals"])
        current_barrier = deepcopy(self.boundaries["sink_barrier"])
        current_drain = deepcopy(self.boundaries["sink_wal"])
        self.kafka["terminals"] = [dict(marker, run_id="prior") for marker in current]
        self.kafka["committed_offsets"] = {"0": 3, "1": 11}
        self.boundaries["sink_barrier"]["run_id"] = "prior"
        self.boundaries["sink_wal"]["run_id"] = "prior"
        delayed = self.sink.pop()
        report = self.report(UNKNOWN)
        self.assertFalse(report["sealed"])
        self.assertEqual(report["violations"], [])
        self.assertIn("kafkaTerminalsIncomplete", report["unknown_reasons"])
        self.kafka["terminals"] += current
        self.boundaries.update(sink_barrier=current_barrier, sink_wal=current_drain)
        self.sink.append(delayed)
        self.report(AGREE)

    def test_missing_any_terminal_link_leaves_unknown(self):
        for missing in ("source_terminal", "partition", "wrong_lsn", "sink_barrier", "wrong_digest",
                        "sink_wal", "drain_before_barrier", "drain_incomplete", "offset_uncommitted"):
            with self.subTest(missing=missing):
                self.source, self.sink, self.kafka, self.boundaries = fixture()
                self.sink.pop()
                if missing == "partition":
                    self.kafka["terminals"].pop()
                elif missing == "wrong_lsn":
                    self.kafka["terminals"][0]["source_terminal_lsn"] -= 1
                elif missing == "wrong_digest":
                    self.boundaries["sink_barrier"]["terminal_offsets_digest"] = digest("wrong")
                elif missing == "drain_before_barrier":
                    self.boundaries["sink_wal"]["drained_lsn"] -= 1
                elif missing == "offset_uncommitted":
                    self.kafka["committed_offsets"]["1"] -= 1
                elif missing == "drain_incomplete":
                    self.boundaries["sink_wal"]["sink_capture_complete"] = False
                else:
                    self.boundaries.pop(missing)
                report = self.report(UNKNOWN)
                self.assertFalse(report["sealed"])
                self.assertEqual(report["violations"], [])

    def test_next_offset_must_be_exclusive(self):
        self.kafka["terminals"][0]["next_offset"] = 2
        report = self.report(INVALID_INPUT)
        self.assertIn("not exclusive", report["input_errors"][0])

    def test_source_lag_prefix_does_not_orphan(self):
        self.source.pop()
        self.boundaries["source_capture_complete"] = False
        report = self.report(UNKNOWN)
        self.assertFalse(report["sealed"])
        self.assertEqual(report["violations"], [])
        self.assertEqual(report["unknown_reasons"], ["sourceCaptureIncomplete"])
        self.boundaries["source_capture_complete"] = True
        self.assertEqual(self.report(VIOLATION)["violations"][0]["kind"], "orphanSinkEffect")

    def test_unverified_ancestry_does_not_emit_absence_based_witnesses(self):
        self.sink[:] = [effect("orphan", 111)]
        self.boundaries["ancestry_valid"] = False
        report = self.report(UNKNOWN)
        self.assertFalse(report["sealed"])
        self.assertEqual(report["violations"], [])
        self.assertIn("ancestryUnverified", report["unknown_reasons"])

    def test_positive_witnesses_take_precedence_over_unknown(self):
        self.kafka["terminals"].clear()
        self.boundaries["source_capture_complete"] = False
        self.sink[:] = [effect("42", 112, payload={"bad": True}), effect("42", 119)]
        report = self.report(VIOLATION)
        self.assertFalse(report["sealed"])
        self.assertEqual({w["kind"] for w in report["violations"]}, {"duplicateEffect", "digestMismatch"})

    def test_unknown_key_contract_in_incomplete_capture(self):
        self.boundaries["source_capture_complete"] = False
        self.boundaries.pop("unique_correlation_keys")
        self.sink.append(effect("41", 119))
        self.assertEqual(self.report(UNKNOWN)["violations"], [])

    def test_conflicting_pre_fork_payload_precedes_other_verdicts(self):
        self.sink.append(effect("42", 118))
        self.kafka["terminals"].clear()
        self.source.append(effect("41", 20, tli=2, payload="conflict"))
        self.assertIn("conflicting canonical WAL receipt", self.report(INVALID_INPUT)["input_errors"][0])

    def test_sibling_lsn_collision_and_client_ack_divergence_are_distinct(self):
        self.boundaries["source_wal"]["forks"]["3"] = {"parent_tli": 1, "fork_lsn": 30}
        divergent = effect("abandoned", 40, tli=3)
        self.source.append(divergent)
        self.boundaries["client_acks"] = [divergent, self.source[1], divergent]
        report = self.report(VIOLATION)
        self.assertEqual(report["violations"], [{"kind": "clientAckDivergence", "receipt": ["11", 3, 40, 0]}])
        self.assertEqual(report["divergence"], {
            "clientAckDivergence": [{"receipt": ["11", 3, 40, 0]}], "orphanSinkEffects": [],
        })
        self.sink.append(effect("abandoned", 119))
        report = self.report(VIOLATION)
        self.assertEqual(report["divergence"]["orphanSinkEffects"],
                         [w for w in report["violations"] if w["kind"] == "orphanSinkEffect"])
        self.assertEqual(len(report["divergence"]["clientAckDivergence"]), 1)

    def test_ambiguous_payload_equal_multiset_cannot_agree(self):
        self.source = [effect(None, 20, payload="same"), effect(None, 40, tli=2, payload="same")]
        self.sink = [effect(None, 112, payload="same"), effect(None, 117, payload="same")]
        report = self.report(UNKNOWN)
        self.assertEqual(report["unknown_reasons"], ["ambiguousPayloadAttribution"])
        self.assertEqual(report["violations"], [])
        self.assertEqual(report["payload_multiset"], [])

    def test_ambiguous_payload_narrower_multiset(self):
        self.source = [effect("same-key", 20, payload="same"), effect("same-key", 40, tli=2, payload="same")]
        self.sink = [effect("same-key", 112, payload="other")]
        report = self.report(UNKNOWN)
        self.assertEqual(report["violations"], [])
        self.assertCountEqual(report["payload_multiset"], [
            {"payload_sha256": digest("same"), "source_count": 2, "sink_count": 0},
            {"payload_sha256": digest("other"), "source_count": 0, "sink_count": 1},
        ])

    def test_unkeyed_sink_might_be_delayed_attribution(self):
        self.sink[0]["correlation_key"] = None
        self.sink.append(effect("42", 118, payload="changed"))
        self.sink.append(effect("orphan", 119))
        report = self.report(UNKNOWN)
        self.assertEqual(report["violations"], [])
        self.assertEqual(report["unknown_reasons"], ["ambiguousPayloadAttribution"])

    def test_mixed_attribution_suppresses_drop_and_duplicate_witnesses(self):
        self.sink[:] = [self.sink[1], effect("42", 117, ordinal=1)]
        self.source.append(effect(None, 41, tli=2, payload="unkeyed"))
        report = self.report(UNKNOWN)
        self.assertTrue(report["sealed"])
        self.assertEqual(report["violations"], [])
        self.assertEqual(report["row_counts"]["exact_violation_count"], 0)
        self.assertEqual(report["unknown_reasons"], ["ambiguousPayloadAttribution"])
        self.assertCountEqual(report["payload_multiset"], [
            {"payload_sha256": self.source[0]["payload_sha256"], "source_count": 1, "sink_count": 0},
            {"payload_sha256": self.source[1]["payload_sha256"], "source_count": 1, "sink_count": 2},
            {"payload_sha256": digest("unkeyed"), "source_count": 1, "sink_count": 0},
        ])

    def test_duplicate_source_key_suppresses_witness_for_other_keys(self):
        self.source.append(effect("42", 41, tli=2))
        self.sink.pop(0)
        report = self.report(UNKNOWN)
        self.assertEqual(report["violations"], [])
        self.assertEqual(report["unknown_reasons"], ["ambiguousPayloadAttribution"])

    def test_unkeyed_divergent_ack_suppresses_all_witnesses(self):
        self.boundaries["source_wal"]["forks"]["3"] = {"parent_tli": 1, "fork_lsn": 30}
        ack = {"conn_tli": 3, "commit_lsn": 40, "ordinal": 0}
        self.source.append(effect("abandoned", 41, tli=3))
        self.boundaries["client_acks"] = [ack, {"conn_tli": 3, "commit_lsn": 41, "ordinal": 0}]
        self.sink.pop(0)
        report = self.report(UNKNOWN)
        self.assertEqual(report["violations"], [])
        self.assertEqual(report["unknown_reasons"], ["ambiguousPayloadAttribution"])
        self.assertEqual(report["payload_multiset"], [
            {"payload_sha256": self.source[0]["payload_sha256"], "source_count": 1, "sink_count": 0},
        ])
        ack["correlation_key"] = "abandoned-other"
        report = self.report(VIOLATION)
        self.assertCountEqual([w["kind"] for w in report["violations"]],
                              ["missingEffect", "clientAckDivergence", "clientAckDivergence"])

    def test_effect_after_barrier_cannot_be_covered_by_earlier_barrier(self):
        self.sink[:] = [effect("41", 122)]
        self.boundaries["sink_wal"]["drained_lsn"] = 123
        report = self.report(UNKNOWN)
        self.assertFalse(report["sealed"])
        self.assertIn("sinkBarrierUnbound", report["unknown_reasons"])

    def test_sql_parity_across_mixed_key_counts_and_capture_flags(self):
        sampler = random.Random(337)
        for case in range(80):
            self.source, self.sink, self.kafka, self.boundaries = fixture()
            self.boundaries["ancestry_valid"] = sampler.choice([True, False])
            self.boundaries["source_capture_complete"] = sampler.choice([True, False])
            self.boundaries["unique_correlation_keys"] = sampler.choice([True, False])
            if sampler.choice([True, False]):
                self.boundaries.pop("sink_wal")
            self.source = [effect(sampler.choice([None, "41", "42"]), 41 + i, tli=2,
                                  payload=sampler.choice(["one", "two", "three"]))
                           for i in range(sampler.randrange(6))]
            self.sink = [effect(sampler.choice([None, "41", "42", "43"]), 111 + i,
                                payload=sampler.choice(["one", "two", "four"]))
                         for i in range(sampler.randrange(7))]
            with self.subTest(case=case):
                self.write()
                self.assertEqual(sql_baseline(self.path), reconcile(self.path))

    def test_input_validation_rejects_malformed_bundles(self):
        for name, broken in (
            ("source.jsonl", b"{}\n"),
            ("source.jsonl", b'{"conn_tli":1,"conn_tli":2}\n'),
            ("source.jsonl", b"[]\n"),
            ("sink_commits.jsonl", b"\xff\n"),
            ("kafka_offsets.json", b'{"terminals":true}'),
            ("boundaries.json", b'{"run_id":NaN}'),
        ):
            with self.subTest(member=name, content=broken):
                self.write()
                (self.path / name).write_bytes(broken)
                report = reconcile(self.path)
                self.assertEqual(report["exit_code"], INVALID_INPUT, report)
                self.assertIsNotNone(report["inputs_sha256"])
                self.assertEqual(report, sql_baseline(self.path))
        (self.path / "source.jsonl").unlink()
        self.assertEqual(reconcile(self.path)["exit_code"], INVALID_INPUT)
        self.assertIsNone(reconcile(self.path)["inputs_sha256"])

    def test_hashes_exact_and_stable_under_member_reordering(self):
        self.source[0]["correlation_key"] = "café"
        report = self.report(VIOLATION)
        forward = {name: (self.path / name).read_bytes() for name in MEMBERS}
        reverse = dict(reversed(list(forward.items())))
        preimage = [[name, sha256(forward[name]).hexdigest()] for name in sorted(forward)]
        expected = sha256(json.dumps(preimage, ensure_ascii=True, sort_keys=True,
                                     separators=(",", ":")).encode("utf-8")).hexdigest()
        self.assertEqual(report["inputs_sha256"], expected)
        self.assertEqual(member_digest(reverse), expected)
        reordered = dict(reversed(list(report.items())))
        report_hash = reordered.pop("report_sha256")
        self.assertEqual(report_hash, sha256(canonical_json(reordered)).hexdigest())
        for name in reversed(MEMBERS):
            (self.path / name).unlink()
            (self.path / name).write_bytes(forward[name])
        self.assertEqual(reconcile(self.path), report)
        (self.path / "source.jsonl").write_bytes(forward["source.jsonl"] + b"\n")
        changed = reconcile(self.path)
        self.assertNotEqual(changed["inputs_sha256"], expected)
        self.assertEqual(changed["violations"], report["violations"])

    def test_cli_status_codes_and_sql_parity(self):
        cases = ((AGREE, lambda: None), (VIOLATION, lambda: self.sink.pop()),
                 (UNKNOWN, lambda: self.kafka["terminals"].clear()),
                 (INVALID_INPUT, lambda: self.boundaries.update(source_capture_complete=1)))
        for code, setup in cases:
            with self.subTest(code=code):
                setup()
                self.write()
                for command in ("check", "sql-baseline"):
                    result = subprocess.run(
                        [sys.executable, "-B", "-m", "pg_failover_verify", command, str(self.path), "--json"],
                        capture_output=True,
                    )
                    self.assertEqual(result.returncode, code, result.stderr)
                    self.assertEqual(json.loads(result.stdout), reconcile(self.path))
        self.assertTrue(compare_parity(self.path)["parity"])

    def test_parity_detects_sabotaged_witness_even_with_recomputed_hash(self):
        self.sink.pop()
        original = self.report(VIOLATION)
        lean_stub = self.path / "lean-stub"
        output = self.path / "stub.json"
        lean_stub.write_text(
            "#!/bin/sh\n"
            "cat \"$1/stub.json\"\n"
            "exit 1\n",
            encoding="utf-8",
        )
        lean_stub.chmod(0o755)
        output.write_bytes(canonical_json(original))
        self.assertTrue(compare_parity(self.path, lean_bin=str(lean_stub))["parity"])
        sabotaged = deepcopy(original)
        sabotaged["violations"][0]["correlation_key"] = "43"
        sabotaged.pop("report_sha256")
        sabotaged["report_sha256"] = digest(sabotaged)
        output.write_bytes(canonical_json(sabotaged))
        result = subprocess.run(
            [sys.executable, "-B", "-m", "pg_failover_verify", "compare-parity", str(self.path),
             "--lean-bin", str(lean_stub)], capture_output=True,
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        details = json.loads(result.stdout)["differences"]
        self.assertEqual(details, {"lean": ["violations", "report_sha256", "canonical report"], "sql": []})
