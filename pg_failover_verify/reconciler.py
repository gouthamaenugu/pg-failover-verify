"""Validate and reconcile a run's source, Kafka, and sink observations."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re

from .wal_capture import WalReceiptId, lsn_int, originTimeline


AGREE, VIOLATION, UNKNOWN, INVALID_INPUT = 0, 1, 2, 3
VERDICTS = ("AGREE", "VIOLATION", "UNKNOWN", "INVALID_INPUT")
MEMBERS = ("source.jsonl", "sink_commits.jsonl", "kafka_offsets.json", "boundaries.json")
_HEX = re.compile(r"[0-9a-f]{64}")
_SYSID = re.compile(r"[1-9][0-9]{0,19}")
_TLI = re.compile(r"[1-9][0-9]{0,9}")


def canonical_json(value) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                      allow_nan=False).encode("utf-8")


def digest(value) -> str:
    return sha256(canonical_json(value)).hexdigest()


def member_digest(members: dict[str, bytes]) -> str:
    return digest([[name, sha256(raw).hexdigest()] for name, raw in sorted(members.items())])


def terminal_offsets_digest(offsets: dict[int, int]) -> str:
    return digest([[partition, offset] for partition, offset in sorted(offsets.items())])


def _object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON object member")
        result[key] = value
    return result


def _non_json(_):
    raise ValueError("non-finite JSON number")


def read_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=_object, parse_constant=_non_json)


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _mapping(value):
    _require(type(value) is dict, "expected object")
    return value


def _array(value):
    _require(type(value) is list, "expected array")
    return value


def _string(value):
    _require(type(value) is str and value != "", "expected nonempty string")
    value.encode("utf-8")
    _require("\x00" not in value, "NUL in string")
    return value


def _int(value, minimum=0, maximum=2**63 - 1):
    _require(type(value) is int and minimum <= value <= maximum, "invalid integer")
    return value


def _timeline(value):
    return _int(value, 1, 2**32 - 1)


def _boolean(value):
    _require(type(value) is bool, "expected boolean")
    return value


def _lsn(value):
    position = lsn_int(value)
    _require(position > 0, "zero commit or drain LSN")
    return position


def _digest(value):
    _require(_HEX.fullmatch(_string(value)) is not None, "invalid SHA-256")
    return value


@dataclass(frozen=True)
class Topology:
    sysid: str
    active: int
    forks: dict[int, tuple[int, int]]

    @classmethod
    def from_json(cls, value):
        sysid = _string(value["sysid"])
        _require(_SYSID.fullmatch(sysid) is not None and int(sysid) < 2**64, "invalid system ID")
        active = _timeline(value["active_tli"])
        forks = {}
        for child_text, edge in _mapping(value["forks"]).items():
            _require(_TLI.fullmatch(child_text) is not None, "invalid timeline history key")
            child = _timeline(int(child_text))
            parent = _timeline(edge["parent_tli"])
            forks[child] = (parent, _lsn(edge["fork_lsn"]))
        _require(active == 1 or active in forks, "missing active timeline history")
        for child, (parent, at) in forks.items():
            _require(parent < child and (parent == 1 or parent in forks), "broken timeline history")
            _require(parent not in forks or forks[parent][1] <= at, "regressing fork LSN")
        return cls(sysid, active, forks)

    def receipt(self, value):
        observed = _timeline(value["conn_tli"])
        _require(observed == 1 or observed in self.forks, "missing observed timeline history")
        commit = _lsn(value["commit_lsn"])
        return WalReceiptId(self.sysid, originTimeline(observed, self.forks, commit),
                            commit, _int(value["ordinal"]))

    def survives(self, receipt):
        return receipt.origin_tli == originTimeline(self.active, self.forks, receipt.commit_lsn)


@dataclass(frozen=True)
class Effect:
    receipt: WalReceiptId
    key: str | None
    payload_sha256: str


@dataclass(frozen=True)
class Evidence:
    inputs_sha256: str
    run_id: str
    source: tuple[Effect, ...]
    sink: tuple[Effect, ...]
    source_complete: bool
    ancestry_valid: bool
    unique_correlation_keys: bool
    sealed: bool
    client_ack_divergence: tuple[dict, ...]
    unkeyed_divergent_ack: bool
    unknown_reasons: tuple[str, ...]


def _effects(rows, topology, member):
    deduplicated = {}
    for row in rows:
        receipt = topology.receipt(row)
        key = row["correlation_key"]
        effect = Effect(receipt, _string(key) if key is not None else None,
                        _digest(row["payload_sha256"]))
        previous = deduplicated.setdefault(receipt, effect)
        _require(previous == effect, f"conflicting canonical WAL receipt in {member}")
    return tuple(deduplicated.values())


def _run_link(boundary, field, run_id):
    link = boundary.get(field)
    if link is None:
        return None
    _mapping(link)
    return link if _string(link["run_id"]) == run_id else None


def _seal(boundary, kafka, source, sink, run_id):
    topic = _string(boundary["topic"])
    partitions = [_int(p, maximum=2**31 - 1) for p in _array(boundary["partitions"])]
    _require(partitions and len(partitions) == len(set(partitions)), "invalid partition list")

    source_terminal = _run_link(boundary, "source_terminal", run_id)
    barrier = _run_link(boundary, "sink_barrier", run_id)
    drain = _run_link(boundary, "sink_wal", run_id)
    terminal_lsn = None
    if source_terminal:
        _int(source_terminal["marker_seq"], minimum=1)
        terminal_lsn = _lsn(source_terminal["commit_lsn"])
        _require(all(row.receipt.commit_lsn < terminal_lsn for row in source),
                 "source effect is at or beyond its terminal marker")

    offsets = {}
    for marker in _array(kafka["terminals"]):
        _mapping(marker)
        if _string(marker["run_id"]) != run_id:
            continue
        _require(_string(marker["topic"]) == topic, "wrong topic for current run terminal")
        partition = _int(marker["partition"], maximum=2**31 - 1)
        _require(partition in partitions, "unexpected partition for current run terminal")
        at = _int(marker["terminal_offset"], maximum=2**63 - 2)
        _require(_int(marker["next_offset"]) == at + 1, "Kafka terminal next offset is not exclusive")
        pair = (at, _lsn(marker["source_terminal_lsn"]))
        _require(offsets.setdefault(partition, pair) == pair, "conflicting current run Kafka terminals")

    # Validate each observed link even when a different link is absent.
    barrier_lsn = _lsn(barrier["commit_lsn"]) if barrier else None
    barrier_digest = _digest(barrier["terminal_offsets_digest"]) if barrier else None
    drain_lsn = _lsn(drain["drained_lsn"]) if drain else None
    sink_complete = _boolean(drain["sink_capture_complete"]) if drain else False

    reasons = []
    if terminal_lsn is None:
        reasons.append("sourceTerminalMissing")
    terminals_bound = set(offsets) == set(partitions) and all(lsn == terminal_lsn for _, lsn in offsets.values())
    if not terminals_bound:
        reasons.append("kafkaTerminalsIncomplete")
    expected_digest = terminal_offsets_digest({p: at for p, (at, _) in offsets.items()})
    barrier_bound = (barrier_lsn is not None and barrier_digest == expected_digest
                     and all(row.receipt.commit_lsn < barrier_lsn for row in sink))
    if not barrier_bound:
        reasons.append("sinkBarrierUnbound")
    checkpoint = _mapping(kafka.get("committed_offsets", {}))
    if terminals_bound and barrier_bound and any(
        _int(checkpoint.get(str(p), -1), minimum=-1) <= offset for p, (offset, _) in offsets.items()
    ):
        reasons.append("sinkCheckpointIncomplete")
    if not (sink_complete and barrier_lsn is not None and drain_lsn >= barrier_lsn
            and all(row.receipt.commit_lsn <= drain_lsn for row in sink)):
        reasons.append("sinkWalIncomplete")
    return reasons


def load_evidence(path) -> Evidence | dict:
    path = Path(path)
    try:
        members = {name: (path / name).read_bytes() for name in MEMBERS}
    except OSError as error:
        name = Path(error.filename).name if error.filename else "bundle"
        return _invalid(None, f"cannot read {name}")
    inputs_sha256 = member_digest(members)
    try:
        boundary = _mapping(read_json(members["boundaries.json"]))
        kafka = _mapping(read_json(members["kafka_offsets.json"]))
        run_id = _string(boundary["run_id"])
        ancestry_valid = _boolean(boundary["ancestry_valid"])
        source_complete = _boolean(boundary["source_capture_complete"])
        unique_keys = _boolean(boundary.get("unique_correlation_keys", False))
        source_topology = Topology.from_json(_mapping(boundary["source_wal"]))
        sink_topology = Topology.from_json(_mapping(boundary["sink_topology"]))
        source_rows = [read_json(line) for line in members["source.jsonl"].split(b"\n") if line.strip()]
        sink_rows = [read_json(line) for line in members["sink_commits.jsonl"].split(b"\n") if line.strip()]
        source_effects = _effects(source_rows, source_topology, "source.jsonl")
        sink_effects = _effects(sink_rows, sink_topology, "sink_commits.jsonl")
        source = tuple(row for row in source_effects if source_topology.survives(row.receipt))
        sink = tuple(row for row in sink_effects if sink_topology.survives(row.receipt))

        source_keys = {row.receipt: row.key for row in source_effects}
        acks = set()
        unkeyed_divergent_ack = False
        for ack in _array(boundary.get("client_acks", [])):
            receipt = source_topology.receipt(ack)
            # Receipt-only acknowledgements get their key from the matching source effect.
            key = ack.get("correlation_key", source_keys.get(receipt))
            if key is not None:
                _string(key)
            if ancestry_valid and not source_topology.survives(receipt):
                if key is None:
                    unkeyed_divergent_ack = True
                else:
                    acks.add(receipt)
        reasons = _seal(boundary, kafka, source, sink, run_id)
        sealed = (not reasons) and source_complete and ancestry_valid
        if not source_complete:
            reasons.append("sourceCaptureIncomplete")
        if not ancestry_valid:
            reasons.append("ancestryUnverified")
        divergence = tuple({"receipt": receipt.as_json()} for receipt in sorted(acks))
        return Evidence(inputs_sha256, run_id, source, sink, source_complete, ancestry_valid,
                        unique_keys, sealed, divergence, unkeyed_divergent_ack, tuple(reasons))
    except (ValueError, KeyError, TypeError, AttributeError, RecursionError) as error:
        return _invalid(inputs_sha256, str(error))


def _invalid(inputs_sha256, message):
    return _report(inputs_sha256, None, INVALID_INPUT, [], [], False, [], None, [], [message])


def _report(inputs_sha256, run_id, code, violations, reasons, sealed, divergence,
            row_counts, payload_multiset, errors):
    report = {
        "inputs_sha256": inputs_sha256,
        "run_id": run_id,
        "exit_code": code,
        "verdict": VERDICTS[code],
        "sealed": sealed,
        "violations": sorted(violations, key=canonical_json),
        "unknown_reasons": sorted(set(reasons)),
        "input_errors": sorted(errors),
        "divergence": {
            "clientAckDivergence": sorted(divergence, key=canonical_json),
            "orphanSinkEffects": sorted(
                (w for w in violations if w["kind"] == "orphanSinkEffect"), key=canonical_json
            ),
        },
        "row_counts": row_counts,
        "payload_multiset": sorted(payload_multiset, key=canonical_json),
    }
    report["report_sha256"] = digest(report)
    return report


def finish(evidence, violations, ambiguous, payload_multiset):
    reasons = list(evidence.unknown_reasons)
    if ambiguous:
        violations = []
        reasons.append("ambiguousPayloadAttribution")
    else:
        violations = [*violations, *({"kind": "clientAckDivergence", **ack}
                                     for ack in evidence.client_ack_divergence)]
    code = VIOLATION if violations else UNKNOWN if reasons else AGREE
    source_count, sink_count = len(evidence.source), len(evidence.sink)
    counts = {
        "source_count": source_count,
        "sink_count": sink_count,
        "counts_equal": source_count == sink_count,
        "exact_violation_count": len(violations),
    }
    return _report(evidence.inputs_sha256, evidence.run_id, code, violations, reasons,
                   evidence.sealed, evidence.client_ack_divergence, counts, payload_multiset, [])


def reconcile(path) -> dict:
    evidence = load_evidence(path)
    if isinstance(evidence, dict):
        return evidence

    source_by_key = defaultdict(list)
    sink_by_key = defaultdict(list)
    for effect in evidence.source:
        source_by_key[effect.key].append(effect)
    for effect in evidence.sink:
        sink_by_key[effect.key].append(effect)

    ambiguous = (
        None in source_by_key or None in sink_by_key or evidence.unkeyed_divergent_ack
        or any(len(rows) > 1 for rows in source_by_key.values())
    )
    if ambiguous:
        source_counts = Counter(row.payload_sha256 for row in evidence.source)
        sink_counts = Counter(row.payload_sha256 for row in evidence.sink)
        multiset = [{"payload_sha256": payload, "source_count": source_counts[payload],
                     "sink_count": sink_counts[payload]}
                    for payload in source_counts.keys() | sink_counts.keys()
                    if source_counts[payload] != sink_counts[payload]]
        return finish(evidence, [], True, multiset)

    definitive_source = evidence.source_complete and evidence.ancestry_valid
    stable_attribution = evidence.ancestry_valid and (evidence.source_complete or evidence.unique_correlation_keys)
    violations = []
    for key in source_by_key.keys() | sink_by_key.keys():
        expected = source_by_key.get(key, [])
        observed = sink_by_key.get(key, [])
        if not expected:
            if definitive_source:
                violations.extend({"kind": "orphanSinkEffect", "correlation_key": key,
                                   "receipt": row.receipt.as_json()} for row in observed)
            continue
        if len(observed) > 1 and stable_attribution:
            violations.append({"kind": "duplicateEffect", "correlation_key": key,
                               "at_least": len(observed)})
        if stable_attribution:
            for row in observed:
                if row.payload_sha256 != expected[0].payload_sha256:
                    violations.append({
                        "kind": "digestMismatch", "correlation_key": key,
                        "receipt": row.receipt.as_json(), "expected": expected[0].payload_sha256,
                        "observed": row.payload_sha256,
                    })
        if not observed and evidence.sealed:
            violations.append({"kind": "missingEffect", "correlation_key": key})
    return finish(evidence, violations, False, [])


def write_bundle(path, source, sink, kafka, boundaries):
    path = Path(path)
    path.mkdir(parents=True, exist_ok=True)
    for name, rows in (("source.jsonl", source), ("sink_commits.jsonl", sink)):
        (path / name).write_bytes(b"".join(canonical_json(row) + b"\n" for row in rows))
    for name, value in (("kafka_offsets.json", kafka), ("boundaries.json", boundaries)):
        (path / name).write_bytes(canonical_json(value) + b"\n")
