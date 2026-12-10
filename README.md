# pg-failover-verify

[![CI](https://github.com/gouthamaenugu/pg-failover-verify/actions/workflows/ci.yml/badge.svg)](https://github.com/gouthamaenugu/pg-failover-verify/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/pg-failover-verify.svg)](https://pypi.org/project/pg-failover-verify/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0_(Pure_Core)-purple.svg)](formal/lean-toolchain)
[![Python 3.12](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](pyproject.toml)
[![DOI](https://zenodo.org/badge/github/1485292098.svg)](https://doi.org/10.5281/zenodo.25037109)

`pg-failover-verify` checks whether a bounded PostgreSQL workload survived failover and reached the sink with the expected committed effects.

## Architecture & Motivation

A source can commit orders 41 and 42. If the sink drops 41 and commits 42 twice, both sides still have two effects and a row-count check passes. The verifier uses correlation keys to match surviving source events to committed sink effects and payload digests to check their contents. It reports a missing effect for 41 and a duplicate effect for 42. Counting committed effects also exposes a repeated `ON CONFLICT DO UPDATE` even when the sink table count stays the same.

Promotion starts a new PostgreSQL timeline at a fork point. The old and promoted branches can write different changes at the same WAL byte position, so even `(sysid, commit_lsn, ordinal)` can collide. The verifier follows the fork history and keys receipts by `(sysid, origin_tli, commit_lsn, ordinal)`. Replays of the shared prefix map to the same receipt. Post-fork changes on different branches carry distinct origin timelines.

The lab uses PostgreSQL 18 `test_decoding`, Patroni, and a Python Kafka client. An independent source capture records the expected effects. The producer publishes source changes to Kafka, and the sink decoder records committed effects. Transactional logical WAL messages mark the source terminal and the sink barrier. Sealing a run requires verified ancestry, a complete source capture through the source terminal, matching Kafka terminals and committed offsets for all partitions, and a complete sink WAL drain through the matching barrier. The only application tables are `orders` and `orders_sink`.

## Formal Verification Core

The `formal/` project uses pure core Lean 4, pinned to `leanprover/lean4:v4.35.0`. It has zero external Lean package dependencies and uses zero Mathlib modules. The manifest records `"packages": []`. [Lake manifest](formal/lake-manifest.json)

With `elan` installed, run these commands from the repository root.

```sh
cd formal
lake build
lake env lean PgFailoverVerify/AxiomCheck.lean
```

`lake build` compiles the library and the native replay executable with `-DwarningAsError=true`. The library imports `AxiomCheck`, so the audit runs at compile time. The second command runs it directly. The audit verifies the 30 required theorem names and checks 954 project constants for axioms. The axiom set is a subset of `{propext, Quot.sound, Classical.choice}`, with 0 `sorry`. [Audit source](formal/PgFailoverVerify/AxiomCheck.lean)

| Theorem | What it establishes |
| --- | --- |
| [`raw_lsn_non_unique_across_promotion`](formal/PgFailoverVerify/Proofs.lean#L494) | A legal promotion can give two different changes the same raw WAL coordinate. Their canonical keys differ. |
| [`common_prefix_replay_same_key`](formal/PgFailoverVerify/Proofs.lean#L383) and [`timeline_scoped_key_injective`](formal/PgFailoverVerify/Proofs.lean#L413) | Under valid physical WAL, observations of the same change ID share a canonical key, and equal keys imply the same logical change. |
| [`observational_indistinguishability_row_count`](formal/PgFailoverVerify/Proofs.lean#L617) | The clean and drop-plus-duplicate fixtures have identical counts. The latter produces `missingEffect 41` and `duplicateEffect 42`. |
| [`unsealed_prefix_forces_unknown`](formal/PgFailoverVerify/Proofs.lean#L927) | Every sound verifier returns `UNKNOWN` for the fixture whose prefix admits both an agreeing completion and a dropped-effect completion. |
| [`reconcile_violation_sound`](formal/PgFailoverVerify/Proofs.lean#L1509) | A violation has a nonempty witness list, and each witness holds in every admissible completion. |
| [`reconcile_agree_iff`](formal/PgFailoverVerify/Proofs.lean#L1552) and [`reconcile_sealed_mismatch_complete`](formal/PgFailoverVerify/Proofs.lean#L1702) | `AGREE` is equivalent to valid, sealed, attributable evidence satisfying `RawAgreement`. A mismatch under those conditions produces a violation. |
| [`reconcile_unattributable_unknown`](formal/PgFailoverVerify/Proofs.lean#L1729) | Valid evidence with ambiguous attribution yields `UNKNOWN` with a nonempty reason list. |
| [`conflicting_prefork_payload_invalid`](formal/PgFailoverVerify/NegativeFixtures.lean#L45) | Conflicting payloads at the same canonical pre-fork coordinate produce `INVALID_INPUT` in the fixture. |
| [`tampered_barrier_digest_unknown`](formal/PgFailoverVerify/NegativeFixtures.lean#L313) and [`sink_wal_prior_run_unknown`](formal/PgFailoverVerify/NegativeFixtures.lean#L376) | A tampered barrier digest or a prior-run sink drain leaves its fixture unsealed and `UNKNOWN`. |

## CLI & Joint Parity Commands

Run from the repository root with Python 3.10 or newer. The offline commands and tests use the standard library, including SQLite for the default SQL baseline. Build Lean first to include it in parity.

```sh
python3 -B -m unittest discover -s tests -v
python3 -m pg_failover_verify check /path/to/bundle --json
python3 -m pg_failover_verify sql-baseline /path/to/bundle
python3 -m pg_failover_verify compare-parity /path/to/bundle
formal/.lake/build/bin/pg_failover_verify_lean /path/to/bundle
python3 -m pg_failover_verify compare-parity /path/to/bundle \
  --lean-bin formal/.lake/build/bin/pg_failover_verify_lean
```

The installed console command is `pg-failover-verify`. `sql-baseline` and `compare-parity` support `--pg-dsn` to use the PostgreSQL 18 SQL baseline with psycopg. The SQL baseline compares normalized WAL effect multisets with SQL joins and aggregates.

`check` and `sql-baseline` exit with `3` for invalid input, `1` for a violation, `2` for an incomplete or ambiguous result, and `0` for agreement, in that order of precedence. `compare-parity` exits with `0` when all requested implementations agree and `1` on any discrepancy. The Lean executable receives the absolute bundle directory as its only argument. It must emit one JSON report to stdout and exit with the report's exit code. Parity compares the complete canonical report, including the full witness lists and hash. The offline suite exercises that interface with a stub and confirms that a changed witness fails parity even when its verdict and exit code agree.

GitHub Actions runs the 47 Python unit tests on Python 3.12 and checks Python, SQLite, and native Lean parity on generated bundles. It also rejects a modified Lean witness and checks that the native stdin interface returns `UNKNOWN` for a scalar sink drain LSN without a run ID. [CI workflow](.github/workflows/ci.yml)

## Evidence bundle

The verifier reads four files in a directory. Each bundle covers one bounded workload and contains the source and sink WAL observations selected for that run.

| File | Required shape |
| --- | --- |
| `source.jsonl` | One source effect per line with `conn_tli`, `commit_lsn`, `ordinal`, `correlation_key`, and `payload_sha256`. |
| `sink_commits.jsonl` | One committed sink effect per line with the same field names, using sink WAL coordinates. |
| `kafka_offsets.json` | Object with a `terminals` array of acknowledged records and a `committed_offsets` object mapping decimal partition strings to exclusive group offsets. A value of `-1` denotes an uncommitted group offset. |
| `boundaries.json` | Run identity, topology, completeness assertions, and the PostgreSQL terminal evidence described below. |

WAL LSNs are unsigned integer byte positions or PostgreSQL LSN strings such as `"0/30007A8"`. An ordinal is zero-based within its decoded transaction and includes intervening entries for other tables and transactional messages. A canonical receipt serializes as `[sysid, origin_tli, commit_lsn, ordinal]`. A correlation key is a nonempty string or `null`. The lab uses the decimal order ID and computes each payload SHA-256 from canonical JSON of `{"order_id":41,"status":"status-41"}`.

The boundaries object has these fields.

| Field | Value |
| --- | --- |
| `run_id`, `topic`, `partitions` | Nonempty run and topic strings and the complete list of distinct nonnegative partition numbers. |
| `source_wal`, `sink_topology` | Each has a decimal-string `sysid`, integer `active_tli`, and `forks` object. A fork is keyed by its child timeline string and has `parent_tli` and `fork_lsn`. Timeline 1 has no fork entry. |
| `source_capture_complete`, `ancestry_valid` | Booleans for the independent source cut and validated history. |
| `unique_correlation_keys` | Optional boolean, default false. Set it when keyed events have a workload contract of one source event per key, including commits beyond an incomplete source capture. |
| `source_terminal` | PostgreSQL marker with `run_id`, positive `marker_seq`, and WAL `commit_lsn`. |
| `sink_barrier` | PostgreSQL barrier with `run_id`, `terminal_offsets_digest`, and WAL `commit_lsn`. |
| `sink_wal` | Decoder observation with `run_id`, boolean `sink_capture_complete`, and `drained_lsn`. |
| `client_acks` | Optional list of separately observed client acknowledgements with `conn_tli`, `commit_lsn`, and `ordinal`. |

Each acknowledged Kafka terminal has `run_id`, `topic`, `partition`, `source_terminal_lsn`, `terminal_offset`, and `next_offset`. The verifier requires one consistent current-run terminal per partition, the same source marker commit LSN, and `next_offset == terminal_offset + 1`. The barrier carries a SHA-256 digest of canonical JSON of the numeric `[[partition, terminal_offset], ...]` pairs sorted by partition. The consumer acknowledges the terminal offsets after committing the barrier. The sink drain must reach the barrier commit. A prefix can omit or use `null` for the boundary links it has yet to observe. Links from another run cannot close the chain.

Repeated exports of identical canonical receipts count once. A conflicting export at the same receipt is invalid input. The active timeline projects surviving source and sink receipts through their history; committed sink effects outside that projection are excluded from comparison. The report exposes acknowledged source commits on a divergent branch in `divergence.clientAckDivergence` and sink effects without a surviving source event in `divergence.orphanSinkEffects`. Ambiguous attribution yields payload multiset count differences and an uncertainty reason. The report's row counts compare distinct source and sink WAL effects. The live harness also records a sink table count so an upsert's unchanged row count can be compared with additional committed WAL effects.

Canonical JSON uses UTF-8, sorted object keys, ASCII escaping, and compact separators. `inputs_sha256` hashes canonical JSON of the sorted `[[filename, sha256_of_raw_file_bytes], ...]` manifest. `report_sha256` hashes the canonical report with that field omitted. The witness and diagnostic arrays have deterministic ordering.

The report includes `run_id`, `exit_code`, `verdict`, `sealed`, `violations`, `unknown_reasons`, `input_errors`, `divergence`, `row_counts`, `payload_multiset`, and both SHA-256 fields. Each violation has a `kind`. Missing, duplicate, digest, and orphan witnesses have a `correlation_key`. A duplicate carries the observed lower bound in `at_least`. Digest, orphan, and client acknowledgement witnesses identify the relevant physical `receipt`. Digest witnesses also include `expected` and `observed` payload digests. Sort witness objects by their canonical JSON bytes and reason strings lexicographically.

## Live Docker Lab

The lab runs a two-node PostgreSQL 18 source cluster with Patroni 4.1.5 and etcd 3.5.17, a Kafka 3.9.0 broker in KRaft mode, and a separate PostgreSQL 18 sink. Use a Docker host with an available daemon and the four images cached locally: `quay.io/coreos/etcd:v3.5.17`, `apache/kafka:3.9.0`, `postgres:18`, and a locally built `fov-patroni:18-4.1.5` image (PostgreSQL 18 + Patroni 4.1.5 + Python `psycopg 3.3.9` at `/opt/patroni/bin/python`, not published to a public registry; Compose disables pulling for offline lab reproducibility). The Lean formal proofs, Python reconciler, SQLite baseline, and CLI parity suite above run without Docker or `fov-patroni`. Run one copy of the drill at a time because cases reset the lab-owned orders tables and switch the Patroni leader. [Compose configuration](docker/compose.yaml)

```sh
mkdir -p runs
docker compose -f docker/compose.yaml up -d --no-build --pull never
docker compose -f docker/compose.yaml --profile drill run --rm -T --no-deps runner
docker compose -f docker/compose.yaml down
```

The runner discovers the initial primary, reads `dbname=postgres` and the standby physical slot from Patroni's generated connection settings, and sets `synchronized_standby_slots` to that slot on the active primary. Before switchover it checks both logical slots for permanent synced failover readiness and checks standby WAL replay. It then rebinds the physical slot gate to the new standby after promotion.

The nine cases each produce their own evidence bundle.

| Bundle | Scenario | Expected |
| --- | --- | --- |
| `clean-promotion` | Two orders commit in one transaction before switchover, and one order commits after it. | `AGREE` |
| `conflicting-pre-fork` | Change one live pre-fork observation's digest at its original coordinate. | `INVALID_INPUT` |
| `paused-prefix` | Pause the producer before it publishes order 42 and its terminal. Observe prior-run group offsets and cuts. | `UNKNOWN` |
| `paused-producer` | Resume the producer and capture the current run through its terminals. | `AGREE` |
| `producer-crash` | Exit the producer after Kafka Produce acknowledgement and before source slot feedback. | Same source receipt redelivered, `AGREE` with `ON CONFLICT DO NOTHING` |
| `sink-crash-append` | Exit the sink process after DB commit and before Kafka OffsetCommit, then replay in append mode. | `VIOLATION` with a second committed effect for order 41 |
| `sink-crash-do-nothing` | Replay after the same sink crash with `ON CONFLICT DO NOTHING`. | `AGREE` |
| `sink-crash-do-update` | Replay after the same sink crash with `ON CONFLICT DO UPDATE`. | `VIOLATION` even though the sink table has two rows |
| `drop-dup-41-42` | Drop 41 and commit 42 twice. | Two rows on each side, `VIOLATION` with `missingEffect 41` and `duplicateEffect 42` |

Each case writes its four input files and `drill.json` under `runs/<session>/<case>/`. The runner checks parity against both SQLite and PostgreSQL. For Lean parity in the container, pass `--lean-bin` after `runner` with a runnable Linux executable accessible under `/workspace`. You can also compare the bundles on the host afterwards.

The Kafka client uses plaintext TCP, manual partition assignment, and uncompressed, nontransactional magic-2 batches for the lab. Its wire formats follow the [Kafka 3.9 protocol](https://kafka.apache.org/39/design/protocol/). WAL parsing follows [PostgreSQL 18 test_decoding](https://www.postgresql.org/docs/18/test-decoding.html) and the slot checks follow [PostgreSQL 18 logical replication failover](https://www.postgresql.org/docs/18/logical-replication-failover.html).

## Related Verified Systems

- [`pg-valkey-invalidation`](https://github.com/gouthamaenugu/pg-valkey-invalidation) — Lean 4 verified fenced version-floor cache invalidation protocol & PG18/Redis race reproducer
- [`pg-mcp-governance-guard`](https://github.com/gouthamaenugu/pg-mcp-governance-guard) — Lean 4 verified PostgreSQL 18 SQL capability & governance guard MCP server
- [`geode-diagnostics-mcp`](https://github.com/gouthamaenugu/geode-diagnostics-mcp) — Lean 4 verified partial-member coverage honesty & read-only Apache Geode diagnostics MCP server

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
