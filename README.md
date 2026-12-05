# pg-failover-verify

Verify a bounded PostgreSQL failover workload against committed sink WAL effects. The lab uses PostgreSQL 18 `test_decoding`, Patroni, and a Python Kafka client. Source and sink terminal markers are transactional logical WAL messages. The only application tables are `orders` and `orders_sink`.

## Offline commands

Run from the worktree root with Python 3.10 or newer. The offline commands and tests use the standard library.

```sh
python3 -m unittest discover -s tests
python3 -m pg_failover_verify check /path/to/bundle --json
python3 -m pg_failover_verify sql-baseline /path/to/bundle
python3 -m pg_failover_verify compare-parity /path/to/bundle
python3 -m pg_failover_verify compare-parity /path/to/bundle --lean-bin /path/to/lean-replay
```

The installed console command is `pg-failover-verify`. Both parity commands support `--pg-dsn` to use the PostgreSQL 18 SQL baseline with psycopg. The SQL baseline compares normalized WAL effect multisets with SQL joins and aggregates.

`check` and `sql-baseline` exit with `3` for invalid input, `1` for a violation, `2` for an incomplete or ambiguous result, and `0` for agreement, in that order of precedence. `compare-parity` exits with `0` when all requested implementations agree and `1` on any discrepancy. The Lean executable receives the absolute bundle directory as its only argument. It must emit one JSON report to stdout and exit with the report's exit code. Parity compares the complete canonical report, including the full witness lists and hash. The offline suite exercises that interface with a stub and confirms that a changed witness fails parity even when its verdict and exit code agree.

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

## Live lab

Use the coordinator's Docker host with all four images cached and an available daemon. Run one copy of the drill at a time because cases reset the lab-owned orders tables and switch the Patroni leader.

```sh
mkdir -p runs
docker compose -f docker/compose.yaml up -d --no-build --pull never
docker compose -f docker/compose.yaml --profile drill run --rm -T --no-deps runner
docker compose -f docker/compose.yaml down
```

The runner discovers the initial primary, reads `dbname=postgres` and the standby physical slot from Patroni's generated connection settings, and sets `synchronized_standby_slots` to that slot on the active primary. Before switchover it checks both logical slots for permanent synced failover readiness and checks standby WAL replay. It then rebinds the physical slot gate to the new standby after promotion.

| Case | Expected |
| --- | --- |
| Clean promotion with a two-order transaction before switchover and one order after it | `AGREE` |
| Producer paused before publishing order 42 and its terminal, with prior-run group offsets and cuts | `UNKNOWN`, then `AGREE` after resume |
| Producer process exits after Kafka Produce acknowledgement and before source slot feedback | Same source receipt redelivered, `AGREE` with `DO NOTHING` |
| Sink process exits after DB commit and before Kafka OffsetCommit, append mode | `VIOLATION` with a second committed effect for order 41 |
| Same sink crash with `ON CONFLICT DO NOTHING` | `AGREE` |
| Same sink crash with `ON CONFLICT DO UPDATE` | `VIOLATION` even though the sink table has two rows |
| Drop 41 and commit 42 twice | Two rows on each side, `VIOLATION` with `missingEffect 41` and `duplicateEffect 42` |
| Alter one live pre-fork observation's digest at its original coordinate | `INVALID_INPUT` |

Each case writes its four input files and `drill.json` under `runs/<session>/<case>/`. The runner checks parity against both SQLite and PostgreSQL. For Lean parity in the container, pass `--lean-bin` with a runnable Linux executable accessible under `/workspace`. You can also compare the bundles on the host afterwards.

The Kafka client uses plaintext TCP, manual partition assignment, and uncompressed, nontransactional magic-2 batches for the lab. Its wire formats follow the [Kafka 3.9 protocol](https://kafka.apache.org/39/design/protocol/). WAL parsing follows [PostgreSQL 18 test_decoding](https://www.postgresql.org/docs/18/test-decoding.html) and the slot checks follow [PostgreSQL 18 logical replication failover](https://www.postgresql.org/docs/18/logical-replication-failover.html).
