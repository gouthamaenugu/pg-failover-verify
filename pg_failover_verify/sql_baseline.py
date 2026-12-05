"""Multiset witnesses from independent SQL aggregates and joins."""

from contextlib import closing
import json
import sqlite3

from .reconciler import canonical_json, finish, load_evidence


_WITNESSES = """
WITH observed AS (
    SELECT event_key, COUNT(*) AS n
    FROM sink_effects GROUP BY event_key
), flags AS (
    SELECT CAST({param} AS INTEGER) AS stable_key_contract,
           CAST({param} AS INTEGER) AS source_complete,
           CAST({param} AS INTEGER) AS ancestry_valid,
           CAST({param} AS INTEGER) AS sealed
)
SELECT 'duplicateEffect', e.event_key, CAST(NULL AS TEXT), e.payload, e.payload, o.n
FROM source_effects e JOIN observed o ON e.event_key = o.event_key CROSS JOIN flags f
WHERE o.n > 1 AND f.ancestry_valid = 1
      AND (f.source_complete = 1 OR f.stable_key_contract = 1)
UNION ALL
SELECT 'digestMismatch', e.event_key, s.receipt, e.payload, s.payload, NULL
FROM source_effects e JOIN sink_effects s ON e.event_key = s.event_key CROSS JOIN flags f
WHERE e.payload <> s.payload AND f.ancestry_valid = 1
      AND (f.source_complete = 1 OR f.stable_key_contract = 1)
UNION ALL
SELECT 'missingEffect', e.event_key, NULL, e.payload, NULL, NULL
FROM source_effects e LEFT JOIN observed o ON e.event_key = o.event_key CROSS JOIN flags f
WHERE o.event_key IS NULL AND f.sealed = 1
UNION ALL
SELECT 'orphanSinkEffect', s.event_key, s.receipt, NULL, s.payload, NULL
FROM sink_effects s LEFT JOIN source_effects e ON s.event_key = e.event_key CROSS JOIN flags f
WHERE e.event_key IS NULL AND f.source_complete = 1 AND f.ancestry_valid = 1
"""

_AMBIGUOUS = """
SELECT EXISTS (SELECT 1 FROM sink_effects WHERE event_key IS NULL)
    OR EXISTS (
        SELECT 1 FROM source_effects GROUP BY event_key
        HAVING event_key IS NULL OR COUNT(*) > 1
    )
"""

_MULTISET = """
WITH counts AS (
    SELECT payload, COUNT(*) AS source_count, 0 AS sink_count FROM source_effects GROUP BY payload
    UNION ALL
    SELECT payload, 0, COUNT(*) FROM sink_effects GROUP BY payload
)
SELECT payload, CAST(SUM(source_count) AS BIGINT), CAST(SUM(sink_count) AS BIGINT) FROM counts
GROUP BY payload HAVING SUM(source_count) <> SUM(sink_count)
"""


def _run(conn, evidence, param):
    with closing(conn.cursor()) as cursor:
        for table, effects in (("source_effects", evidence.source), ("sink_effects", evidence.sink)):
            cursor.execute(f"CREATE TEMP TABLE {table} (event_key TEXT, payload TEXT, receipt TEXT PRIMARY KEY)")
            cursor.executemany(
                f"INSERT INTO {table} VALUES ({param}, {param}, {param})",
                [(row.key, row.payload_sha256, canonical_json(row.receipt.as_json()).decode("ascii"))
                 for row in effects],
            )
        cursor.execute(_AMBIGUOUS)
        if cursor.fetchone()[0] or evidence.unkeyed_divergent_ack:
            cursor.execute(_MULTISET)
            multiset = [{"payload_sha256": payload, "source_count": source_count, "sink_count": sink_count}
                        for payload, source_count, sink_count in cursor.fetchall()]
            return finish(evidence, [], True, multiset)

        cursor.execute(_WITNESSES.format(param=param), (
            int(evidence.unique_correlation_keys), int(evidence.source_complete),
            int(evidence.ancestry_valid), int(evidence.sealed),
        ))
        violations = []
        for kind, key, receipt, expected, actual, count in cursor.fetchall():
            witness = {"kind": kind, "correlation_key": key}
            if receipt is not None:
                witness["receipt"] = json.loads(receipt)
            if kind == "digestMismatch":
                witness.update(expected=expected, observed=actual)
            if kind == "duplicateEffect":
                witness["at_least"] = count
            violations.append(witness)

    return finish(evidence, violations, False, [])


def sql_baseline(path, *, pg_dsn=None):
    evidence = load_evidence(path)
    if isinstance(evidence, dict):
        return evidence
    if pg_dsn is not None:
        import psycopg

        with psycopg.connect(pg_dsn) as conn:
            return _run(conn, evidence, "%s")
    with closing(sqlite3.connect(":memory:")) as conn:
        return _run(conn, evidence, "?")
