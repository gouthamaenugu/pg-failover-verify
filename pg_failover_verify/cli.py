"""Command-line entry points for evidence verification and parity."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from .reconciler import INVALID_INPUT, canonical_json, digest, read_json, reconcile
from .sql_baseline import sql_baseline


def _parity_diff(reference, candidate):
    if not isinstance(candidate, dict):
        return ["report is not an object"]
    fields = ("exit_code", "violations", "unknown_reasons", "report_sha256")
    differences = [field for field in fields
                   if canonical_json(reference[field]) != canonical_json(candidate.get(field))]
    preimage = {key: value for key, value in candidate.items() if key != "report_sha256"}
    if digest(preimage) != candidate.get("report_sha256"):
        differences.append("report_sha256 preimage")
    if canonical_json(reference) != canonical_json(candidate):
        differences.append("canonical report")
    return differences


def compare_parity(bundle_dir, *, lean_bin=None, pg_dsn=None):
    reference = reconcile(bundle_dir)
    sql = sql_baseline(bundle_dir, pg_dsn=pg_dsn)
    differences = {"sql": _parity_diff(reference, sql)}
    if lean_bin is not None:
        try:
            # The Lean executable takes an absolute bundle path and writes one JSON report.
            process = subprocess.run(
                [lean_bin, str(Path(bundle_dir).resolve())],
                capture_output=True, check=False, timeout=60,
            )
            candidate = read_json(process.stdout)
            differences["lean"] = _parity_diff(reference, candidate)
            if process.returncode != reference["exit_code"]:
                differences["lean"].append("process exit status")
        except (OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as error:
            differences["lean"] = [str(error)]
    return {
        "parity": not any(differences.values()),
        "compared": sorted(["python", *differences]),
        "differences": differences,
        "report": reference,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(prog="pg-failover-verify")
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("check", "sql-baseline", "compare-parity"):
        command = commands.add_parser(name)
        command.add_argument("bundle_dir", type=Path)
        command.add_argument("--json", action="store_true", help="emit compact canonical JSON")
        if name != "check":
            command.add_argument("--pg-dsn", help="use PostgreSQL for the SQL baseline")
        if name == "compare-parity":
            command.add_argument("--lean-bin", help="Lean parity executable")
    args = parser.parse_args(argv)
    if args.command == "compare-parity":
        report = compare_parity(args.bundle_dir, lean_bin=args.lean_bin, pg_dsn=args.pg_dsn)
        exit_code = 0 if report["parity"] else 1
    elif args.command == "sql-baseline":
        report = sql_baseline(args.bundle_dir, pg_dsn=args.pg_dsn)
        exit_code = report["exit_code"]
    else:
        report = reconcile(args.bundle_dir)
        exit_code = report["exit_code"]
    if args.json or args.command != "check":
        print(canonical_json(report).decode("ascii"))
    else:
        print(json.dumps(report, indent=2, sort_keys=True))
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
