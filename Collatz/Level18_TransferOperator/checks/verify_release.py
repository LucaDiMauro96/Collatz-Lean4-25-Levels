#!/usr/bin/env python3
"""Deterministic release checks for Level 18; does not invoke Lean or Lake."""
import argparse
import hashlib
import json
import re
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
CHECKS = LEVEL / "checks"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom")


def require(condition, message, failures):
    if not condition:
        failures.append(message)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    failures = []
    source_path = LEVEL / "CollatzTransferOperator.lean"
    source = source_path.read_text()
    sha = hashlib.sha256(source_path.read_bytes()).hexdigest()
    identity = json.loads((CHECKS / "source-identity.json").read_text())
    require(identity["sha256"] == sha, "source hash differs from the verified identity", failures)
    require(identity["lines"] == len(source.splitlines()), "source line count differs", failures)
    require(re.findall(r"^import\s+(\S+)", source, re.M) == ["Mathlib"],
            "the module must have exactly one import, Mathlib", failures)
    require("set_option warningAsError true" in source, "warningAsError missing", failures)
    require("set_option autoImplicit false" in source, "autoImplicit false missing", failures)
    hits = {word: len(re.findall(r"\b" + re.escape(word) + r"\b", source)) for word in FORBIDDEN}
    require(not any(hits.values()), f"forbidden source constructs: {hits}", failures)

    decl_pattern = re.compile(
        r"^\s*(?:private\s+)?(theorem|lemma|def|abbrev|inductive|structure|class)"
        r"\s+([A-Za-z_][A-Za-z0-9_\.]*)", re.M)
    declarations = decl_pattern.findall(source)
    require(len(declarations) == 212, f"expected 212 declarations, got {len(declarations)}", failures)
    require(len({name for _, name in declarations}) == len(declarations),
            "duplicate declaration source names", failures)

    log = (CHECKS / "axioms-build.log").read_text()
    reports = []
    pattern = re.compile(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
    for match in pattern.finditer(log):
        if match.group(3) is None:
            axioms = []
        else:
            axioms = [x.strip() for x in match.group(3).replace("\n", " ").split(",") if x.strip()]
        reports.append((match.group(1), axioms))
    require(len(reports) == 212, f"expected 212 axiom reports, got {len(reports)}", failures)
    bad = [(name, axioms) for name, axioms in reports if set(axioms) - ALLOWED]
    require(not bad, f"nonstandard axioms: {bad}", failures)
    require("sorryAx" not in log, "sorryAx in axiom log", failures)

    for name in ("direct-build.log", "lake-collatz.log", "axioms-build.log", "key-statements.log"):
        text = (CHECKS / name).read_text()
        require(not re.search(r"error:|warning:", text), f"diagnostic in {name}", failures)
    require("Build completed successfully (8725 jobs)." in (CHECKS / "lake-collatz.log").read_text(),
            "Lake 8725-job success marker missing", failures)
    key = (CHECKS / "KeyStatements.lean").read_text()
    require(len(re.findall(r"^#check ", key, re.M)) == 31, "expected 31 key #check lines", failures)

    resources = json.loads((CHECKS / "resources.json").read_text())
    summary = resources["summary"]
    require(summary["peak_under_8500000000"], "RSS peak budget failed", failures)
    require(summary["overhead_under_1500000000"], "RSS overhead budget failed", failures)
    for name, data in resources.items():
        if name != "summary":
            require(data["exit_status"] == 0, f"nonzero build status in {name}", failures)

    matrix = json.loads((LEVEL / "work" / "matrix_audit.json").read_text())
    require(matrix["status"] == "PASS", "exact matrix audit did not pass", failures)
    for row in matrix["reports"]:
        k = row["K"]
        require(row["history"] == [False] * (k - 1) + [True],
                f"wrong first-uniform history for K={k}", failures)

    result = {
        "status": "PASS" if not failures else "FAIL",
        "source_sha256": sha,
        "source_lines": len(source.splitlines()),
        "declarations": len(declarations),
        "axiom_reports": len(reports),
        "axiom_reports_without_axioms": sum(not axioms for _, axioms in reports),
        "allowed_axioms": sorted(ALLOWED),
        "forbidden_hits": hits,
        "ordinary_decide_occurrences": len(re.findall(r"\bdecide\b", source)),
        "key_statement_checks": 31,
        "lake_jobs": 8725,
        "resources": summary,
        "failures": failures,
    }
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(text)
    print(text, end="")
    raise SystemExit(1 if failures else 0)


if __name__ == "__main__":
    main()
