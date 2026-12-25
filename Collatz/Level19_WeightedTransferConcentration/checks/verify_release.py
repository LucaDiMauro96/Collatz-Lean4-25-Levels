#!/usr/bin/env python3
"""Deterministic Level 19 release checks; never invokes Lean or Lake."""
import argparse
import hashlib
import json
import re
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
CHECKS = LEVEL / "checks"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom")


def code_only(text):
    out = []
    i = 0
    block = 0
    string = False
    while i < len(text):
        if block:
            if text.startswith("/-", i):
                block += 1
                i += 2
            elif text.startswith("-/", i):
                block -= 1
                i += 2
            else:
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            else:
                string = text[i] != '"'
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i):
            block = 1
            i += 2
        elif text[i] == '"':
            string = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def require(condition, message, failures):
    if not condition:
        failures.append(message)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    failures = []
    source_path = LEVEL / "CollatzWeightedTransfer.lean"
    source = source_path.read_text()
    code = code_only(source)
    sha = hashlib.sha256(source_path.read_bytes()).hexdigest()
    identity = json.loads((CHECKS / "source-identity.json").read_text())
    require(identity["sha256"] == sha, "source hash differs from verified identity", failures)
    require(identity["lines"] == len(source.splitlines()), "source line count differs", failures)
    require(re.findall(r"^import\s+(\S+)", code, re.M) == ["Mathlib"],
            "expected sole import Mathlib", failures)
    require("set_option warningAsError true" in code, "warningAsError missing", failures)
    require("set_option autoImplicit false" in code, "autoImplicit false missing", failures)
    hits = {word: len(re.findall(r"\b" + re.escape(word) + r"\b", code)) for word in FORBIDDEN}
    require(not any(hits.values()), f"forbidden constructs in code: {hits}", failures)

    decl = re.compile(r"^[ \t]*(?:@\[[^\n]+\]\s*)?(?:private\s+)?"
                      r"(theorem|lemma|def|abbrev|inductive|structure|class)"
                      r"\s+([A-Za-z_][A-Za-z0-9_'\.]*)", re.M)
    declarations = decl.findall(code)
    require(len(declarations) == 321, f"expected 321 declarations, got {len(declarations)}", failures)
    require(len({name for _, name in declarations}) == 321, "duplicate declaration names", failures)

    log = (CHECKS / "axioms-build.log").read_text()
    pattern = re.compile(r"'(.+?)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
    reports = []
    for match in pattern.finditer(log):
        axioms = [] if match.group(3) is None else [
            x.strip() for x in match.group(3).replace("\n", " ").split(",") if x.strip()]
        reports.append((match.group(1), axioms))
    require(len(reports) == 321, f"expected 321 axiom reports, got {len(reports)}", failures)
    bad = [(name, axioms) for name, axioms in reports if set(axioms) - ALLOWED]
    require(not bad, f"nonstandard axioms: {bad}", failures)
    require("sorryAx" not in log, "sorryAx found", failures)

    for name in ("direct-build.log", "lake-collatz.log", "axioms-build.log", "key-statements.log"):
        require(not re.search(r"error:|warning:", (CHECKS / name).read_text()),
                f"diagnostic in {name}", failures)
    require("Build completed successfully (8726 jobs)." in (CHECKS / "lake-collatz.log").read_text(),
            "Lake 8726-job success marker missing", failures)
    key = (CHECKS / "KeyStatements.lean").read_text()
    require(len(re.findall(r"^#check ", key, re.M)) == 41, "expected 41 public checks", failures)
    for name in ("A-python-audit.log", "rebel-python-audit.log", "bridge-python-audit.log",
                 "projection-python-audit.log", "orbit-python-audit.log", "sparse-api-python-audit.log"):
        require("PASS" in (CHECKS / name).read_text().upper(), f"external audit failed: {name}", failures)

    resources = json.loads((CHECKS / "resources.json").read_text())
    summary = resources["summary"]
    for key_name in ("peak_under_8500000000", "peak_under_12000000000", "overhead_under_3000000000"):
        require(summary[key_name], f"resource gate failed: {key_name}", failures)
    for name, data in resources.items():
        if name != "summary":
            require(data["exit_status"] == 0, f"nonzero build status in {name}", failures)

    result = {
        "status": "PASS" if not failures else "FAIL",
        "source_sha256": sha,
        "source_lines": len(source.splitlines()),
        "declarations": len(declarations),
        "axiom_reports": len(reports),
        "axiom_reports_without_axioms": sum(not axioms for _, axioms in reports),
        "allowed_axioms": sorted(ALLOWED),
        "forbidden_hits": hits,
        "ordinary_decide_occurrences": len(re.findall(r"\bdecide\b", code)),
        "key_statement_checks": 41,
        "lake_jobs": 8726,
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
