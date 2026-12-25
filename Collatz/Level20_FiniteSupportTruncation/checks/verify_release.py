#!/usr/bin/env python3
"""Deterministic Level 20 release checks; never invokes Lean or Lake."""
import argparse
import csv
import hashlib
import json
import re
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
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
    source_path = LEVEL / "CollatzFiniteSupportTruncation.lean"
    source = source_path.read_text()
    code = code_only(source)
    sha = hashlib.sha256(source_path.read_bytes()).hexdigest()
    identity = json.loads((CHECKS / "source-identity.json").read_text())
    require(identity["sha256"] == sha, "source hash differs from verified identity", failures)
    require(identity["lines"] == len(source.splitlines()), "source line count differs", failures)
    require(re.findall(r"^import\s+(\S+)", code, re.M) == ["Mathlib"], "sole import required", failures)
    require("set_option warningAsError true" in code, "warningAsError missing", failures)
    require("set_option autoImplicit false" in code, "autoImplicit false missing", failures)
    hits = {word: len(re.findall(r"\b" + re.escape(word) + r"\b", code)) for word in FORBIDDEN}
    require(not any(hits.values()), f"forbidden constructs in code: {hits}", failures)

    decl = re.compile(r"^[ \t]*(?:@\[[^\n]+\]\s*)?(?:private\s+)?"
                      r"(theorem|lemma|def|abbrev|inductive|structure|class)"
                      r"\s+([A-Za-z_][A-Za-z0-9_'\.]*)", re.M)
    declarations = decl.findall(code)
    require(len(declarations) == 286, f"expected 286 declarations, got {len(declarations)}", failures)
    require(len({name for _, name in declarations}) == 286, "duplicate declaration names", failures)

    log = (CHECKS / "axioms-build.log").read_text()
    pattern = re.compile(r"'(.+?)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
    reports = []
    for match in pattern.finditer(log):
        axioms = [] if match.group(3) is None else [
            x.strip() for x in match.group(3).replace("\n", " ").split(",") if x.strip()]
        reports.append((match.group(1), axioms))
    require(len(reports) == 286, f"expected 286 axiom reports, got {len(reports)}", failures)
    bad = [(name, axioms) for name, axioms in reports if set(axioms) - ALLOWED]
    require(not bad, f"nonstandard axioms: {bad}", failures)
    require("sorryAx" not in log, "sorryAx found", failures)

    for name in ("direct-build.log", "lake-collatz.log", "axioms-build.log", "key-statements.log"):
        require(not re.search(r"error:|warning:", (CHECKS / name).read_text()),
                f"diagnostic in {name}", failures)
    require("Build completed successfully (8727 jobs)." in (CHECKS / "lake-collatz.log").read_text(),
            "Lake success marker missing", failures)
    key = (CHECKS / "KeyStatements.lean").read_text()
    require(len(re.findall(r"^#check ", key, re.M)) == 25, "expected 25 key checks", failures)

    expected = {}
    with (ROOT / ".ultramath/smy1f466l/m8/shell_rebel_counts.tsv").open() as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            expected[int(row["L"]), int(row["k"])] = int(row["count"])
    require(len(expected) == 78, "expected 78 external rows", failures)
    for (L, k), value in sorted(expected.items()):
        name = f"shellRebel_inter_card_cert_{L}_{k}"
        pattern = re.compile(r"theorem\s+" + re.escape(name) + r"\s*:\s*\n?\s*"
                             r"\(FiniteSupportShell\s+" + str(L) + r"\s+" + str(k) +
                             r"\s+∩\s+RebelSet\s+" + str(k) + r"\)\.card\s*=\s*" + str(value) + r"\b")
        require(pattern.search(code) is not None, f"missing/wrong certificate {name}={value}", failures)
    empty_expected = {(L, k) for (L, k), value in expected.items() if value == 0}
    require(len(empty_expected) == 30, "expected 30 empty pairs", failures)
    require("theorem shellRebel_inter_card_eq_natCount" in code, "missing semantic list/Fin equivalence", failures)
    require("List.range'" in code and "countP" in code, "direct natural counter missing", failures)

    resources = json.loads((CHECKS / "resources.json").read_text())
    summary = resources["summary"]
    require(summary["peak_under_12000000000"], "RSS peak above 12GB", failures)
    for name, data in resources.items():
        if name != "summary":
            require(data["exit_status"] == 0, f"nonzero build status in {name}", failures)
    for name in ("dp-python-audit.log", "direct-count-audit.log", "independent-E-python-audit.log",
                 "quasi-python-audit.log", "orbit-semantics-python-audit.log", "minimal-python-audit.log",
                 "count-assembly-python-audit.log", "support-python-audit.log"):
        text = (CHECKS / name).read_text()
        require("Traceback" not in text and "error:" not in text, f"external audit failed: {name}", failures)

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
        "intersection_certificates": len(expected),
        "empty_intersections": len(empty_expected),
        "key_statement_checks": 25,
        "lake_jobs": 8727,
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
