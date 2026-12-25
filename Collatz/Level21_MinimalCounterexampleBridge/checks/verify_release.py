#!/usr/bin/env python3
"""Fail-closed deterministic Level 21 release checks; never invokes Lean or Lake."""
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


def code_only(text: str) -> str:
    out = []
    i = 0
    block = 0
    string = False
    while i < len(text):
        if block:
            if text.startswith("/-", i):
                out.extend("  ")
                block += 1
                i += 2
            elif text.startswith("-/", i):
                out.extend("  ")
                block -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif string:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                string = text[i] != '"'
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                out.extend(" " * (len(text) - i))
                i = len(text)
            else:
                out.extend(" " * (end - i))
                i = end
        elif text.startswith("/-", i):
            out.extend("  ")
            block = 1
            i += 2
        elif text[i] == '"':
            out.append(" ")
            string = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def require(condition, message, failures):
    if not condition:
        failures.append(message)


def declaration_pattern():
    return re.compile(
        r"^[ \t]*(?:@\[[^\n]+\][ \t]*)?"
        r"(?:(?:private|protected|noncomputable)[ \t]+)*"
        r"(theorem|lemma|def|abbrev|inductive|structure|class)[ \t]+"
        r"([A-Za-z_][A-Za-z0-9_'\.]*)",
        re.M,
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    failures = []
    source_path = LEVEL / "CollatzMinimalBridge.lean"
    source = source_path.read_text()
    code = code_only(source)
    source_bytes = source_path.read_bytes()
    sha = hashlib.sha256(source_bytes).hexdigest()
    identity = json.loads((CHECKS / "source-identity.json").read_text())
    require(identity["sha256"] == sha, "source hash differs from verified identity", failures)
    require(identity["lines"] == len(source.splitlines()), "source line count differs", failures)
    require(identity["bytes"] == len(source_bytes), "source byte count differs", failures)
    require(re.findall(r"(?m)^import[ \t]+(\S+)[ \t]*$", code) == ["Mathlib"], "sole import required", failures)
    require("set_option warningAsError true" in code, "warningAsError missing", failures)
    require("set_option autoImplicit false" in code, "autoImplicit false missing", failures)
    hits = {word: len(re.findall(r"\b" + re.escape(word) + r"\b", code)) for word in FORBIDDEN}
    require(not any(hits.values()), f"forbidden constructs in code: {hits}", failures)
    require("Fin.univ" not in code and "Finset.univ" not in code,
            "finite-universe enumeration/filtering found", failures)
    require("List.range'" in code and "countP" in code, "List/Nat counter missing", failures)

    declarations = declaration_pattern().findall(code)
    require(len(declarations) == 298, f"expected 298 declarations, got {len(declarations)}", failures)
    names = [name for _, name in declarations]
    require(len(set(names)) == 298, "duplicate declaration names", failures)
    declaration_file = json.loads((LEVEL / "work" / "axiom-declarations.json").read_text())
    require([decl["name"] for decl in declaration_file] == names,
            "axiom declaration list differs from source", failures)

    log = (CHECKS / "axioms-build.log").read_text()
    pattern = re.compile(r"'(.+?)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
    reports = []
    for match in pattern.finditer(log):
        axioms = [] if match.group(3) is None else [
            item.strip() for item in match.group(3).replace("\n", " ").split(",") if item.strip()
        ]
        reports.append((match.group(1), axioms))
    expected_names = [f"CollatzMinimalBridge.{name}" for name in names]
    require([name for name, _ in reports] == expected_names,
            f"axiom coverage/order mismatch: {len(reports)} reports", failures)
    bad = [(name, axioms) for name, axioms in reports if set(axioms) - ALLOWED]
    require(not bad, f"nonstandard axioms: {bad}", failures)
    require("sorryAx" not in log, "sorryAx found", failures)
    axiom_summary = json.loads((CHECKS / "axioms-summary.json").read_text())
    require(axiom_summary["status"] == "PASS" and axiom_summary["reports"] == 298,
            "axiom summary is not PASS 298/298", failures)
    axiom_table = (CHECKS / "axiom-table.md").read_text()
    require(len(re.findall(r"(?m)^\| \d+ \| `CollatzMinimalBridge\.", axiom_table)) == 298,
            "axiom table does not contain 298 declaration rows", failures)
    verification = (LEVEL / "VERIFICATION.md").read_text()
    require(axiom_table in verification, "VERIFICATION.md axiom table is stale", failures)

    for name in ("direct-build.log", "lake-collatz.log", "axioms-build.log", "key-statements.log"):
        text = (CHECKS / name).read_text()
        require("error:" not in text and "warning:" not in text, f"diagnostic in {name}", failures)
    for name in ("direct-build", "axioms-build", "mathlib-baseline"):
        data = json.loads((CHECKS / f"{name}.json").read_text())
        require(data["exit_code"] == 0 and not data["killed_for_rss"], f"failed monitor run: {name}", failures)
    lake_log = (CHECKS / "lake-collatz.log").read_text()
    require("Build completed successfully (8728 jobs)." in lake_log, "Lake success marker missing", failures)
    key = (CHECKS / "KeyStatements.lean").read_text()
    require(len(re.findall(r"(?m)^#check ", key)) == 36, "expected 36 key checks", failures)

    expected = {}
    with (ROOT / ".ultramath/smy1f466l/m8/shell_rebel_counts.tsv").open() as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            expected[int(row["L"]), int(row["k"])] = int(row["count"])
    require(len(expected) == 78, "expected 78 external rows", failures)
    for (shell, depth), value in sorted(expected.items()):
        for prefix in ("gaussRebelWordNatCount", "gaussRebelWordCount"):
            name = f"{prefix}_{shell}_{depth}"
            cert = re.compile(
                r"\btheorem\s+" + re.escape(name) + r"\s*:\s*" + prefix
                + r"\s+" + str(shell) + r"\s+" + str(depth) + r"\s*=\s*" + str(value) + r"\b"
            )
            require(cert.search(code) is not None, f"missing/wrong certificate {name}={value}", failures)
    empty_expected = {(shell, depth) for (shell, depth), value in expected.items() if value == 0}
    require(len(empty_expected) == 30, "expected 30 empty pairs", failures)
    for shell, depth in sorted(empty_expected):
        name = f"gaussRebelWordSet_empty_{shell}_{depth}"
        cert = re.compile(
            r"\btheorem\s+" + re.escape(name) + r"\s*:\s*gaussRebelWordSet\s+"
            + str(shell) + r"\s+" + str(depth) + r"\s*=\s*∅(?=\s)"
        )
        require(cert.search(code) is not None, f"missing empty-set theorem {name}", failures)
    require("theorem gaussRebelWordCount_eq_natCount" in code, "missing semantic List/Fin equivalence", failures)
    for name in ("parityWord_gaussCanonicalResidue", "mem_realizedParityWords_iff",
                 "mem_gaussRebelWordSet_iff", "gaussRebelWordSet_one_zero"):
        require(name in names, f"missing all-words/edge declaration {name}", failures)
    require(not re.search(r"\btheorem\s+[A-Za-z0-9_']+\s*:\s*FiniteSupportNonTrapping\b", code),
            "FiniteSupportNonTrapping is asserted as a theorem", failures)
    require("def FiniteSupportNonTrapping" in code, "NonTrapping predicate definition missing", failures)

    resources = json.loads((CHECKS / "resources.json").read_text())
    summary = resources["summary"]
    require(summary["peak_under_12000000000"], "RSS peak above 12GB", failures)
    require(summary["lake_jobs"] == 8728, "resource Lake job count mismatch", failures)
    for name, data in resources.items():
        if name != "summary":
            require(data["exit_status"] == 0, f"nonzero build status in {name}", failures)

    audit = json.loads((LEVEL / "work" / "audit_results.json").read_text())
    gauss = audit["gauss_and_level20"]
    require(gauss["status"] == "PASS" and gauss["words_checked_including_k0"] == 8191,
            "independent Gauss audit did not pass 8191 words", failures)
    require(gauss["pairs"] == 78 and gauss["empty_pairs"] == 30,
            "independent certificate audit coverage mismatch", failures)
    level20 = ROOT / "Collatz/Level20_FiniteSupportTruncation/CollatzFiniteSupportTruncation.lean"
    require(gauss["sealed_level20_sha256"] == hashlib.sha256(level20.read_bytes()).hexdigest(),
            "sealed Level 20 hash changed", failures)
    require(audit["nontrapping"]["status"] == "PASS_FINITE_AUDIT_NONTRAPPING_OPEN",
            "NonTrapping is not marked OPEN in the independent audit", failures)
    level20_manifest = (CHECKS / "level20-manifest-verify.log").read_text()
    require(len(re.findall(r"(?m): OK$", level20_manifest)) == 94 and "FAILED" not in level20_manifest,
            "sealed Level 20 manifest did not pass 94/94", failures)
    audit_log = (CHECKS / "direct-bridge-audit.log").read_text()
    require('"status": "PASS"' in audit_log and "Traceback" not in audit_log,
            "independent audit command failed", failures)
    independent = json.loads((CHECKS / "independent-installed-evidence.json").read_text())
    require(independent["status"] == "PASS" and independent["failures"] == []
            and independent["source_sha256"] == sha and independent["nontrapping"] == "OPEN",
            "independent installed-source model evidence failed", failures)
    require("NO GAP FOUND" in (CHECKS / "8-model.md").read_text(),
            "independent model no-gap statement missing", failures)

    gate = (CHECKS / "siege-gate.log").read_text()
    require(gate.startswith("PROVED #8."), "Siege gate does not allow PROVED #8", failures)
    require("7. OPEN: Verità aritmetica del predicato FiniteSupportNonTrapping" in (LEVEL / "ledger.md").read_text(),
            "open NonTrapping ledger entry missing", failures)
    require((LEVEL / "proof.md").read_text().splitlines()[2].startswith("**Status:** `PROVED #8."),
            "proof.md status does not match gate", failures)

    result = {
        "status": "PASS" if not failures else "FAIL",
        "source_sha256": sha,
        "source_lines": len(source.splitlines()),
        "source_bytes": len(source_bytes),
        "declarations": len(declarations),
        "axiom_reports": len(reports),
        "axiom_reports_without_axioms": sum(not axioms for _, axioms in reports),
        "allowed_axioms": sorted(ALLOWED),
        "forbidden_hits": hits,
        "ordinary_decide_occurrences": len(re.findall(r"\bdecide\b", code)),
        "nat_certificates": 78,
        "word_certificates": 78,
        "empty_finset_certificates": len(empty_expected),
        "key_statement_checks": 36,
        "lake_jobs": 8728,
        "resources": summary,
        "nontrapping": "OPEN; only conditional implications proved",
        "failures": failures,
    }
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(text)
    print(text, end="")
    raise SystemExit(1 if failures else 0)


if __name__ == "__main__":
    main()
