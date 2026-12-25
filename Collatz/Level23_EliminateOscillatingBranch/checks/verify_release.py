#!/usr/bin/env python3
"""Fail-closed deterministic Level 23 release checks; never invokes Lean or Lake."""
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
    source_path = LEVEL / "CollatzEliminateOscillating.lean"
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
    require("λ" not in code, "lambda-token variable found", failures)
    require(not re.search(r"(?m)^def[ \t]+[^\n]*\bProp\b", code),
            "proposition-valued def found", failures)

    declarations = declaration_pattern().findall(code)
    require(len(declarations) == 450, f"expected 450 declarations, got {len(declarations)}", failures)
    names = [name for _, name in declarations]
    require(len(set(names)) == 450, "duplicate declaration names", failures)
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
    expected_names = [f"CollatzEliminateOscillating.{name}" for name in names]
    require([name for name, _ in reports] == expected_names,
            f"axiom coverage/order mismatch: {len(reports)} reports", failures)
    bad = [(name, axioms) for name, axioms in reports if set(axioms) - ALLOWED]
    require(not bad, f"nonstandard axioms: {bad}", failures)
    require("sorryAx" not in log, "sorryAx found", failures)
    axiom_summary = json.loads((CHECKS / "axioms-summary.json").read_text())
    require(axiom_summary["status"] == "PASS" and axiom_summary["reports"] == 450,
            "axiom summary is not PASS 450/450", failures)
    axiom_table = (CHECKS / "axiom-table.md").read_text()
    require(len(re.findall(r"(?m)^\| \d+ \| `CollatzEliminateOscillating\.", axiom_table)) == 450,
            "axiom table does not contain 450 declaration rows", failures)
    verification = (LEVEL / "VERIFICATION.md").read_text()
    require(axiom_table in verification, "VERIFICATION.md axiom table is stale", failures)

    for name in ("direct-build.log", "lake-collatz.log", "axioms-build.log", "key-statements.log"):
        text = (CHECKS / name).read_text()
        require("error:" not in text and "warning:" not in text, f"diagnostic in {name}", failures)
    for name in ("direct-build", "axioms-build", "mathlib-baseline"):
        data = json.loads((CHECKS / f"{name}.json").read_text())
        require(data["exit_code"] == 0 and not data["killed_for_rss"], f"failed monitor run: {name}", failures)
    lake_log = (CHECKS / "lake-collatz.log").read_text()
    require("Build completed successfully (8730 jobs)." in lake_log, "Lake success marker missing", failures)
    key = (CHECKS / "KeyStatements.lean").read_text()
    require(len(re.findall(r"(?m)^#check ", key)) == 50, "expected 50 key checks", failures)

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
    require(not re.search(r"\btheorem\s+[A-Za-z0-9_']+\s*:\s*OscillatingNonCompensation\b", code),
            "OscillatingNonCompensation is asserted as a theorem", failures)
    require(not re.search(r"\btheorem\s+[A-Za-z0-9_']+\s*:\s*NoCompensatedDropWindow\b", code),
            "NoCompensatedDropWindow is asserted as a theorem", failures)
    require("abbrev FiniteSupportNonTrapping" in code, "NonTrapping predicate definition missing", failures)
    require("abbrev OscillatingNonCompensation" in code, "NonCompensation predicate missing", failures)
    require("abbrev NoCompensatedDropWindow" in code, "NoCompensatedDropWindow predicate missing", failures)

    resources = json.loads((CHECKS / "resources.json").read_text())
    summary = resources["summary"]
    require(summary["peak_under_13000000000"], "RSS peak above 13GB", failures)
    require(summary["lake_jobs"] == 8730, "resource Lake job count mismatch", failures)
    for name, data in resources.items():
        if name != "summary":
            require(data["exit_status"] == 0, f"nonzero build status in {name}", failures)

    audit = json.loads((CHECKS / "independent-finite.json").read_text())
    gauss = audit["gauss"]
    require(gauss["entries_1_le_L_le_k_le_12"] == 78,
            "independent Gauss audit does not cover 78 entries", failures)
    sealed = gauss["sealed_level20_crosscheck"]
    require(sealed["exact_match"] and sealed["zero_entries"] == 30
            and sealed["nonzero_entries"] == 48,
            "independent Gauss/Level20 crosscheck failed", failures)
    reaches = audit["reaches_one"]
    require(reaches["all_times_verified_twice"] and reaches["bound_is_sharp"]
            and reaches["safe_uniform_bound"] == 150 and reaches["maximizers"] == [3711],
            "independent 4096-time audit failed", failures)
    fuel = json.loads((LEVEL / "work" / "finite_certificate_audit.json").read_text())
    require(fuel["max_first_accelerated_time"] == 150
            and fuel["max_time_maximizers"] == [3711]
            and fuel["bound_150_failures"] == [3711]
            and fuel["grouped_ordinary_time_checks"] == 4096
            and fuel["fused_direct_boundary_comparisons"] == 24571,
            "persistent fuel certificate audit mismatch", failures)
    arithmetic = json.loads((LEVEL / "work" / "arithmetic_audit.json").read_text())
    require(arithmetic["status"] == "PASS"
            and arithmetic["weighted_odd_sum_checks"] == 8385
            and arithmetic["critical_threshold_checks"] == 263343
            and arithmetic["cyclotomic_checks_k_3_through_24"] == 22,
            "coordinator arithmetic audit failed", failures)
    expected_maxima = [
        (0, 0), (0, 1), (2, 3), (4, 1), (20, 3), (76, 16), (152, 5),
        (520, 12), (1688, 130), (3376, 13), (10640, 37), (21280, 17), (65888, 35),
    ]
    require(len(arithmetic["maxima"]) == 13
            and [(row["max_wordCorrection"], row["max_nCrit"])
                 for row in arithmetic["maxima"]] == expected_maxima,
            "non-rebel joint maxima mismatch", failures)
    for k, pair in enumerate(expected_maxima):
        correction, critical = pair
        cert = f"theorem maxWordMetrics_{k} : maxWordMetrics {k} = ({correction}, {critical})"
        require(cert in code, f"missing/wrong joint certificate maxWordMetrics_{k}", failures)
    require("527345" not in code, "all-word correction maximum leaked into release", failures)
    for name in ("cycleCorrection_eq_weighted_odd_sum", "minimalCounterexample_no_even_tail_drop_window",
                 "collatz_of_single_nonTrapping_and_noCompWindow", "mem_boolWords_iff",
                 "wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le",
                 "three_pow_two_pow_sub_two_modEq"):
        require(name in names, f"missing required Level 23 declaration {name}", failures)
    sealed_log = (CHECKS / "level22-sealed-sources-verify.log").read_text()
    require(len(re.findall(r"(?m): OK$", sealed_log)) == 88 and "FAILED" not in sealed_log,
            "sealed Level 22 non-Lake sources did not pass 88/88", failures)
    original_seal = (CHECKS / "level22-manifest-verify.log").read_text()
    require("lakefile.toml: FAILED" in original_seal
            and len(re.findall(r"(?m): FAILED$", original_seal)) == 1,
            "expected sole Level 22 Lake-root mismatch not documented", failures)
    model_review = (CHECKS / "11-model.md").read_text()
    require("NO GAP FOUND" in model_review and sha in model_review,
            "independent model review missing or pinned to wrong source", failures)
    independent = json.loads((CHECKS / "independent-installed-release.json").read_text())
    require(independent["status"] == "PASS_NO_GAP_FOUND_IN_REVIEWED_SCOPE"
            and independent["failures"] == [] and independent["source"]["sha256"] == sha
            and independent["axioms"]["reports"] == 450
            and independent["word_metrics"]["depth_12"] == [65888, 35],
            "independent installed-release review failed", failures)

    gate = (CHECKS / "siege-gate.log").read_text()
    require(gate.startswith("PROVED #11."), "Siege gate does not allow PROVED #11", failures)
    require("2. OPEN: Verità aritmetica di FiniteSupportNonTrapping" in (LEVEL / "ledger.md").read_text(),
            "open NonTrapping ledger entry missing", failures)
    require("3. OPEN: Verità aritmetica di NoCompensatedDropWindow" in (LEVEL / "ledger.md").read_text(),
            "open NoCompensatedDropWindow ledger entry missing", failures)
    require("4. OPEN: Verità aritmetica di OscillatingNonCompensation" in (LEVEL / "ledger.md").read_text(),
            "open NonCompensation ledger entry missing", failures)
    require((LEVEL / "proof.md").read_text().splitlines()[2].startswith("**Status:** `PROVED #11."),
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
        "key_statement_checks": 50,
        "lake_jobs": 8730,
        "resources": summary,
        "fuel_chunk_certificates": 16,
        "joint_metric_certificates": 13,
        "max_word_metrics_12": [65888, 35],
        "nontrapping": "OPEN; only conditional implications proved",
        "no_compensated_drop_window": "OPEN; no finite global consistency claim",
        "oscillating_non_compensation": "OPEN; derived only from explicit no-window premise",
        "failures": failures,
    }
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(text)
    print(text, end="")
    raise SystemExit(1 if failures else 0)


if __name__ == "__main__":
    main()
