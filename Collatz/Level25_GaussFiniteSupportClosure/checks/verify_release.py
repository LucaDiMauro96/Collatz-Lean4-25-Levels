#!/usr/bin/env python3
"""Fail-closed deterministic Level25 release checks; never invokes Lean or Lake."""
import argparse
import hashlib
import json
import re
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
CHECKS = LEVEL / "checks"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom")
NAMESPACE = "CollatzGaussClosure"
EXPECTED_SHA = "795b5fa47a84b5e5d2143ce3b5fe4dc451760417e28eeae1c48acdaa54951ad8"
EXPECTED_LINES = 5595
EXPECTED_BYTES = 243867
EXPECTED_DECLARATIONS = 644
EXPECTED_BASE = 503
EXPECTED_KEYS = 196
EXPECTED_JOBS = 8732
RSS_LIMIT = 13_000_000_000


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


def declaration_pattern():
    return re.compile(
        r"^[ \t]*(?:@\[[^\n]+\][ \t]*)?"
        r"(?:(?:private|protected|noncomputable)[ \t]+)*"
        r"(theorem|lemma|def|abbrev|inductive|structure|class)[ \t]+"
        r"([A-Za-z_][A-Za-z0-9_'\.]*)",
        re.M,
    )


def require(condition, message, failures):
    if not condition:
        failures.append(message)


def diagnostics(text):
    return re.findall(r"(?m)^.*(?:error|warning):.*$", text)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    failures = []
    source_path = LEVEL / "CollatzGaussClosure.lean"
    raw = source_path.read_bytes()
    source = raw.decode("utf-8")
    code = code_only(source)
    sha = hashlib.sha256(raw).hexdigest()
    require(sha == EXPECTED_SHA, "installed source hash differs from release pin", failures)
    require(len(source.splitlines()) == EXPECTED_LINES, "source line count mismatch", failures)
    require(len(raw) == EXPECTED_BYTES, "source byte count mismatch", failures)
    identity = json.loads((CHECKS / "source-identity.json").read_text())
    require(identity["sha256"] == sha and identity["lines"] == EXPECTED_LINES
            and identity["bytes"] == EXPECTED_BYTES and identity["declarations"] == 644,
            "source-identity.json is stale", failures)
    require(re.findall(r"(?m)^import[ \t]+(\S+)[ \t]*$", code) == ["Mathlib"],
            "sole import Mathlib required", failures)
    require("set_option warningAsError true" in code, "warningAsError missing", failures)
    require("set_option autoImplicit false" in code, "autoImplicit false missing", failures)
    hits = {word: len(re.findall(r"\b" + re.escape(word) + r"\b", code)) for word in FORBIDDEN}
    require(not any(hits.values()), f"forbidden constructs in code: {hits}", failures)
    require("Fin.univ" not in code and "Finset.univ" not in code,
            "finite-universe enumeration/filtering found", failures)
    require("λ" not in code, "lambda-token variable found", failures)
    require(not re.search(r"(?m)^def[ \t]+[^\n]*\bProp\b", code),
            "proposition-valued def found", failures)

    declarations = declaration_pattern().findall(code)
    require(len(declarations) == EXPECTED_DECLARATIONS,
            f"expected 644 declarations, got {len(declarations)}", failures)
    names = [name for _, name in declarations]
    require(len(set(names)) == EXPECTED_DECLARATIONS, "duplicate declaration names", failures)
    declaration_file = json.loads((LEVEL / "work/axiom-declarations.json").read_text())
    require([decl["name"] for decl in declaration_file] == names,
            "axiom declaration list differs from source", failures)

    sealed_path = ROOT / "Collatz/Level24_CyclotomicGaussEulerAssault/CollatzGaussEulerAssault.lean"
    sealed = sealed_path.read_text()
    require(hashlib.sha256(sealed.encode()).hexdigest()
            == "63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf",
            "sealed Level24 source hash changed", failures)
    expected_base = sealed.replace("CollatzGaussEulerAssault", NAMESPACE)
    require(source.startswith(expected_base), "release lacks exact renamed Level24 base", failures)
    require((LEVEL / "work/Level24Base.inc.lean").read_text() == expected_base,
            "Level24Base.inc.lean is stale", failures)
    base_declarations = json.loads(
        (ROOT / "Collatz/Level24_CyclotomicGaussEulerAssault/work/axiom-declarations.json").read_text())
    require([decl["name"] for decl in declaration_file[:EXPECTED_BASE]]
            == [decl["name"] for decl in base_declarations],
            "first 503 declarations differ from sealed base", failures)
    require((LEVEL / "work/IntegrationFull.lean").read_bytes() == raw,
            "IntegrationFull differs from installed source", failures)
    additions = (LEVEL / "work/Level25Additions.inc.lean").read_bytes()
    require(raw == expected_base.encode("utf-8") + additions,
            "source differs from exact base plus pinned additions", failures)
    require(hashlib.sha256(additions).hexdigest()
            == "167f01cc0c6b92e11d86826b22bf8b6f525da91b1bd93c49052bacab3499510a",
            "Level25 additions hash differs from independent pin", failures)

    log = (CHECKS / "axioms-build.log").read_text()
    pattern = re.compile(r"'(.+?)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
    reports = []
    for match in pattern.finditer(log):
        axioms = [] if match.group(3) is None else [
            item.strip() for item in match.group(3).replace("\n", " ").split(",") if item.strip()
        ]
        reports.append((match.group(1), axioms))
    expected_names = [f"{NAMESPACE}.{name}" for name in names]
    require([name for name, _ in reports] == expected_names,
            f"axiom coverage/order mismatch: {len(reports)} reports", failures)
    bad = [(name, axioms) for name, axioms in reports if set(axioms) - ALLOWED]
    require(not bad, f"nonstandard axioms: {bad}", failures)
    require("sorryAx" not in log, "sorryAx found", failures)
    axiom_summary = json.loads((CHECKS / "axioms-summary.json").read_text())
    require(axiom_summary["status"] == "PASS" and axiom_summary["reports"] == 644
            and axiom_summary["declarations"] == 644 and axiom_summary.get("bad", []) == []
            and axiom_summary.get("missing", []) == [],
            "axiom summary is not PASS 644/644", failures)
    axiom_table = (CHECKS / "axiom-table.md").read_text()
    require(len(re.findall(r"(?m)^\| \d+ \| `CollatzGaussClosure\.", axiom_table)) == 644,
            "axiom table does not contain 644 rows", failures)
    verification = (LEVEL / "VERIFICATION.md").read_text()
    require(axiom_table in verification, "VERIFICATION.md axiom table is stale", failures)
    axiom_source = (LEVEL / "work/CollatzGaussClosureAxioms.lean").read_text()
    require(axiom_source.startswith(source), "axiom source lacks exact installed prefix", failures)
    print_names = re.findall(r"(?m)^#print axioms (CollatzGaussClosure\.[A-Za-z0-9_']+)$", axiom_source)
    require(print_names == expected_names, "axiom #print coverage/order mismatch", failures)

    for name in ("direct-build.log", "lake-env-direct.log", "lake-collatz.log",
                 "axioms-build.log", "key-statements.log"):
        require(not diagnostics((CHECKS / name).read_text()), f"diagnostic in {name}", failures)
    for name in ("direct-build", "axioms-build", "mathlib-baseline"):
        data = json.loads((CHECKS / f"{name}.json").read_text())
        require(data["exit_code"] == 0 and not data["killed_for_rss"],
                f"failed monitor run: {name}", failures)
    lake_log = (CHECKS / "lake-collatz.log").read_text()
    require(f"Build completed successfully ({EXPECTED_JOBS} jobs)." in lake_log,
            "Lake 8732-job success marker missing", failures)

    key = (CHECKS / "KeyStatements.lean").read_text()
    key_names = re.findall(
        r"(?m)^#check (?:\(CollatzGaussClosure\.([A-Za-z0-9_']+) : _\)|CollatzGaussClosure\.([A-Za-z0-9_']+))\s*$",
        key)
    key_names = [left or right for left, right in key_names]
    require(len(key_names) == EXPECTED_KEYS and len(set(key_names)) == EXPECTED_KEYS,
            "KeyStatements does not contain 196 unique checks", failures)
    key_log = (CHECKS / "key-statements.log").read_text()
    key_reports = re.findall(r"(?m)^CollatzGaussClosure\.([A-Za-z0-9_']+)(?=\s|:)", key_log)
    require(key_reports == key_names,
            f"key log reports differ from checks: {len(key_reports)} versus {len(key_names)}", failures)
    base_key_text = (ROOT / "Collatz/Level24_CyclotomicGaussEulerAssault/checks/KeyStatements.lean").read_text()
    base_key_names = re.findall(r"(?m)^#check CollatzGaussEulerAssault\.([A-Za-z0-9_']+)\s*$",
                                base_key_text)
    require(len(base_key_names) == 55 and key_names[:55] == base_key_names,
            "first 55 checks differ from sealed public API", failures)
    require(key_names[55:] == names[EXPECTED_BASE:],
            "remaining checks are not all 141 new declarations in source order", failures)

    resources = json.loads((CHECKS / "resources.json").read_text())
    summary = resources["summary"]
    require(summary["peak_under_13000000000"], "RSS peak above 13GB", failures)
    require(summary["lake_jobs"] == EXPECTED_JOBS, "resource Lake job mismatch", failures)
    observed = {name: data["peak_rss_bytes"] for name, data in resources.items() if name != "summary"}
    peak_name = max(observed, key=observed.get)
    peak = observed[peak_name]
    baseline = resources["mathlib_baseline"]["peak_rss_bytes"]
    require(summary["peak_check"] == peak_name and summary["peak_rss_bytes"] == peak,
            "resource summary omits observed maximum", failures)
    require(summary["max_overhead_rss_bytes"] == peak - baseline,
            "resource baseline overhead is stale", failures)
    require(peak <= RSS_LIMIT, "observed RSS peak exceeds limit", failures)
    for name, data in resources.items():
        if name != "summary":
            require(data["exit_status"] == 0, f"nonzero build status in {name}", failures)
    for stem in ("lake-env-direct", "lake-collatz", "key-statements"):
        text = (CHECKS / f"{stem}.time").read_text()
        require(re.search(r"(?m)^\s*Exit status: 0$", text) is not None,
                f"nonzero/missing exit status in {stem}.time", failures)

    required = (
        "gaussCanonicalResidue_append_eq_self_iff", "gaussCanonicalResidue_parityWord_mod",
        "parityWord_eq_parityWord_iff_modEq", "parityWord_add",
        "uniform_suffix_all_true_escape", "gaussCanonicalResidue_append_replicate_true_size_ne_strong_25",
        "periodicPrefix_residue_dvd", "periodicPrefix_shell_escape",
        "periodic_rebel_word_escape_p2_p3", "audit_periodic_TT_residues_through_12",
        "audit_periodic_TTF_residues_through_12", "audit_periodic_TFT_residues_through_12",
        "audit_periodic_FTT_residues_through_12", "FiniteSupportNonTrappingDynamic",
        "finiteSupportNonTrapping_iff_dynamic", "finiteSupportNonTrapping_iff_no_rebel_orbit",
        "collatz_master_theorem_25", "no_minimalCounterexample_25",
    )
    for name in required:
        require(name in names, f"missing required Level25 declaration {name}", failures)
    for predicate in ("FiniteSupportNonTrapping", "FiniteSupportNonTrappingDynamic",
                      "NoCompensatedDropWindow"):
        require(f"abbrev {predicate}" in code, f"open predicate {predicate} is not an abbrev", failures)
        require(not re.search(r"\btheorem\s+[A-Za-z0-9_']+\s*:\s*"
                              + re.escape(predicate) + r"\s*:=", code),
                f"open predicate asserted as theorem: {predicate}", failures)
    require("theorem collatz_master_theorem_25\n    (hdynamic : FiniteSupportNonTrappingDynamic)\n    (hwindow : NoCompensatedDropWindow)" in code,
            "canonical master does not retain both dynamic/no-window premises", failures)

    sealed_log = (CHECKS / "level24-sealed-sources-verify.log").read_text()
    require(len(re.findall(r"(?m): OK$", sealed_log)) == 115 and "FAILED" not in sealed_log,
            "sealed Level24 non-Lake sources did not pass 115/115", failures)
    original_seal = (CHECKS / "level24-manifest-verify.log").read_text()
    require("lakefile.toml: FAILED" in original_seal
            and len(re.findall(r"(?m): FAILED$", original_seal)) == 1,
            "expected sole Level24 Lake-root mismatch not documented", failures)
    ledger = (LEVEL / "ledger.md").read_text()
    require("2. OPEN: Verità aritmetica di FiniteSupportNonTrapping" in ledger,
            "open FSNT ledger entry missing", failures)
    require("3. OPEN: Verità aritmetica di NoCompensatedDropWindow" in ledger,
            "open NoCompWindow ledger entry missing", failures)

    model_doc = (CHECKS / "12-model.md").read_text()
    require(EXPECTED_SHA in model_doc and "PASS_NO_GAP" in model_doc,
            "independent model document is missing or stale", failures)
    independent_path = CHECKS / "independent-installed-release.json"
    independent = json.loads(independent_path.read_text())
    require(independent["status"] == "PASS_NO_GAP" and independent["failures"] == []
            and all(independent["checks"].values()),
            "independent installed-source audit is not no-gap", failures)
    require(independent["source_sha256"] == EXPECTED_SHA
            and independent["declarations"] == EXPECTED_DECLARATIONS
            and independent["new_declarations"] == EXPECTED_DECLARATIONS - EXPECTED_BASE
            and independent["key_checks"] == EXPECTED_KEYS
            and independent["axiom_reports"] == EXPECTED_DECLARATIONS,
            "independent audit coverage mismatch", failures)
    reviewer_report = ROOT / ".ultramath/smy1sxyvx/m6/reports/actual-independent-audit.json"
    require(independent_path.read_bytes() == reviewer_report.read_bytes(),
            "release copy differs byte-for-byte from m6 report", failures)

    gate = (CHECKS / "siege-gate.log").read_text()
    require(gate.startswith("PROVED #11. The argument was checked by: lean, model."),
            "Siege gate does not allow PROVED #11 with lean and model", failures)
    require((LEVEL / "proof.md").read_text().splitlines()[2].startswith(
                "**Status:** `PROVED #11. The argument was checked by: lean, model.`"),
            "proof.md status does not match gate", failures)

    result = {
        "status": "PASS" if not failures else "FAIL",
        "source_sha256": sha,
        "source_lines": EXPECTED_LINES,
        "source_bytes": EXPECTED_BYTES,
        "declarations": len(declarations),
        "base_declarations": EXPECTED_BASE,
        "new_declarations": len(declarations) - EXPECTED_BASE,
        "axiom_reports": len(reports),
        "axiom_reports_without_axioms": sum(not axioms for _, axioms in reports),
        "allowed_axioms": sorted(ALLOWED),
        "forbidden_hits": hits,
        "ordinary_decide_occurrences": len(re.findall(r"\bdecide\b", code)),
        "key_statement_checks": len(key_names),
        "lake_jobs": EXPECTED_JOBS,
        "resources": summary,
        "independent_model_status": independent["status"],
        "nontrapping": "OPEN; equivalence proved, truth not asserted",
        "dynamic_nontrapping": "OPEN; explicit master premise",
        "no_compensated_drop_window": "OPEN; explicit master premise",
        "failures": failures,
    }
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(text)
    print(text, end="")
    raise SystemExit(1 if failures else 0)


if __name__ == "__main__":
    main()
