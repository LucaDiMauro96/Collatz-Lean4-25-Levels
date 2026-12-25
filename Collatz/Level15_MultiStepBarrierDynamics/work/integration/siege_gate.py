#!/usr/bin/env python3
"""Fail closed on stale, missing, conditional, or overclaimed release evidence."""
from __future__ import annotations
from pathlib import Path
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = ROOT / "checks"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def axiom_rows(log: str) -> dict[str, list[str]]:
    rows: dict[str, list[str]] = {}
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", log, re.S):
        name, body = match.groups()
        rows[name] = sorted(x.strip() for x in body.replace("\n", " ").split(",") if x.strip())
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", log):
        rows.setdefault(match.group(1), [])
    return rows


def main() -> int:
    errors: list[str] = []
    status = json.loads((ROOT / "status.json").read_text())
    source_summary = json.loads((CHECKS / "source-summary.json").read_text())
    axiom_summary = json.loads((CHECKS / "axioms-summary.json").read_text())
    finite_summary = json.loads((CHECKS / "finite-structure.json").read_text())
    main_path = ROOT / status["mainModule"]["path"]
    finite_path = ROOT / status["finiteModule"]["path"]
    main_raw = main_path.read_text()
    finite_raw = finite_path.read_text()

    if status["literalObjective"] != "REFUTED":
        errors.append("literal objective must remain REFUTED")
    if source_summary["sha256"] != sha(main_path):
        errors.append("stale main source summary")
    if source_summary["errors"] or axiom_summary["errors"]:
        errors.append("main source/axiom audit has errors")
    for key, expected in (("declarationCount", 418),):
        if source_summary[key] != expected:
            errors.append(f"main {key} is {source_summary[key]}, expected {expected}")
    if axiom_summary["reportCount"] != 418 or axiom_summary["missingPublic"]:
        errors.append("main public axiom coverage is incomplete")
    if source_summary["attributes"] != ["reducible", "simp"] or source_summary["apostropheDeclarationNames"]:
        errors.append("unexpected main attributes or apostrophe declarations")
    if finite_summary["sha256"] != sha(finite_path):
        errors.append("stale finite source summary")
    if finite_summary["publicDeclarationCount"] != 271 or finite_summary["publicAxiomPrintCount"] != 271:
        errors.append("finite public declaration/report count mismatch")
    if finite_summary["missingPublicAxiomPrints"]:
        errors.append("finite public axiom prints missing")
    if finite_summary["attributes"] != ["reducible"] or finite_summary["apostropheDeclarationNames"]:
        errors.append("unexpected finite attributes or apostrophe declarations")
    if finite_summary["c12Failures"] != [31] or finite_summary["leastIntegerC"] != 13:
        errors.append("finite sharpness data mismatch")
    if finite_summary["witnessesIndependentlyReplayed"] != 65533:
        errors.append("finite independent witness replay incomplete")
    if finite_summary["chunkCount"] != 256 or not finite_summary["dispatchCoversAllChunksInOrder"]:
        errors.append("finite chunk dispatch mismatch")
    if not (128 <= finite_summary["chunkSizeMin"] <= finite_summary["chunkSizeMax"] <= 256):
        errors.append("finite chunk size outside 128..256")

    main_log = (CHECKS / "build.log").read_text()
    if "EXIT=0" not in main_log or re.search(r"\b(?:error|warning):|sorryAx", main_log):
        errors.append("main local build is not clean")
    if status["mainModule"]["localReplay"] != "VERIFIED":
        errors.append("main local replay not marked verified")
    if status["mainModule"].get("includesFiniteC13") is not True:
        errors.append("main module does not include finite_c13")
    if status["mainModule"].get("includesRevisedBlockPotentialSigns") is not True:
        errors.append("main module does not include revised block potential signs")
    for required in ("finite_c13", "finite_c13_isLeast", "blockPotentialChange_eq", "blockPotentialChange_sign", "smallBlock_residue_all_potential_signs"):
        if not re.search(rf"\b(?:theorem|lemma)\s+{required}\b", main_raw):
            errors.append(f"required integrated theorem absent from main: {required}")
    main_hash_file = CHECKS / "main-replay-source.sha256"
    if not main_hash_file.exists() or sha(main_path) not in main_hash_file.read_text():
        errors.append("main replay source hash missing or stale")

    if status["finiteModule"]["localReplay"] != "VERIFIED":
        errors.append("finite augmented module has not been locally replayed")
    finite_log_path = CHECKS / "finite-c13-build.log"
    finite_log = finite_log_path.read_text() if finite_log_path.exists() else ""
    if "EXIT=0" not in finite_log or re.search(r"\b(?:error|warning):|sorryAx", finite_log):
        errors.append("finite local build is not clean")
    finite_hash_file = CHECKS / "finite-c13-replay-source.sha256"
    if not finite_hash_file.exists() or sha(finite_path) not in finite_hash_file.read_text():
        errors.append("finite replay source hash missing or stale")
    finite_printed = set(re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)\s*$", finite_raw))
    finite_axioms = axiom_rows(finite_log)
    if finite_printed - finite_axioms.keys():
        errors.append(f"finite missing axiom reports: {sorted(finite_printed - finite_axioms.keys())}")
    for name, axioms in finite_axioms.items():
        if set(axioms) - ALLOWED:
            errors.append(f"finite declaration {name} has disallowed axioms {axioms}")

    for item in status["items"]:
        code = item["status"]
        if code in {"PROVED", "REFUTED", "CONDITIONAL"}:
            theorem = item.get("theorem", "")
            if not theorem or not re.search(rf"\b(?:theorem|lemma)\s+{re.escape(theorem)}\b", main_raw + finite_raw):
                errors.append(f"missing proved declaration for {item['name']}: {theorem}")
        if code == "CONDITIONAL" and not item.get("premise"):
            errors.append(f"conditional item lacks explicit premise: {item['name']}")
        if code == "NOT_YET" and item.get("theorem"):
            errors.append(f"NOT_YET item unexpectedly claims theorem: {item['name']}")
        if code == "EXTERNAL" and not (ROOT / item.get("data", "")).exists():
            errors.append(f"external data missing: {item['name']}")
        if code not in {"PROVED", "REFUTED", "CONDITIONAL", "NOT_YET", "EXTERNAL"}:
            errors.append(f"unknown status {code}: {item['name']}")

    report = {
        "literalObjective": status["literalObjective"],
        "mainDeclarations": source_summary["declarationCount"],
        "mainAxiomReports": axiom_summary["reportCount"],
        "mainIncludesFiniteC13": status["mainModule"].get("includesFiniteC13") is True,
        "mainIncludesRevisedBlockPotentialSigns": status["mainModule"].get("includesRevisedBlockPotentialSigns") is True,
        "finiteDeclarations": finite_summary["publicDeclarationCount"],
        "finiteAxiomReports": len(finite_axioms),
        "errors": errors,
        "pass": not errors,
    }
    (CHECKS / "siege-gate.json").write_text(json.dumps(report, indent=2) + "\n")
    (CHECKS / "siege-gate.log").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
