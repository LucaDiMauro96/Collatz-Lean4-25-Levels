#!/usr/bin/env python3
"""Prepare header-free current A/C/E/F fragments and deduplicate A against F.

All writes stay in m6/integrated. Inputs from other members are read-only.
No Lean/Lake invocation and no claim of elaboration are made.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

from lean_audit import banned_hits, public_declarations, sanitize_lean

ROOT = Path.cwd()
BASE = ROOT.parent
REPO = BASE.parent.parent
OUT = ROOT / "integrated"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_header(text: str) -> str:
    lines = [line for line in text.splitlines()
             if not line.startswith("import ") and not line.startswith("set_option ")]
    return "\n".join(lines).strip() + "\n"


def cut(text: str, start: str, stop: str) -> str:
    if text.count(start) != 1 or text.count(stop) != 1:
        raise RuntimeError(f"markers not unique: {start!r}, {stop!r}")
    before, rest = text.split(start, 1)
    _, after = rest.split(stop, 1)
    return before + stop + after


def affine_after_f(text: str) -> str:
    # F owns step/orbit/cycleOdds and their basic equations. Keep A's correction.
    text = cut(text, "/-- The accelerated Terras map:", "/-- The natural additive correction")
    text = cut(text, "@[simp] theorem cycleOdds_zero", "@[simp] theorem cycleCorrection_zero")
    text = cut(text, "/-- Exact doubling equation for an even accelerated step.",
               "/-- The exact affine equation over the naturals.")
    text = cut(text, "/-- There are at most `k` odd steps", "/-- Odd counts are monotone")
    # Current F exposes the same `Odd n` hypothesis as A. Older F snapshots
    # exposed a separate `_input` alias; the coordinator's aligned API wins.
    text = text.replace(
        "This component is self-contained apart from `Mathlib`. The correction is a",
        "This integrated fragment uses F's canonical step/orbit/count core and\notherwise only `Mathlib`. The correction is a",
        1,
    )
    return text.strip() + "\n"


def replace_once_or_present(text: str, old: str, new: str) -> str:
    if old in text:
        if text.count(old) != 1:
            raise RuntimeError(f"nonunique repair marker: {old!r}")
        return text.replace(old, new, 1)
    if new in text:
        return text
    raise RuntimeError(f"repair marker missing: {old!r}")


def repair_f(text: str) -> str:
    text = strip_header(text)
    text = replace_once_or_present(
        text,
        "  unfold parityWord\n  rw [List.get_ofFn]\n  rw [Fin.val_cast]",
        "  rw [List.get_eq_getElem]\n  simp [parityWord]",
    )
    old_add = """  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, parityWord_succ, ih, parityWord_succ,
        acceleratedOrbit_add, List.append_assoc]"""
    new_add = """  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, parityWord_succ, ih, parityWord_succ]
      have hv : parityVector n (j + k) =
          parityVector (acceleratedOrbit n j) k := by
        unfold parityVector
        rw [acceleratedOrbit_add]
      rw [hv, List.append_assoc]"""
    text = replace_once_or_present(text, old_add, new_add)
    old_count = """  rw [cycleOdds_eq_count_true, ← parityWord_length n k]
  exact List.count_true_add_count_false (parityWord n k)"""
    new_count = """  rw [cycleOdds_eq_count_true]
  exact (List.count_true_add_count_false (parityWord n k)).trans
    (parityWord_length n k)"""
    return replace_once_or_present(text, old_count, new_count)


def repair_c(text: str) -> str:
    text = strip_header(text)
    text = replace_once_or_present(text, "  field_simp [hq, hn]\n  <;> ring",
                                   "  field_simp [hq, hn]")
    text = replace_once_or_present(text, "exact mul_le_mul_iff_left₀ hp",
                                   "exact mul_le_mul_iff_right₀ hp")
    text = replace_once_or_present(text, "exact mul_lt_mul_iff_left₀ hp",
                                   "exact mul_lt_mul_iff_right₀ hp")
    return text


def main() -> None:
    OUT.mkdir(exist_ok=True)
    sources = {
        "00_OrbitWordInfrastructure.inc.lean": (
            BASE / "m3/OrbitWordInfrastructure.lean", repair_f),
        "10_AffineCorrection.afterF.inc.lean": (
            BASE / "m1/AffineCorrection.fragment.lean", affine_after_f),
        "15_AffineDataWord.inc.lean": (
            ROOT / "components/15_AffineDataWord.inc.lean", lambda x: x.strip() + "\n"),
        "20_ParityRigidity.inc.lean": (
            REPO / "Collatz/Level17_NonDescentRigidity/work/components/ParityRigidity.fragment.lean",
            lambda x: x.strip() + "\n"),
        "30_NonDescentCore.inc.lean": (BASE / "m7/NonDescentCore.lean", repair_c),
        "40_FiniteDescentComponent.inc.lean": (
            BASE / "m4/generated/FiniteDescentComponent.inc.lean", lambda x: x.strip() + "\n"),
        "45_ExtremalAffineChecks.inc.lean": (
            BASE / "m4/generated/ExtremalAffineChecks.inc.lean", lambda x: x.strip() + "\n"),
        "50_EdgeArithmetic.inc.lean": (BASE / "m5/EdgeArithmetic.lean", strip_header),
        "90_Integration.inc.lean": (ROOT / "components/90_Integration.inc.lean", lambda x: x.strip() + "\n"),
    }
    report = {"lean_invoked": False, "status": "STATIC_PREPARATION_ONLY", "files": []}
    texts: dict[str, str] = {}
    for name, (source, transform) in sources.items():
        raw = source.read_bytes()
        text = transform(raw.decode("utf-8"))
        clean = sanitize_lean(text)
        if any(line.strip().startswith(("import ", "set_option ")) for line in clean.splitlines()):
            raise RuntimeError(f"header command survived in {name}")
        hits = banned_hits(clean)
        if hits:
            raise RuntimeError(f"forbidden constructs in {name}: {hits}")
        declarations = public_declarations(text)
        (OUT / name).write_text(text, encoding="utf-8")
        texts[name] = text
        report["files"].append({
            "output": f"integrated/{name}", "source": os.path.relpath(source, BASE),
            "source_sha256": digest(raw), "output_sha256": digest(text.encode()),
            "public_declarations": len(declarations),
        })
    f_names = {d.name for d in public_declarations(texts["00_OrbitWordInfrastructure.inc.lean"])}
    a_names = {d.name for d in public_declarations(texts["10_AffineCorrection.afterF.inc.lean"])}
    overlap = sorted(f_names & a_names)
    if overlap:
        raise RuntimeError(f"A/F duplicate declarations remain: {overlap}")
    # Global duplicate/scope check before the assembler adds #print commands.
    combined = "\n".join(texts[name] for name in sources)
    declarations = public_declarations(combined)
    report["combined_public_declarations"] = len(declarations)
    report["a_f_overlap"] = overlap
    path = ROOT / "checks/preparation.json"
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
