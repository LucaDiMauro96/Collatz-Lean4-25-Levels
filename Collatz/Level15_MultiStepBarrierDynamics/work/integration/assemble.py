#!/usr/bin/env python3
"""Assemble the standalone Level 15 module from local, audited bodies."""
from pathlib import Path
import hashlib
import os
import re

ROOT = Path(__file__).resolve().parent
COMPONENTS = ROOT / "components"
OUT = ROOT / "Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean"
MARKER = "-- @INTEGRATED_COMPONENTS@"

core_path = COMPONENTS / "00_Core.lean"
core = core_path.read_text(encoding="utf-8")
if core.count(MARKER) != 1:
    raise SystemExit(f"expected exactly one marker in {core_path}")
imports = [line for line in core.splitlines() if line.startswith("import ")]
if imports != ["import Mathlib"]:
    raise SystemExit(f"core imports must be exactly ['import Mathlib'], got {imports}")

bodies = []
for path in sorted(COMPONENTS.glob("*.inc.lean")):
    text = path.read_text(encoding="utf-8")
    if any(line.startswith("import ") for line in text.splitlines()):
        raise SystemExit(f"component must not add an import: {path}")
    bodies.append(f"\n/-! ## Integrated component: `{path.name}` -/\n\n{text.rstrip()}\n")
result = core.replace(MARKER, "".join(bodies))

# Cover every public declaration, not merely the components' featured theorems.
decl_pattern = re.compile(
    r"(?m)^\s*(?:@\[[^\n]+\]\s*)?"
    r"(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+"
    r"([A-Za-z0-9_.']+)"
)
declarations = decl_pattern.findall(result)
if len(declarations) != len(set(declarations)):
    duplicates = sorted({x for x in declarations if declarations.count(x) > 1})
    raise SystemExit(f"duplicate public declarations: {duplicates}")
printed = set(re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)\s*$", result))
reports = []
for name in declarations:
    full_name = "Nat.popCount" if name == "popCount" else f"CollatzBarrierDynamics.{name}"
    if full_name not in printed:
        reports.append(f"#print axioms {full_name}")
if reports:
    report_block = (
        "\n/-! Automatically generated complete public axiom coverage. -/\n"
        + "\n".join(reports)
        + "\n"
    )
    marker = "\nend CollatzBarrierDynamics\n"
    if result.count(marker) != 1:
        raise SystemExit("could not locate the unique public namespace ending")
    result = result.replace(marker, report_block + marker, 1)

tmp = OUT.with_suffix(".lean.tmp")
tmp.write_text(result, encoding="utf-8")
os.replace(tmp, OUT)
print(f"assembled {OUT.relative_to(ROOT)}")
print(f"components: {[p.name for p in sorted(COMPONENTS.glob('*.inc.lean'))]}")
print(f"public declarations: {len(declarations)}; generated axiom reports: {len(reports)}")
print(f"bytes: {len(result.encode('utf-8'))}")
print(f"sha256: {hashlib.sha256(result.encode('utf-8')).hexdigest()}")
