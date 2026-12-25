#!/usr/bin/env python3
"""Assemble the checked Level-12 components with one canonical base.

Declarations are preserved, comments are omitted, and fully qualified names
are emitted at root to avoid accidental namespace nesting.  Only the duplicate
base declarations listed explicitly below are removed.
"""
from __future__ import annotations
from pathlib import Path
import importlib.util
import re

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1]
SWARM = REPO / ".ultramath" / "smxz2k2j1"

spec = importlib.util.spec_from_file_location("audit_release", ROOT / "work" / "audit_release.py")
audit = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(audit)

DECL = re.compile(
    r"^(?P<attrs>@\[[^\]]*\]\s*)?"
    r"(?P<mods>(?:(?:private|protected|noncomputable)\s+)*)"
    r"(?P<kind>def|abbrev|theorem|lemma|structure|class|inductive|instance)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.!?]*)(?![A-Za-z0-9_'.!?])"
)
NS = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
END = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")


def declarations(path: Path) -> list[tuple[str, str]]:
    """Return (fully qualified name, declaration text with qualified header)."""
    text = audit.strip_comments_and_strings(path.read_text())
    records: list[tuple[str, str]] = []
    namespaces: list[str] = []
    current: list[str] = []
    current_name: str | None = None

    def flush() -> None:
        nonlocal current, current_name
        if current_name is not None:
            block = "\n".join(current).rstrip() + "\n"
            match = DECL.match(current[0].strip())
            assert match is not None, (path, current_name, current[0])
            short_name = current_name.rsplit(".", 1)[-1]
            replacement = (match.group(0)[:match.start("name")] + short_name +
                           match.string[match.end("name"):])
            lines = current.copy()
            leading = lines[0][:len(lines[0]) - len(lines[0].lstrip())]
            lines[0] = leading + replacement
            records.append((current_name, "\n".join(lines).rstrip() + "\n"))
        current = []
        current_name = None

    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            if current:
                current.append("")
            continue
        ns = NS.match(line)
        if ns:
            flush()
            namespaces.append(ns.group(1))
            continue
        end = END.match(line)
        if end:
            flush()
            if not namespaces:
                raise ValueError(f"unmatched end in {path}: {line}")
            namespaces.pop()
            continue
        match = DECL.match(line)
        if match:
            flush()
            name = ".".join(namespaces + [match.group("name")])
            current_name = name
            current = [raw]
            continue
        if line.startswith("#print") or line.startswith("set_option") or line.startswith("import"):
            flush()
            continue
        if current:
            current.append(raw)
        elif line in {"open Finset", "open ParityAudit"}:
            # No selected declaration requires a namespace-open command.
            continue
        elif line:
            raise ValueError(f"unhandled command in {path}: {line}")
    flush()
    if namespaces:
        raise ValueError(f"unclosed namespaces in {path}: {namespaces}")
    return records


BASE = SWARM / "m3" / "work" / "CollatzBitPotentialE.lean"
AC = SWARM / "m2" / "IntegrationCheck_AC.lean"
B = SWARM / "m8" / "CollatzBitPotential.lean"
D = SWARM / "m1" / "CollatzBitPotential_D.lean"
F = SWARM / "m7" / "CollatzBitPotentialAudit.lean"

AC_REMOVE = {
    "Nat.popCount", "Nat.popCount_zero", "Nat.popCount_one",
    "CollatzBitPotential.acceleratedStep", "CollatzBitPotential.acceleratedOrbit",
    "CollatzBitPotential.acceleratedOrbit_zero", "CollatzBitPotential.acceleratedOrbit_succ",
    "CollatzBitPotential.cycleOdds", "CollatzBitPotential.cycleOdds_zero",
    "CollatzBitPotential.zeroBits", "CollatzBitPotential.acceleratedStep_pos",
    "CollatzBitPotential.acceleratedOrbit_pos",
}
B_REMOVE = {
    "Nat.popCount", "Nat.popCount_zero", "Nat.popCount_one", "Nat.popCount_le_size",
    "zeroBits", "acceleratedStep", "acceleratedOrbit", "bitPotential",
}
D_REMOVE = {
    "CollatzBitPotential.acceleratedStep", "CollatzBitPotential.acceleratedOrbit",
    "CollatzBitPotential.cycleOdds", "CollatzBitPotential.acceleratedOrbit_zero",
    "CollatzBitPotential.acceleratedOrbit_succ", "CollatzBitPotential.cycleOdds_zero",
    "CollatzBitPotential.cycleOdds_succ", "CollatzBitPotential.LinearBitWindowCollatzConjecture",
}
F_REMOVE = {"Nat.popCount"}


def selected(path: Path, remove: set[str]) -> list[tuple[str, str]]:
    records = declarations(path)
    missing = remove - {name for name, _ in records}
    if missing:
        raise ValueError(f"expected declarations not found in {path}: {sorted(missing)}")
    return [(name, text) for name, text in records if name not in remove]


ac = selected(AC, AC_REMOVE)
b = selected(B, B_REMOVE)
d = selected(D, D_REMOVE)
f = selected(F, F_REMOVE)

# Canonicalize the two cycleOdds successor lemmas from A's Even-recursion to
# the Odd-recursion already owned by E/D.
def replace_once(records: list[tuple[str, str]], name: str, old: str, new: str) -> None:
    hits = 0
    for index, (record_name, text) in enumerate(records):
        if record_name == name:
            assert old in text, (name, old)
            records[index] = (record_name, text.replace(old, new, 1))
            hits += 1
    assert hits == 1, (name, hits)

replace_once(ac, "CollatzBitPotential.cycleOdds_succ_of_even",
             "  simp [cycleOdds, h]\n",
             "  have hno : ¬ Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h\n"
             "  simp [cycleOdds, hno]\n")
replace_once(ac, "CollatzBitPotential.cycleOdds_succ_of_odd",
             "  have hne : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr h\n"
             "  simp [cycleOdds, hne]\n",
             "  simp [cycleOdds, h]\n")
replace_once(b, "Nat.popCount_bit_false",
             "  simpa using popCount_bit false n (fun h => (hn h).elim)\n",
             "  simp\n")
replace_once(b, "Nat.popCount_bit_false",
             "{n : Nat} (hn : n ≠ 0)", "{n : Nat} (_hn : n ≠ 0)")

# Duplicate fully qualified names are forbidden, except that a theorem proved
# in E and its independently named D counterpart may coexist.
seen: dict[str, str] = {}
for origin, records in (("AC", ac), ("B", b), ("D", d), ("F", f)):
    for name, _ in records:
        if name in seen:
            raise ValueError(f"duplicate {name}: {seen[name]} and {origin}")
        seen[name] = origin

def emit_group(namespace: str, records: list[tuple[str, str]]) -> str:
    if not records:
        return ""
    body = "\n".join(text.rstrip() for _, text in records)
    return f"namespace {namespace}\n{body}\nend {namespace}\n"


def namespace_of(name: str, default: str) -> str:
    return name.rsplit(".", 1)[0] if "." in name else default


ac_nat = [(name, text) for name, text in ac if namespace_of(name, "") == "Nat"]
ac_main = [(name, text) for name, text in ac if namespace_of(name, "") != "Nat"]
b_nat = [(name, text) for name, text in b if namespace_of(name, "") == "Nat"]
b_main = [(name, text) for name, text in b if namespace_of(name, "") != "Nat"]

header = """import Mathlib

/-! Level 12: binary Hamming weight, zero bits, trailing blocks and potential.

The literal linear sparse-odd window is refuted at `n = 27` and no implication
from it is retained.  Potential drift remains an open conditional frontier,
not an asserted theorem.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

"""
base = BASE.read_text()
# E already owns the canonical base and closes both namespaces.
assert base.rstrip().endswith("end CollatzBitPotential")
base = base.replace("import Mathlib\n", "", 1)
parts = [header, base.rstrip(), "/-! Component A+C: canonical block bounds and initial even runs. -/\n",
         emit_group("Nat", ac_nat), emit_group("CollatzBitPotential", ac_main),
         "/-! Component B: exact trailing-one blocks. -/\n",
         emit_group("Nat", b_nat), emit_group("CollatzBitPotential", b_main),
         "/-! Component D: executable window audit and the n=27 counterexample. -/\n",
         emit_group("CollatzBitPotential", d),
         "/-! Component F: adversarial finite anchors. -/\n",
         emit_group("CollatzBitPotential.Audit", f)]
source = "\n".join(part.rstrip() for part in parts if part.strip()) + "\n"
zero_bit_header = "theorem zeroBits_orbit_block_le {n : ℕ} (hn : 0 < n) (k : ℕ) :"
zero_bit_doc = """/-- Equivalent to `size_orbit_add_k_le` by `zeroBits_add_popCount`; this
alias adds no independent zero-bit estimate.  The exact equivalence is
`zeroBits_orbit_block_le_iff_size_orbit_add_k_le`. -/
"""
assert source.count(zero_bit_header) == 1
source = source.replace(zero_bit_header, zero_bit_doc + zero_bit_header, 1)
equiv_header = "theorem zeroBits_orbit_block_le_iff_size_orbit_add_k_le (n k : ℕ) :"
equiv_doc = """/-- The zero-bit block inequality and the binary-size inequality have exactly
the same truth value, with no positivity or time hypothesis. -/
"""
assert source.count(equiv_header) == 1
source = source.replace(equiv_header, equiv_doc + equiv_header, 1)
output = ROOT / "work" / "CollatzBitPotential.assembled.lean"
output.write_text(source)
print(f"Assembled {len(ac)+len(b)+len(d)+len(f)} declarations around the E base")
print(f"AC={len(ac)} B={len(b)} D={len(d)} F={len(f)} lines={len(source.splitlines())}")
print(output)
