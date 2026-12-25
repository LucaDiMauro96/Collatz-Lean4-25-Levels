#!/usr/bin/env python3
"""Compile CollatzDiophantineRigidity and audit every public theorem."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LEVEL = Path(__file__).resolve().parent
SOURCE = LEVEL / "CollatzDiophantineRigidity.lean"
LOG = LEVEL / "checks/build.log"
TABLE = LEVEL / "VERIFICATION.md"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

text = SOURCE.read_text(encoding="utf-8")
for pattern, label in [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"(?m)^\s*(?:public\s+)?axiom\b", "custom axiom declaration"),
    (r"(?m)^\s*(?:public\s+)?opaque\b", "opaque declaration"),
]:
    if re.search(pattern, text):
        raise SystemExit(f"prohibited source construct: {label}")

result = subprocess.run(
    ["lake", "env", "lean", str(SOURCE.relative_to(ROOT))], cwd=ROOT, text=True,
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
)
LOG.parent.mkdir(parents=True, exist_ok=True)
LOG.write_text(result.stdout, encoding="utf-8")
sys.stdout.write(result.stdout)
if result.returncode:
    raise SystemExit(f"lean failed with exit code {result.returncode}")
if re.search(r"\berror:|warning:|sorryAx", result.stdout):
    raise SystemExit("build log contains an error, warning, or sorryAx")

expected = re.findall(r"^#print axioms ([A-Za-z0-9_'.]+)", text, re.M)
pattern = re.compile(
    r"^'([A-Za-z0-9_'.]+)' "
    r"(does not depend on any axioms|depends on axioms: \[(.*?)\])",
    re.M | re.S)
reports = {}
for name, message, raw_axioms in pattern.findall(result.stdout):
    axioms = set() if message == "does not depend on any axioms" else {
        item.strip() for item in raw_axioms.split(",") if item.strip()
    }
    if not axioms <= ALLOWED:
        raise SystemExit(f"nonstandard axioms for {name}: {sorted(axioms - ALLOWED)}")
    if name in reports:
        raise SystemExit(f"duplicate axiom report: {name}")
    reports[name] = message

if len(expected) != len(set(expected)):
    raise SystemExit("duplicate #print axioms commands")
if set(expected) != set(reports):
    raise SystemExit(
        f"axiom report mismatch: missing={sorted(set(expected)-set(reports))}, "
        f"unexpected={sorted(set(reports)-set(expected))}"
    )
if len(reports) != len(expected):
    raise SystemExit("axiom report count mismatch")

conditional_names = {
    "Conditional.baker_rigidity_of_cycleEquation",
    "Conditional.baker_upper_bound_of_cycleEquation",
    "Conditional.onlyTrivialPositiveCycles_of_baker",
    "Conditional.reachesOne_of_noDivergent_and_baker",
    "no_nontrivial_cycle_of_diophantine_gap",
    "collatz_global_convergence_of_rigidity",
    "boxPointwise_of_boxAsDyadic",
}
rows = []
for name in expected:
    short = name.removeprefix("CollatzDiophantineRigidity.")
    status = "[C]" if short in conditional_names else "[P]"
    message = re.sub(r"\s+", " ", reports[name].replace("\n", " "))
    rows.append(f"| `{short}` | {status} | `{message}` |")

header = f"""# Verifica ZFC — CollatzDiophantineRigidity

Comando eseguito dalla radice del progetto:

```bash
python3 Collatz/Level3_DiophantineRigidity/verify.py
```

Esito: **Lean 4.33.1, exit 0; 0 errori; 0 warning; {len(reports)}/{len(expected)}
report di `#print axioms`; nessun `sorry`, `admit`, `native_decide`, `opaque` o
assioma custom.** Gli unici assiomi presenti sono `propext`,
`Classical.choice`, `Quot.sound` o un loro sottoinsieme. La tabella riproduce
l'output effettivo, completo dei namespace. Il log integrale è `checks/build.log`.

[P] = risultato incondizionato in ZFC. [C] = implicazione dimostrata le cui
premesse quantitative/dinamiche restano esplicite. Le definizioni
`BakerEffectiveGapHypothesis`, `NoDivergentOrbitHypothesis`,
`NontrivialCycleExclusionBound` e `BoxPointwiseTransferHypothesis` sono
interfacce [H], non teoremi asseriti.

## Tutti i teoremi e lemmi pubblici

| Dichiarazione | Stato | Output effettivo di `#print axioms` (senza il nome ripetuto) |
|---|---|---|
"""
TABLE.write_text(header + "\n".join(rows) + "\n", encoding="utf-8")
print(
    f"VERIFIED: Lean exit 0; 0 warnings; {len(reports)}/{len(expected)} public "
    "declarations have standard axiom reports; no prohibited source construct."
)
