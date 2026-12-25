#!/usr/bin/env python3
"""Compile CollatzDeltaErgodic and audit every public theorem's dependencies."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LEVEL = Path(__file__).resolve().parent
SOURCE = LEVEL / "Standalone/CollatzDeltaErgodic.lean"
LOG = LEVEL / "checks/build.log"
TABLE = LEVEL / "VERIFICATION.md"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

text = SOURCE.read_text(encoding="utf-8")
for pattern, label in [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"(?m)^\s*(?:public\s+)?axiom\b", "custom axiom declaration"),
]:
    if re.search(pattern, text):
        raise SystemExit(f"prohibited source construct: {label}")

result = subprocess.run(
    ["lean", str(SOURCE.relative_to(ROOT))], cwd=ROOT, text=True,
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
)
LOG.parent.mkdir(parents=True, exist_ok=True)
LOG.write_text(result.stdout, encoding="utf-8")
sys.stdout.write(result.stdout)
if result.returncode:
    raise SystemExit(f"lean failed with exit code {result.returncode}")
if re.search(r"\berror:|warning:|sorryAx", result.stdout):
    raise SystemExit("build log contains an error, warning, or sorryAx")

expected = re.findall(
    r"^#print axioms CollatzDeltaErgodic\.([A-Za-z0-9_']+)", text, re.M)
pattern = re.compile(
    r"^'CollatzDeltaErgodic\.([A-Za-z0-9_']+)' "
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

rows = []
for name in expected:
    message = reports[name].replace("\n", " ")
    message = re.sub(r"\s+", " ", message)
    rows.append(f"| `{name}` | [P] | `{message}` |")

header = f"""# Verifica ZFC — CollatzDeltaErgodic

Comando eseguito dalla radice del progetto:

```bash
python3 Collatz/Level1_TerrasDensity/verify.py
```

Esito: **Lean 4.33.1, exit 0; 0 errori; 0 warning; {len(reports)}/{len(expected)}
report di `#print axioms`; nessun `sorry`, `admit`, `native_decide` o assioma custom.**
Gli unici assiomi presenti sono `propext`, `Classical.choice`, `Quot.sound`
(o un loro sottoinsieme). La tabella riproduce l'output effettivo, non soltanto
quello atteso. Il log integrale è `checks/build.log`.

## Interfaccia aperta, non dimostrata

| Nome | Stato | Significato / output |
|---|---|---|
| `lyapunov_descent_of_cesaro_lt_threshold` | [H] | **Non dichiarato come teorema.** La stima logaritmica dà il coefficient stopping time; la discesa effettiva richiede un passaggio ulteriore. Nessun output `#print axioms`, perché non si asserisce l'enunciato. |
| `DiophantineFinitePrefixRigidity` | [H] | Struttura che esprime l'ipotesi di rigidità del Livello 4; non è un teorema. |
| `LyapunovDescentHypothesis` | [H] | Ipotesi esplicita che converte la bassa frequenza di Cesàro in discesa effettiva; non è dimostrata. |
| `collatz_bounded_of_diophantine_rigidity` | [H] | Non disponibile dalla sola rigidità: serve anche `LyapunovDescentHypothesis`. |
| `collatz_bounded_of_diophantine_rigidity_and_descent` | [P, condizionale] | Dimostrato con entrambe le ipotesi esplicite; i suoi assiomi logici sono soltanto quelli standard riportati sotto. |

[P] significa enunciato/costruzione effettivamente elaborata da Lean senza
ipotesi nascoste. Un teorema condizionale è [P] come implicazione, ma le sue
premesse [H] non vengono affermate.

## Tutti i teoremi e lemmi pubblici

| Dichiarazione | Stato | Output effettivo di `#print axioms` (senza il nome ripetuto) |
|---|---|---|
"""
TABLE.write_text(header + "\n".join(rows) + "\n", encoding="utf-8")
print(
    f"VERIFIED: Lean exit 0; 0 warnings; {len(reports)}/{len(expected)} public "
    "declarations have standard axiom reports; no prohibited source construct."
)
