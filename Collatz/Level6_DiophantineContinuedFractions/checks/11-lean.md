# Controllo Lean — Livello 6

## Toolchain e sorgente

Lean `4.33.1`, Mathlib precompilato del progetto. Modulo:
`Collatz/Level6_DiophantineContinuedFractions/CollatzContinuedFractions.lean`.
SHA-256 al momento del controllo:

```text
bf9fe86f73522130ed30b76be9b146dd7e534bd7b05609310018e48c0ab8ed1b
```

Il controllo `work/audit_source.py`, dopo aver eliminato i commenti annidati, conferma: solo `import Mathlib`,
`warningAsError` attivo, zero `sorry`, `admit`, `native_decide`, `opaque` e dichiarazioni `axiom`.

## Build effettive

| Comando | Exit status | Misura | Log |
|---|---:|---:|---|
| `lake env lean Collatz/Level6_DiophantineContinuedFractions/CollatzContinuedFractions.lean` | 0 | nessun diagnostico | `checks/module-direct.log` |
| `lake build Collatz` | 0 | 8.712 job | `checks/lake-collatz.log` |
| `lake build` | 0 | 8.724 job | `checks/lake-all.log` |

Nei log non compaiono `warning:` o `error:`. Il modulo integra tutte le quattro sezioni di `IndependentAudit.lean`;
l'assembler non si ferma più alla prima chiusura del namespace ripetuto.

## Audit assiomatico effettivo

```bash
python3 Collatz/Level6_DiophantineContinuedFractions/work/generate_axioms.py
lake env lean Collatz/Level6_DiophantineContinuedFractions/checks/Axioms.lean
python3 Collatz/Level6_DiophantineContinuedFractions/work/check_axioms.py
```

Exit status `0` per tutti i comandi. Output:

```text
PASS: 334/334 named public declaration reports
PASS: only standard axioms: Classical.choice, Quot.sound, propext
PASS: 1 private declarations also checked by the module build
```

Le 334 voci comprendono 261 `theorem`, 56 `def`, 11 `abbrev`, 4 `structure`, 1 `inductive` e 1 `instance`. Il manifest è
`checks/declarations.json`; l'output reale è `checks/axioms.log`; la tabella completa è inclusa in `VERIFICATION.md`.
Non compare `sorryAx` né alcun assioma custom.

## Corrispondenza degli enunciati

La copia pulita `checks/11-proof.md` è stata confrontata con i tipi Lean delle dichiarazioni principali. In particolare:

- `Real.exists_convs_eq_rat` è applicato al denominatore ridotto e `q.den≤k` è dimostrato;
- il teorema power-only conserva `C : ℤ`, `hpos`, `herror`, `hcycle`, `hpower` e non introduce coprimalità;
- il piccolo-periodo riguarda l'orbita effettiva, non solo l'equazione affine, e si ferma a `k≤12`;
- il bilancio contiene `oddNonoverflows` e la premessa `0<n`;
- `Level8_CompleteCollatzConjecture` appare soltanto come conclusione di un teorema con `h6` e `h7`;
- nessun campo aperto del Livello 6/7 riceve un abitante.

**PASS: elaborazione, build complete, corrispondenza dei tipi e audit assiomatico.**
