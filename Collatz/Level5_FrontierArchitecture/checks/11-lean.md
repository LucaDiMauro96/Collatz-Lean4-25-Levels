# Controllo Lean del claim #11

Tipo: `lean`, Lean `4.33.1` e Mathlib del progetto.

## Build

| Comando | Esito | Log |
|---|---|---|
| `lake env lean Collatz/Level5_FrontierArchitecture/CollatzFrontierReduction.lean` | `0`, log vuoto | `checks/build-final.log` |
| `lake build Collatz` | `0`, **8711 job** | `checks/lake-collatz-final.log` |
| `lake build` | `0`, **8723 job** | `checks/lake-full-final.log` |

Il modulo ha il solo `import Mathlib`. La scansione non trova `sorry`, `admit`, `native_decide`, `opaque` o
 dichiarazioni `axiom`; la build completa non presenta `warning:` o `error:`.

## Assiomi

```bash
python3 Collatz/Level5_FrontierArchitecture/work/generate_axioms.py
lake env lean Collatz/Level5_FrontierArchitecture/checks/Axioms.lean
python3 Collatz/Level5_FrontierArchitecture/work/check_axioms.py
```

Risultato: **345/345** report pubblici con soltanto `propext`, `Classical.choice`, `Quot.sound`; tre lemmi private
sono coperti dal build e dalle dipendenze pubbliche. Il parser elimina i commenti Lean annidati prima di cercare
le dichiarazioni e include quelle con attributi `@[simp]`/`@[ext]`.

Output reale: `checks/axioms.log`; copertura: `checks/declarations.json`, `checks/axioms-summary.json`.

La fedeltà degli enunciati è verificata separatamente da `checks/11-read.md` e `checks/11-model.md`; un log pulito
non viene scambiato per una corrispondenza automatica alla letteratura.
