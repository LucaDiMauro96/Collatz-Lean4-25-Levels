# Verifica Lean del modulo limitato #22

Esito: **PASS**. Non copre l'esclusione a 1 picco per `r > 64`.

- Sorgente `Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean`, 3671 linee, SHA-256 `30255c768b92b638423369dcd6ab1ed24c1460a796b3560474824452b8058598`.
- Solo `import Mathlib`; `warningAsError` attivo; zero import dai Livelli 1–12.
- `lake env lean -o ... CollatzCycleExclusion.lean`: exit 0, zero errori/warning; 3:46.56, RSS 7.522.652 KB.
- `lake build Collatz`: exit 0, 8720 job.
- `lake build`: exit 0, 8732 job.
- **571/571** rapporti pubblici distinti: solo `propext`, `Classical.choice`, `Quot.sound`.
- 17 attributi `simp`, zero apostrofi, zero private, zero assiomi custom o costrutti vietati.
- Quattro test fail-closed PASS.

`KeyStatements.lean` elabora contro il `.olean`: formula unimodale, `one_peak_cycle_diophantine`, esclusione solo `r ≤ 64`, identità affine e correzione positiva, `n = C/gap`, esclusione `K ≤ 32` e discesa `k ≤ 15 * Nat.size n`.

Evidenza: `module-direct.*`, `lake-collatz.*`, `lake-all.*`, `source-audit.log`, `release/axioms.log`, `release/axioms-summary.json`, `release/source-summary.json`, `audit-unit-tests.log`, `key-statements.log`.
