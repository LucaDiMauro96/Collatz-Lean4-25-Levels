# CHECK finale — build e assiomi del modulo installato

PASS sul file `Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean`, SHA-256 `d5865436ab7d10e5a94e55dc3a2e61c9f42ed59ade117c30e86d6a923cf5aa7b`.

1. `lake env lean Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean`
   - exit 0; 1178.90 secondi; max RSS 14.612.228 KB;
   - zero errori/warning; 418 rapporti con soli assiomi standard;
   - log `checks/module-direct.log`.
2. `lake build Collatz`
   - exit 0; **8722 job**; 1260.28 secondi; max RSS 14.478.408 KB;
   - log `checks/lake-collatz.log`.
3. `lake build`
   - exit 0; **8734 job**; 5.07 secondi;
   - log `checks/lake-all.log`.
4. `lake env lean checks/release/Axioms.lean`
   - import effettivo `Collatz.Level15_MultiStepBarrierDynamics.CollatzBarrierDynamics`;
   - exit 0 in 9.01 secondi; **418/418** rapporti;
   - solo `propext`, `Classical.choice`, `Quot.sound`; nessun `sorryAx`;
   - 15 dichiarazioni con attributi, zero apostrofi, 2 private coperte dalla build;
   - log `checks/release/axioms.log`.
5. `lake env lean checks/KeyStatements.lean`
   - tipi installati verificati per leggi pari, run, blocchi, segni, barriere, `finite_c13`, `finite_c13_isLeast`, entrambe le chiusure condizionali e la refutazione letterale;
   - log `checks/key-statements.log`.
6. Source policy e integrità:
   - solo `import Mathlib`; nessun costrutto vietato o kernel-skip;
   - 256 chunk e 65.533 testimoni controllati anche da `audit_installed_finite.py`;
   - assembler byte-idempotente e 63 artefatti validi;
   - manifest precedenti e 15 hash sigillati validi anche dopo le build.

L'esito `REFUTED` riguarda soltanto l'obiettivo letterale. Le formule corrette e `finite_c13` restano risultati `[P]`; nessun drift globale o Collatz incondizionato è affermato.
