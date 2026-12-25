# CHECK #31 — build e assiomi del modulo installato

PASS sul sorgente `Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean`, SHA-256 `d32a97074f569f72b6ae5d77bac0e1b5066782c0fb04fb0d73d75988b04f3556`.

1. `lake env lean Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean`
   - exit 0; 175.28 secondi; max RSS 7.804.836 KB;
   - zero errori/warning; otto report principali con soli assiomi standard;
   - log `checks/module-direct.log`.
2. `lake build Collatz`
   - exit 0; 8721 job; 180.91 secondi;
   - modulo Level14 compilato; log `checks/lake-collatz.log`.
3. `lake build`
   - exit 0; 8733 job; 2.40 secondi;
   - log `checks/lake-all.log`.
4. `lake env lean checks/release/Axioms.lean`
   - import effettivo `Collatz.Level14_CarryBarrierIsolation.CollatzCarryBarrier`;
   - exit 0 in 2.69 secondi; **352/352** rapporti pubblici;
   - soltanto `propext`, `Classical.choice`, `Quot.sound`; nessun `sorryAx`;
   - log `checks/release/axioms.log`, riepilogo `checks/release/axioms-summary.json`.
5. Audit statico:
   - 352 public, zero private, zero apostrofi, cinque `simp`;
   - 127 chunk ordinari e nessun `decide` globale nel teorema finale;
   - nessun costrutto vietato o kernel-skip;
   - tabella reale inserita in `VERIFICATION.md`.
6. `checks/previous-levels.log`: tutti i manifest precedenti e gli hash sigillati restano validi anche dopo le build Lake.

Gli enunciati sono quelli letti nella clean copy: la contrazione è finita e la chiusura ha ancora `UniformNegativeDrift barrierPotential` come premessa. La build non viene usata per affermare fedeltà oltre tali enunciati.
