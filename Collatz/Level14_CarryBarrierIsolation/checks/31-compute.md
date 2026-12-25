# CHECK #31 — ricalcolo indipendente

PASS per tutti i dati finiti usati dal claim; questi controlli non sostituiscono il kernel Lean.

1. `python3 work/independent_checks.py` (log `checks/independent-checks.log`):
   - 16.381 input `3≤n<16384`, tutti con calo di `size+popCount+bitIslands` entro `15*size`;
   - massimo primo tempo 105 a 13449; massimo rapporto `62/5` a 31;
   - 303 righe complete per 19, 27 e 850, inclusi tutti i tempi candidati;
   - 262.144 equivalenze XOR-zero, 262.143 identità XOR/run;
   - 114.688 tagli dispari, 36.864 quozienti doppio zero e 220.281 bit alti.
2. `results/independent_audit.py` del componente D, `verify_d.py` di F e i due algoritmi di G:
   - 3.194.850 tempi candidati concordanti;
   - 127 chunk effettivi, 125×129+2×128, copertura esatta e testimoni coincidenti;
   - 64 digest di chunk concordanti; massimo valore 13.557.212 a `(9663,26)`;
   - nessun mismatch sulle righe obbligatorie.
3. `python3 work/check_integration.py` (log `checks/integration-assembly.log`):
   - assembler hash-pin rieseguito; sorgente installato byte-identico;
   - SHA-256 `d32a97074f569f72b6ae5d77bac0e1b5066782c0fb04fb0d73d75988b04f3556`;
   - tutti gli hash dei dati congelati validi.
4. `checks/previous-levels.log`: manifest dei Livelli 4–13 e 14 hash dei sorgenti sigillati dei Livelli 1–13 tutti validi.

Gli audit confermano anche i controesempi: `popCount` isolato fallisce sulle potenze di due, `bitIslands` isolato sui numeri di Mersenne, e il calo del potenziale non è discesa di valore. Il risultato resta distinto in ogni documento dalla prova kernel chunkata.
