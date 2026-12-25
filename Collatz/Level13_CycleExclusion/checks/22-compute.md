# Ricalcolo indipendente del modulo limitato #22

Esito: **PASS**. Non copre l'esclusione a 1 picco per `r > 64`.

- Unica soluzione `r=e=m=1`; nessun candidato archimedeo per `2 ≤ r ≤ 64`; 63 certificati gap/non-divisibilità.
- Massimo bound `132105309184/5077565 = 26017.453...` a `(K,S)=(27,17)`, quindi `n ≤ 26017`.
- 832.480 valutazioni per `3 ≤ n ≤ 26017`, `1 ≤ K ≤ 32`, senza ritorni non banali.
- Altri 1.048.480 passi per `[3,32768)`, sempre senza ritorni; due algoritmi indipendenti MITM e replay reale.
- Tutti i 65.533 profili di discesa con `k ≤ 15 * Nat.size n`: massimo rapporto `59/5` a 27, massimo tempo 135 a 35655.
- 63 righe a 1 picco, massimo `e = 38`, minimo gap 2, minimo rapporto `5/3`.
- 102.400 prefissi e 386.480 equazioni di blocco, con la famiglia astratta illimitata e il fallimento della condizione Legendre effettiva.

Record: `independent-checks.log`, `work/audit_summary.json`, `work/cycle_bounds.json`, `short-cycles-independent-replay.log`, `one-peak-independent.log`, `adversarial-cycles-independent.log`, `affine-blocks-independent.log` e `adversarial-descent-independent.log`.

Il ricalcolo non viene usato per affermare il caso a 1 picco per ogni `r`; resta un audit dei casi limitati e dei controesempi.
