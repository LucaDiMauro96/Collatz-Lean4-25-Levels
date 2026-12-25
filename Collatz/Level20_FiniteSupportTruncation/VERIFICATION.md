# Verification — Level 20 Finite Support Truncation

## Esito: `PROVED #10`

Il modulo compila senza errori o warning e usa soltanto gli assiomi standard ammessi. Supporto e anelli, cattura quasi-ribelle, tutte le 78 intersezioni richieste e la decomposizione, oltre al controesempio minimale condizionato, sono dimostrati in ZFC senza ipotesi nascoste.

## Identità del sorgente

- File: `Collatz/Level20_FiniteSupportTruncation/CollatzFiniteSupportTruncation.lean`.
- Lunghezza: 1485 linee; 67341 byte.
- SHA-256: `59deda1383fddccaec850203da67d2149d1f7c4f0ce95e8b60fd4c99938bb7a0`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 1000000` e `maxHeartbeats 0` regolano elaborazione e riduzione ordinaria; non saltano controlli del kernel.
- Audit lessicale sul codice, esclusi commenti e stringhe: zero occorrenze di `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `axiom`.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:02.26 | 6.912.401.408 |
| Build diretta installata | PASS, zero errori/warning | 0:23.77 | 8.641.265.664 |
| Sorgente esatto + 286 `#print axioms` | PASS, zero errori/warning | 0:22.27 | 8.545.509.376 |
| `lake build Collatz` | PASS, 8727 job, zero errori/warning | 0:27.41 | 8.608.419.840 |
| 25 `#check` sul modulo importato | PASS | 0:02.41 | 6.922.842.112 |

- Baseline: 6.912.401.408 byte.
- Massimo picco osservato: 8.641.265.664 byte, sotto 12 GB decimali.
- Massimo scarto rispetto alla baseline: 1.728.864.256 byte.
- Tutte le build finali sono state eseguite in serie e misurate con `/usr/bin/time -v`.

Comandi principali:

```bash
lean Collatz/Level20_FiniteSupportTruncation/CollatzFiniteSupportTruncation.lean
lake build Collatz
lake env lean Collatz/Level20_FiniteSupportTruncation/checks/KeyStatements.lean
python3 Collatz/Level20_FiniteSupportTruncation/checks/verify_release.py
```

## Copertura matematica

### Supporto e anelli [P]

Per `L≤k`, `card_finiteSupportSet` dà `2^L`. Per `1≤L≤k`, `card_finiteSupportShell` dà `2^(L-1)`. Sono incluse caratterizzazioni dei bit, bounds di `Nat.size`, proiezione canonica, unicità e disgiunzione degli anelli. A `L=0` il guscio è vuoto, non di cardinalità 1. La decomposizione zero+anelli partiziona i residui.

### Cattura quasi-ribelle [P]

L'identità affine e il cap `C≤(3^S-2^S)2^(k-S)` danno

$$2^k2^{L-1}\le3^S2^{L-1}+(3^S-2^S)2^{k-S}$$

per `Nat.size n=L≥2` e `n≤T^k(n)`, con entrambi i casi di segno. `QuasiRebelSet` usa esattamente questa disuguaglianza. Non implica `RebelSet`, come certifica `quasiRebel_not_rebel_example`; non fornisce decadimento o esclusione di cicli.

### Intersezioni [P]

`List.range'` e `List.countP` calcolano i valori naturali degli anelli. `shellRebel_inter_card_eq_natCount` dimostra l'equivalenza generale con `FiniteSupportShell ∩ RebelSet` tramite `List.Nodup.card_eq_countP` e `Finset.card_bij`. Tutte le 78 intersezioni e i 30 zeri sono poi certificati da `decide` ordinario e trasferiti alle finset.

La valutazione diretta di `Fin 4096` aveva superato la soglia di sicurezza durante lo sviluppo e non è stata usata. Il picco della versione finale resta sotto 8,65 GB.

### Decomposizione e minimale [P]

Zero è ribelle esattamente per `2^k≤1`. Gli anelli sono disgiunti e coprono i residui non nulli, quindi

$$R_k=(\text{if }2^k\le1\text{ then }1\text{ else }0)+
\sum_{L\in[1,k]}\#(\mathrm{Shell}_{L,k}\cap\mathrm{RebelSet}_k).$$

A `k=0` il risultato è 1. `Nat.find` sul predicato `NonreachingFromThree` produce il controesempio minimale: endpoint ≥3 violerebbe la minimalità, endpoint 1/2 implicherebbe raggiungimento di 1. Il minimo non scende mai e appartiene a shell/quasi-ribelle, oppure shell/ribelle quando `3^S≥2^k`. L'esistenza resta condizionata a `NeverReachesOne`.

## Tabella dei valori certificati

Ogni riga raccoglie, per L=1,...,k, la cardinalità di `FiniteSupportShell L k ∩ RebelSet k`. Il totale esterno segue dalla decomposizione.

| k | Intersezioni per L=1,...,k | RebelCount |
|---:|---|---:|
| 0 | — | 1 |
| 1 | 1 | 1 |
| 2 | 0, 1 | 1 |
| 3 | 1, 1, 2 | 4 |
| 4 | 0, 0, 1, 4 | 5 |
| 5 | 0, 0, 1, 2, 3 | 6 |
| 6 | 0, 0, 1, 3, 5, 13 | 22 |
| 7 | 0, 0, 0, 1, 2, 7, 19 | 29 |
| 8 | 0, 0, 0, 0, 2, 6, 9, 20 | 37 |
| 9 | 0, 0, 0, 0, 2, 6, 19, 34, 69 | 130 |
| 10 | 0, 0, 0, 0, 2, 6, 15, 22, 45, 86 | 176 |
| 11 | 0, 0, 0, 0, 2, 7, 20, 46, 71, 139, 277 | 562 |
| 12 | 0, 0, 0, 0, 2, 6, 19, 32, 51, 98, 199, 387 | 794 |

Le coppie vuote sono 30: `(1,2)`; `(1,4),(2,4)`; `(1,5),(2,5)`; `(1,6),(2,6)`; `(1,7),(2,7),(3,7)`; e `(1,k),(2,k),(3,k),(4,k)` per `8≤k≤12`.

## Audit esterni e limiti

- `dp-python-audit.log`: inverse-prefix, 78 coppie, 30 zeri e 8191 residui verificati due volte.
- `direct-count-audit.log`: audit indipendente scritto dal coordinatore con soltanto `acceleratedStep`.
- `independent-E-python-audit.log`: supporto, intersezioni, decomposizione, quasi e proiezioni.
- `support-python-audit.log`: cardinalità e partizione degli anelli.
- `quasi-python-audit.log`: 53.248 identità, 53.248 cap e 17.861 catture.
- `orbit-semantics-python-audit.log`: iterate, positività, code e valori 1/2.
- `minimal-python-audit.log`: semantica minimale e controesempi.
- `count-assembly-python-audit.log`: zero, copertura e decomposizione.
- `static-audit.json`: PASS su sorgente, assiomi, build, 25 controlli, 78 intersezioni, 30 zeri e risorse.
- `checks/SHA256SUMS`: manifest deterministico generato due volte e confrontato byte per byte.

I controlli Python non sostituiscono il kernel. I totali per k=0..12 sono `1,1,1,4,5,6,22,29,37,130,176,562,794`; non vengono estrapolati oltre k=12 e non vengono aggiunti wrapper numerici opzionali che aumenterebbero il picco.

## Tabella completa degli assiomi

Le 286 righe seguono l'ordine dei `#print axioms` in `checks/axioms-build.log`. Tutte le dipendenze sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`; nessuna dichiarazione è priva di assiomi.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzFiniteSupportTruncation.acceleratedStep` | def | 11 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzFiniteSupportTruncation.acceleratedOrbit` | def | 15 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzFiniteSupportTruncation.acceleratedOrbit_zero` | theorem | 18 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzFiniteSupportTruncation.acceleratedOrbit_succ` | theorem | 20 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzFiniteSupportTruncation.cycleOdds` | def | 25 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzFiniteSupportTruncation.cycleCorrection` | def | 30 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzFiniteSupportTruncation.cycleOdds_zero` | theorem | 36 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzFiniteSupportTruncation.cycleCorrection_zero` | theorem | 38 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzFiniteSupportTruncation.cycleOdds_le` | theorem | 40 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzFiniteSupportTruncation.two_mul_acceleratedStep` | theorem | 48 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzFiniteSupportTruncation.affine_identity` | theorem | 60 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzFiniteSupportTruncation.correctionCap_odd` | theorem | 96 | propext, Quot.sound |
| 13 | `CollatzFiniteSupportTruncation.cycleCorrection_le` | theorem | 108 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzFiniteSupportTruncation.affine_shell_inequality` | theorem | 124 | propext |
| 15 | `CollatzFiniteSupportTruncation.quasiRebel_inequality_of_size` | theorem | 138 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzFiniteSupportTruncation.residue` | def | 155 | propext |
| 17 | `CollatzFiniteSupportTruncation.residue_val_of_lt` | theorem | 158 | propext |
| 18 | `CollatzFiniteSupportTruncation.FiniteSupportShell` | def | 163 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzFiniteSupportTruncation.mem_FiniteSupportShell` | theorem | 166 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzFiniteSupportTruncation.FiniteSupportShell_zero` | theorem | 170 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzFiniteSupportTruncation.QuasiRebelSet` | def | 177 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzFiniteSupportTruncation.mem_QuasiRebelSet` | theorem | 183 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzFiniteSupportTruncation.RebelSet` | def | 192 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzFiniteSupportTruncation.mem_RebelSet` | theorem | 195 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzFiniteSupportTruncation.size_bounds` | theorem | 199 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzFiniteSupportTruncation.size_lt_two_pow` | theorem | 205 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzFiniteSupportTruncation.residue_mem_FiniteSupportShell` | theorem | 210 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzFiniteSupportTruncation.residue_mem_shell_inter_QuasiRebelSet` | theorem | 218 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzFiniteSupportTruncation.residue_mem_shell_inter_RebelSet` | theorem | 228 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzFiniteSupportTruncation.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 238 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzFiniteSupportTruncation.cycleCorrection_bound` | theorem | 243 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzFiniteSupportTruncation.quasiRebel_not_rebel_example` | theorem | 249 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzFiniteSupportTruncation.acceleratedOrbit_succ_apply` | theorem | 255 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzFiniteSupportTruncation.acceleratedOrbit_one` | theorem | 259 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzFiniteSupportTruncation.acceleratedOrbit_add` | theorem | 263 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzFiniteSupportTruncation.acceleratedStep_of_even` | theorem | 268 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzFiniteSupportTruncation.acceleratedStep_of_odd` | theorem | 272 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzFiniteSupportTruncation.acceleratedStep_pos` | theorem | 277 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzFiniteSupportTruncation.acceleratedOrbit_pos` | theorem | 287 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzFiniteSupportTruncation.acceleratedStep_zero` | theorem | 295 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzFiniteSupportTruncation.acceleratedStep_one` | theorem | 298 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzFiniteSupportTruncation.acceleratedStep_two` | theorem | 301 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzFiniteSupportTruncation.acceleratedOrbit_zero_start` | theorem | 304 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzFiniteSupportTruncation.acceleratedOrbit_two_one` | theorem | 310 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzFiniteSupportTruncation.ReachesOne` | def | 315 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzFiniteSupportTruncation.NeverReachesOne` | def | 318 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzFiniteSupportTruncation.reachesOne_iff_exists` | theorem | 320 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzFiniteSupportTruncation.neverReachesOne_iff_forall_orbit_ne_one` | theorem | 323 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzFiniteSupportTruncation.neverReachesOne_zero` | theorem | 332 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzFiniteSupportTruncation.reachesOne_of_orbit_eq_one` | theorem | 338 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzFiniteSupportTruncation.reachesOne_of_tail` | theorem | 342 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzFiniteSupportTruncation.neverReachesOne_tail` | theorem | 348 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzFiniteSupportTruncation.neverReachesOne_of_orbit_eq` | theorem | 353 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzFiniteSupportTruncation.reachesOne_one` | theorem | 359 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzFiniteSupportTruncation.reachesOne_two` | theorem | 361 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzFiniteSupportTruncation.reachesOne_step` | theorem | 365 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzFiniteSupportTruncation.reachesOne_orbit` | theorem | 379 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzFiniteSupportTruncation.reachesOne_tail_iff` | theorem | 388 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzFiniteSupportTruncation.neverReachesOne_tail_iff` | theorem | 396 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzFiniteSupportTruncation.reachesOne_of_orbit_eq_two` | theorem | 401 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzFiniteSupportTruncation.reachesOne_of_orbit_eq_one_or_two` | theorem | 406 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzFiniteSupportTruncation.reachesOne_of_orbit_lt_three` | theorem | 413 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzFiniteSupportTruncation.exists_pos_orbit_lt_of_reachesOne` | theorem | 421 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzFiniteSupportTruncation.neverReachesOne_of_forall_le_orbit` | theorem | 435 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzFiniteSupportTruncation.NonreachingFromThree` | def | 448 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzFiniteSupportTruncation.minimalNonreaching_spec` | theorem | 455 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzFiniteSupportTruncation.minimalNonreaching_three_le` | theorem | 460 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzFiniteSupportTruncation.minimalNonreaching_neverReachesOne` | theorem | 464 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzFiniteSupportTruncation.not_nonreachingFromThree_of_lt_minimal` | theorem | 468 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzFiniteSupportTruncation.minimalNonreaching_le_of_nonreaching` | theorem | 473 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzFiniteSupportTruncation.minimalNonreaching_le_orbit` | theorem | 479 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzFiniteSupportTruncation.reachesOne_of_lt_minimalNonreaching` | theorem | 494 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzFiniteSupportTruncation.IsMinimalCounterexample` | def | 502 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzFiniteSupportTruncation.minimalNonreaching_isMinimalCounterexample` | theorem | 507 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzFiniteSupportTruncation.exists_minimalCounterexample_of_nonreaching` | theorem | 518 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzFiniteSupportTruncation.two_le_size_of_three_le` | theorem | 525 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzFiniteSupportTruncation.two_le_size_minimalNonreaching` | theorem | 530 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzFiniteSupportTruncation.minimalNonreaching_mem_shell_inter_QuasiRebelSet` | theorem | 539 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzFiniteSupportTruncation.minimalNonreaching_mem_shell_inter_RebelSet` | theorem | 550 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzFiniteSupportTruncation.FiniteSupportSet` | def | 566 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzFiniteSupportTruncation.canonicalProjection` | def | 570 | propext |
| 82 | `CollatzFiniteSupportTruncation.mem_finiteSupportSet` | theorem | 573 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzFiniteSupportTruncation.mem_finiteSupportShell` | theorem | 577 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzFiniteSupportTruncation.canonicalProjection_val` | theorem | 581 | propext |
| 85 | `CollatzFiniteSupportTruncation.finiteSupportSet_mono` | theorem | 585 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzFiniteSupportTruncation.card_finiteSupportSet` | theorem | 593 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzFiniteSupportTruncation.mem_finiteSupportSet_iff_testBit` | theorem | 600 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzFiniteSupportTruncation.mem_finiteSupportSet_iff_testBit_lt` | theorem | 611 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzFiniteSupportTruncation.finiteSupportShell_eq_sdiff` | theorem | 628 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzFiniteSupportTruncation.finiteSupportShell_subset_support` | theorem | 634 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzFiniteSupportTruncation.card_finiteSupportShell` | theorem | 641 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzFiniteSupportTruncation.finiteSupportShell_zero` | theorem | 659 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzFiniteSupportTruncation.card_finiteSupportShell_zero` | theorem | 666 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzFiniteSupportTruncation.mem_finiteSupportShell_iff_testBit` | theorem | 672 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzFiniteSupportTruncation.size_eq_lower_bound` | theorem | 688 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzFiniteSupportTruncation.size_eq_upper_bound` | theorem | 693 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzFiniteSupportTruncation.size_eq_bounds` | theorem | 699 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzFiniteSupportTruncation.canonicalProjection_val_of_size_eq` | theorem | 703 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzFiniteSupportTruncation.canonicalProjection_mem_finiteSupportSet` | theorem | 712 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzFiniteSupportTruncation.canonicalProjection_mem_finiteSupportShell` | theorem | 719 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzFiniteSupportTruncation.mem_finiteSupportShell_iff_size_eq` | theorem | 726 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzFiniteSupportTruncation.mem_finiteSupportShell_size` | theorem | 738 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzFiniteSupportTruncation.notMem_finiteSupportShell_of_val_eq_zero` | theorem | 743 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzFiniteSupportTruncation.exists_unique_finiteSupportShell` | theorem | 752 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzFiniteSupportTruncation.finiteSupportShell_disjoint` | theorem | 761 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzFiniteSupportTruncation.finiteSupportShells_pairwiseDisjoint` | theorem | 771 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzFiniteSupportTruncation.biUnion_finiteSupportShell_eq_erase_of_val_eq_zero` | theorem | 782 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzFiniteSupportTruncation.finiteSupportSet_self` | theorem | 815 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzFiniteSupportTruncation.card_finiteSupportSet_eq_one_add_sum_shell` | theorem | 823 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzFiniteSupportTruncation.two_pow_eq_one_add_sum_shell_card` | theorem | 842 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzFiniteSupportTruncation.card_filter_biUnion` | theorem | 849 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzFiniteSupportTruncation.card_filter_univ_eq_ite_add_card_filter_erase` | theorem | 858 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzFiniteSupportTruncation.card_filter_univ_eq_ite_add_sum_card_filter` | theorem | 878 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzFiniteSupportTruncation.acceleratedOrbit_zero_input_count` | theorem | 894 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzFiniteSupportTruncation.cycleOdds_zero_input_count` | theorem | 902 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzFiniteSupportTruncation.zero_residue_mem_RebelSet_iff` | theorem | 909 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzFiniteSupportTruncation.zero_residue_not_mem_RebelSet` | theorem | 917 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzFiniteSupportTruncation.zero_rebel_ite` | theorem | 924 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzFiniteSupportTruncation.RebelCount` | def | 932 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzFiniteSupportTruncation.RebelCount_zero` | theorem | 935 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzFiniteSupportTruncation.finiteSupportShell_inter_RebelSet_eq_filter` | theorem | 946 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzFiniteSupportTruncation.rebelCount_decomposition_of_shell_partition` | theorem | 955 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzFiniteSupportTruncation.rebelCount_decomposition_of_shell_partition_of_pos` | theorem | 977 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzFiniteSupportTruncation.rebelCount_decomposition_zero` | theorem | 989 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzFiniteSupportTruncation.finiteSupportShell_pairwiseDisjoint_Icc` | theorem | 995 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzFiniteSupportTruncation.finiteSupportShell_biUnion_Icc` | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzFiniteSupportTruncation.rebelCount_decomposition` | theorem | 1026 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzFiniteSupportTruncation.rebelCount_decomposition_of_pos` | theorem | 1034 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzFiniteSupportTruncation.shellRebelNatCount` | def | 1047 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_eq_natCount` | theorem | 1052 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_1` | theorem | 1092 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_2` | theorem | 1093 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_2` | theorem | 1094 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_3` | theorem | 1095 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_3` | theorem | 1096 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_3` | theorem | 1097 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_4` | theorem | 1098 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_4` | theorem | 1099 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_4` | theorem | 1100 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_4` | theorem | 1101 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_5` | theorem | 1102 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_5` | theorem | 1103 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_5` | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_5` | theorem | 1105 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_5` | theorem | 1106 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_6` | theorem | 1107 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_6` | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_6` | theorem | 1109 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_6` | theorem | 1110 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_6` | theorem | 1111 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzFiniteSupportTruncation.shellRebelNatCount_6_6` | theorem | 1112 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_7` | theorem | 1113 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_7` | theorem | 1114 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_7` | theorem | 1115 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_7` | theorem | 1116 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_7` | theorem | 1117 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzFiniteSupportTruncation.shellRebelNatCount_6_7` | theorem | 1118 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzFiniteSupportTruncation.shellRebelNatCount_7_7` | theorem | 1119 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_8` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_8` | theorem | 1121 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_8` | theorem | 1122 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_8` | theorem | 1123 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_8` | theorem | 1124 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzFiniteSupportTruncation.shellRebelNatCount_6_8` | theorem | 1125 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzFiniteSupportTruncation.shellRebelNatCount_7_8` | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzFiniteSupportTruncation.shellRebelNatCount_8_8` | theorem | 1127 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_9` | theorem | 1128 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_9` | theorem | 1129 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_9` | theorem | 1130 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_9` | theorem | 1131 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_9` | theorem | 1132 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzFiniteSupportTruncation.shellRebelNatCount_6_9` | theorem | 1133 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzFiniteSupportTruncation.shellRebelNatCount_7_9` | theorem | 1134 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzFiniteSupportTruncation.shellRebelNatCount_8_9` | theorem | 1135 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzFiniteSupportTruncation.shellRebelNatCount_9_9` | theorem | 1136 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_10` | theorem | 1137 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_10` | theorem | 1138 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_10` | theorem | 1139 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_10` | theorem | 1140 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_10` | theorem | 1141 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzFiniteSupportTruncation.shellRebelNatCount_6_10` | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzFiniteSupportTruncation.shellRebelNatCount_7_10` | theorem | 1143 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzFiniteSupportTruncation.shellRebelNatCount_8_10` | theorem | 1144 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzFiniteSupportTruncation.shellRebelNatCount_9_10` | theorem | 1145 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzFiniteSupportTruncation.shellRebelNatCount_10_10` | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_11` | theorem | 1147 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_11` | theorem | 1148 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_11` | theorem | 1149 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_11` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_11` | theorem | 1151 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzFiniteSupportTruncation.shellRebelNatCount_6_11` | theorem | 1152 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzFiniteSupportTruncation.shellRebelNatCount_7_11` | theorem | 1153 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzFiniteSupportTruncation.shellRebelNatCount_8_11` | theorem | 1154 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzFiniteSupportTruncation.shellRebelNatCount_9_11` | theorem | 1155 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzFiniteSupportTruncation.shellRebelNatCount_10_11` | theorem | 1156 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzFiniteSupportTruncation.shellRebelNatCount_11_11` | theorem | 1157 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzFiniteSupportTruncation.shellRebelNatCount_1_12` | theorem | 1158 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzFiniteSupportTruncation.shellRebelNatCount_2_12` | theorem | 1159 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzFiniteSupportTruncation.shellRebelNatCount_3_12` | theorem | 1160 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzFiniteSupportTruncation.shellRebelNatCount_4_12` | theorem | 1161 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzFiniteSupportTruncation.shellRebelNatCount_5_12` | theorem | 1162 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzFiniteSupportTruncation.shellRebelNatCount_6_12` | theorem | 1163 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzFiniteSupportTruncation.shellRebelNatCount_7_12` | theorem | 1164 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzFiniteSupportTruncation.shellRebelNatCount_8_12` | theorem | 1165 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzFiniteSupportTruncation.shellRebelNatCount_9_12` | theorem | 1166 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzFiniteSupportTruncation.shellRebelNatCount_10_12` | theorem | 1167 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzFiniteSupportTruncation.shellRebelNatCount_11_12` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzFiniteSupportTruncation.shellRebelNatCount_12_12` | theorem | 1169 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_1` | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_2` | theorem | 1176 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_2` | theorem | 1180 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_3` | theorem | 1184 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_3` | theorem | 1188 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_3` | theorem | 1192 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_4` | theorem | 1196 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_4` | theorem | 1200 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_4` | theorem | 1204 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_4` | theorem | 1208 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_5` | theorem | 1212 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_5` | theorem | 1216 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_5` | theorem | 1220 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_5` | theorem | 1224 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_5` | theorem | 1228 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_6` | theorem | 1232 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_6` | theorem | 1236 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_6` | theorem | 1240 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_6` | theorem | 1244 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_6` | theorem | 1248 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_6_6` | theorem | 1252 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_7` | theorem | 1256 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_7` | theorem | 1260 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_7` | theorem | 1264 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_7` | theorem | 1268 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_7` | theorem | 1272 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_6_7` | theorem | 1276 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_7_7` | theorem | 1280 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_8` | theorem | 1284 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_8` | theorem | 1288 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_8` | theorem | 1292 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_8` | theorem | 1296 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_8` | theorem | 1300 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_6_8` | theorem | 1304 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_7_8` | theorem | 1308 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_8_8` | theorem | 1312 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_9` | theorem | 1316 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_9` | theorem | 1320 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_9` | theorem | 1324 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_9` | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_9` | theorem | 1332 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_6_9` | theorem | 1336 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_7_9` | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_8_9` | theorem | 1344 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_9_9` | theorem | 1348 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_10` | theorem | 1352 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_10` | theorem | 1356 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_10` | theorem | 1360 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_10` | theorem | 1364 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_10` | theorem | 1368 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_6_10` | theorem | 1372 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_7_10` | theorem | 1376 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_8_10` | theorem | 1380 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_9_10` | theorem | 1384 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_10_10` | theorem | 1388 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_11` | theorem | 1392 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_11` | theorem | 1396 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_11` | theorem | 1400 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_11` | theorem | 1404 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_11` | theorem | 1408 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_6_11` | theorem | 1412 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_7_11` | theorem | 1416 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_8_11` | theorem | 1420 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_9_11` | theorem | 1424 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_10_11` | theorem | 1428 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_11_11` | theorem | 1432 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_1_12` | theorem | 1436 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_2_12` | theorem | 1440 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_3_12` | theorem | 1444 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_4_12` | theorem | 1448 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_5_12` | theorem | 1452 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_6_12` | theorem | 1456 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_7_12` | theorem | 1460 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_8_12` | theorem | 1464 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_9_12` | theorem | 1468 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_10_12` | theorem | 1472 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_11_12` | theorem | 1476 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzFiniteSupportTruncation.shellRebel_inter_card_cert_12_12` | theorem | 1480 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
