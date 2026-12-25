# Level 13 CycleExclusion — verification record

## Status

**Build diretta: PASS. Build Lake: PASS. Audit degli assiomi: PASS. Ricalcolo indipendente: PASS.**

**Obiettivo generale a 1 picco: NOT YET.** Sono dimostrati l'equazione unimodale, l'esclusione per `r ≤ 64`, l'identità multi-picco, l'esclusione `K ≤ 32` e la discesa fino a 65535. Il caso `r > 64` richiede un argomento non fornito dal certificato finito e non viene dichiarato.

Sorgente consegnato: `Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean`.

- Lunghezza: 3671 linee; SHA-256 `30255c768b92b638423369dcd6ab1ed24c1460a796b3560474824452b8058598`.
- Lean 4.33.1; solo `import Mathlib`; `warningAsError` attivo e mai disabilitato.
- `lake env lean -o ... CollatzCycleExclusion.lean`: PASS in 3:46.56, RSS massimo 7.522.652 KB.
- `lake build Collatz`: PASS, 8720 job in 3:46.96.
- `lake build`: PASS, 8732 job in 2.44 s.
- Dichiarazioni pubbliche e rapporti reali `#print axioms`: **571/571**.
- Dichiarazioni private: 0, quindi nessuna omessa dal manifest.
- Attributi: 17, tutti `simp`; nessun comando `attribute` autonomo; zero apostrofi.
- Assiomi osservati: solo `propext`, `Classical.choice`, `Quot.sound`.
- Dopo aver eliminato commenti e stringhe: zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assiomi custom o opzioni kernel-skip.
- Test fail-closed del generatore di audit: 4/4 PASS.

## Confini obbligatori

1. **Equazione corretta.** `one_peak_cycle_diophantine` richiede `1 ≤ m`, `1 ≤ e`, `n = 2^r*m-1` e `2^e ∣ 3^r*m-1`, e restituisce anche `3^r < 2^(r+e)`. La direzione inversa ricava la divisibilità dall'equazione.
2. **Caso a 1 picco limitato.** Il gap e la non-divisibilità sono certificati per `2 ≤ r ≤ 64`. `onePeak_parameters_trivial_of_forall_gap` è soltanto una riduzione condizionata e non viene usato come prova per ogni `r`.
3. **Equazione multi-picco.** La correzione è `C = Σ_i 2^(K_{i-1})3^(S-S_i)(3^r_i-2^r_i)`, con `C > 0` per una catena non vuota di blocchi dispari. Un ciclo impone `3^S < 2^K` e `n = C/(2^K-3^S)`.
4. **Bound finito, non globale.** Il massimo per `K ≤ 32` è `132105309184/5077565`, quindi `n ≤ 26017`. Il modulo usa `n < 32768` e 128 chunk da 256 input, senza scansionare tutti i naturali.
5. **Discesa solo finita.** Il teorema copre `3 ≤ n < 65536` con `1 ≤ k ≤ 15 * Nat.size n`. Non è un'affermazione di convergenza globale.
6. **Livello 14 non anticipato.** `S ≤ 68` e `t ≤ 5` non limitano `K`. La condizione Legendre `2K(2^K-3^S) ≤ 3^S log 3` non è automatica, e il ritorno banale `(1,8,4,175)` la fallisce. Servono realizzazione di parità e altri bound effettivi.

## Comandi e risultati osservati

Dalla radice del progetto:

```bash
lake env lean -o Collatz/Level13_CycleExclusion/CollatzCycleExclusion.olean \
  Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean
lake build Collatz
lake build
python3 Collatz/Level13_CycleExclusion/work/independent_checks.py
python3 Collatz/Level13_CycleExclusion/work/audit_release.py \
  Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean \
  --module Collatz.Level13_CycleExclusion.CollatzCycleExclusion \
  --out Collatz/Level13_CycleExclusion/checks/release
lake env lean Collatz/Level13_CycleExclusion/checks/release/Axioms.lean \
  > Collatz/Level13_CycleExclusion/checks/release/axioms.log 2>&1
python3 Collatz/Level13_CycleExclusion/work/audit_release.py \
  Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean \
  --module Collatz.Level13_CycleExclusion.CollatzCycleExclusion \
  --out Collatz/Level13_CycleExclusion/checks/release \
  --check-log Collatz/Level13_CycleExclusion/checks/release/axioms.log
lake env lean Collatz/Level13_CycleExclusion/checks/KeyStatements.lean
(cd Collatz/Level13_CycleExclusion/work && python3 -m unittest -v test_audit_release.py)
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level13_CycleExclusion
(cd Collatz/Level13_CycleExclusion && sha256sum -c checks/SHA256SUMS)
```

| Controllo | Esito | Evidenza |
|---|---|---|
| Build diretta e `.olean` | PASS, zero errori/warning | `checks/module-direct.log`, `.time` |
| `lake build Collatz` | PASS, 8720 job | `checks/lake-collatz.log`, `.time` |
| `lake build` completo | PASS, 8732 job | `checks/lake-all.log`, `.time` |
| Manifest sorgente | PASS, 571 pubbliche, 0 private | `checks/release/source-summary.json` |
| Assiomi pubblici | PASS, 571/571 solo standard | `checks/release/axioms.log`, `axioms-summary.json` |
| Attributi/apostrofi | 17 `simp`, zero apostrofi | `checks/source-audit.log` |
| Firme esportate | PASS | `checks/key-statements.log` |
| Test del generatore | 4/4 PASS | `checks/audit-unit-tests.log` |
| Ricalcolo indipendente | PASS | `checks/independent-checks.log`, `work/audit_summary.json` |
| Gate obiettivo originale | **NOT YET** per `r > 64` | `checks/siege-gate.log`, `ledger.md` |

L'unica modifica Lake è la radice Level 13. I Livelli 1–12 non sono stati cambiati.

## Ricalcolo indipendente

`work/independent_checks.py` usa interi Python a precisione arbitraria e verifica:

- l'unica soluzione `r=e=m=1` a 1 picco e l'assenza di candidati archimedei per `2 ≤ r ≤ 64`;
- il massimo bound `132105309184/5077565` a `(K,S)=(27,17)`, quindi `n ≤ 26017`;
- 832.480 valutazioni per `3 ≤ n ≤ 26017`, `1 ≤ K ≤ 32`, senza ritorni non banali;
- tutti i 65.533 profili di discesa con `k ≤ 15 * Nat.size n`;
- massimo rapporto `59/5` a 27, massimo tempo 135 a 35655, e gli anchor 703 e 1407.

Ulteriori replay verificano 1.048.480 passi per `[3,32768)`, 63 certificati a 1 picco, 102.400 prefissi e 386.480 equazioni di blocco, più due algoritmi indipendenti per i cicli. La scansione numerica non sostituisce le prove Lean e non chiude il caso `r > 64`.

## Sciame e assemblaggio

Ultramath `smxzzexxt` usa otto membri `moonshotai/kimi-k3.1-pro`. Sono accettati A (unimodale), B (gap a 1 picco), C (identità/cicli brevi), D (discesa), E (audit avversario), F (affine e frontiera) e G (algoritmi/benchmark). H fornisce l'integrazione con 571 dichiarazioni pubbliche.

L'assemblaggio usa un solo `import Mathlib`, una base canonica e nessun import dai Livelli 1–12. Le verifiche complete includono A/H, A+B, i 128 chunk dei cicli e i 256 chunk della discesa. Nessuna ipotesi residua viene introdotta per i cicli; il solo limite è che il teorema generale a 1 picco non è dimostrato.

## Tabella reale completa degli assiomi

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `CollatzCycleExclusion.acceleratedStep` | — | def | 31 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzCycleExclusion.acceleratedOrbit` | — | def | 35 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzCycleExclusion.acceleratedOrbit_zero` | @[simp] | theorem | 37 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzCycleExclusion.acceleratedOrbit_succ` | — | theorem | 39 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzCycleExclusion.cycleOdds` | — | def | 44 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzCycleExclusion.cycleCorrectionZ` | — | def | 50 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzCycleExclusion.cycleCorrectionZ_zero` | @[simp] | theorem | 56 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzCycleExclusion.cycleCorrectionZ_succ_of_even` | — | theorem | 58 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzCycleExclusion.cycleCorrectionZ_succ_of_odd` | — | theorem | 63 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzCycleExclusion.cycleOdds_zero` | @[simp] | theorem | 68 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzCycleExclusion.cycleOdds_succ_of_even` | — | theorem | 70 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzCycleExclusion.cycleOdds_succ_of_odd` | — | theorem | 75 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzCycleExclusion.two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ` | — | theorem | 81 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzCycleExclusion.cycleCorrection` | — | def | 129 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzCycleExclusion.cycleCorrection_zero` | @[simp] | theorem | 135 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzCycleExclusion.cycleCorrection_succ_of_even` | — | theorem | 137 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzCycleExclusion.cycleCorrection_succ_of_odd` | — | theorem | 142 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzCycleExclusion.natCast_cycleCorrection` | @[simp] | theorem | 147 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzCycleExclusion.cycleCorrectionZ_nonneg` | — | theorem | 157 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzCycleExclusion.cycleOdds_le` | — | theorem | 162 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzCycleExclusion.acceleratedStep_pos` | — | theorem | 173 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzCycleExclusion.acceleratedOrbit_pos` | — | theorem | 179 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzCycleExclusion.cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero` | — | theorem | 188 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzCycleExclusion.cycleCorrection_eq_zero_of_cycleOdds_eq_zero` | — | theorem | 201 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzCycleExclusion.cycle_eq_addZ` | — | theorem | 208 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzCycleExclusion.cycle_eq_subZ` | — | theorem | 214 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzCycleExclusion.cycle_eq_add` | — | theorem | 220 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzCycleExclusion.cycle_eq_sub` | — | theorem | 229 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzCycleExclusion.cycle_eq_add_real` | — | theorem | 236 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzCycleExclusion.cycle_eq_sub_real` | — | theorem | 242 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzCycleExclusion.three_pow_le_two_pow_of_cycle` | — | theorem | 249 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzCycleExclusion.cycleCorrection_pos_iff_gap_pos` | — | theorem | 262 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzCycleExclusion.cycle_exp_ratio` | — | theorem | 287 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzCycleExclusion.cycle_log_gap` | — | theorem | 299 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzCycleExclusion.cycleOdds_pos_of_cycle` | — | theorem | 316 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzCycleExclusion.zero_time_closed_and_cycleOdds_zero` | — | theorem | 331 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzCycleExclusion.zero_orbit_closed_and_cycleOdds_zero` | — | theorem | 335 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzCycleExclusion.acceleratedStep_castZ_of_even` | — | theorem | 347 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzCycleExclusion.acceleratedStep_castZ_of_odd` | — | theorem | 353 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzCycleExclusion.two_mul_acceleratedStep_castZ_of_even` | — | theorem | 360 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzCycleExclusion.two_mul_acceleratedStep_castZ_of_odd` | — | theorem | 368 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzCycleExclusion.trivial_cycle_one_odd_step_at_zero` | — | theorem | 376 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzCycleExclusion.trivial_cycle_two_odd_step_at_one` | — | theorem | 382 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzCycleExclusion.trivial_cycle_from_one` | — | theorem | 388 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzCycleExclusion.trivial_cycle_from_two` | — | theorem | 393 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzCycleExclusion.cycleCorrection_pos_of_cycleOdds_pos` | — | theorem | 399 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzCycleExclusion.cycleCorrection_scaled_bound_actual` | — | theorem | 412 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzCycleExclusion.cycleCorrection_bound_actual` | — | theorem | 443 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzCycleExclusion.cycleCorrection_pos_of_nontrivial_cycle` | — | theorem | 462 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzCycleExclusion.three_pow_lt_two_pow_of_nontrivial_cycle` | — | theorem | 469 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzCycleExclusion.shortCycle_arithmetic_table` | — | theorem | 480 | propext |
| 52 | `CollatzCycleExclusion.shortCycle_start_lt_32768` | — | theorem | 489 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzCycleExclusion.cycle_start_eq_correction_div_gap` | — | theorem | 511 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzCycleExclusion.cycle_start_le_correction_div_gap` | — | theorem | 525 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzCycleExclusion.shortCycleScan` | — | def | 533 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzCycleExclusion.shortCycleScan_zero` | @[simp] | theorem | 539 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzCycleExclusion.shortCycleScan_succ` | — | theorem | 542 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzCycleExclusion.acceleratedOrbit_shift` | — | theorem | 548 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzCycleExclusion.ne_orbit_of_shortCycleScan_eq_false` | — | theorem | 554 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzCycleExclusion.shortCycleEntry` | — | def | 575 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzCycleExclusion.shortCycleChunk` | — | def | 579 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzCycleExclusion.shortCycleChunk_zero` | @[simp] | theorem | 583 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzCycleExclusion.shortCycleChunk_succ` | — | theorem | 586 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzCycleExclusion.shortCycleEntry_eq_true_of_chunk` | — | theorem | 591 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzCycleExclusion.no_shortCycle_of_scan` | — | theorem | 605 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzCycleExclusion.shortCycleChunk_000` | — | theorem | 611 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzCycleExclusion.shortCycleChunk_001` | — | theorem | 615 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzCycleExclusion.shortCycleChunk_002` | — | theorem | 619 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzCycleExclusion.shortCycleChunk_003` | — | theorem | 623 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzCycleExclusion.shortCycleChunk_004` | — | theorem | 627 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzCycleExclusion.shortCycleChunk_005` | — | theorem | 631 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzCycleExclusion.shortCycleChunk_006` | — | theorem | 635 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzCycleExclusion.shortCycleChunk_007` | — | theorem | 639 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzCycleExclusion.shortCycleChunk_008` | — | theorem | 643 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzCycleExclusion.shortCycleChunk_009` | — | theorem | 647 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzCycleExclusion.shortCycleChunk_010` | — | theorem | 651 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzCycleExclusion.shortCycleChunk_011` | — | theorem | 655 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzCycleExclusion.shortCycleChunk_012` | — | theorem | 659 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzCycleExclusion.shortCycleChunk_013` | — | theorem | 663 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzCycleExclusion.shortCycleChunk_014` | — | theorem | 667 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzCycleExclusion.shortCycleChunk_015` | — | theorem | 671 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzCycleExclusion.shortCycleChunk_016` | — | theorem | 675 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzCycleExclusion.shortCycleChunk_017` | — | theorem | 679 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzCycleExclusion.shortCycleChunk_018` | — | theorem | 683 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzCycleExclusion.shortCycleChunk_019` | — | theorem | 687 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzCycleExclusion.shortCycleChunk_020` | — | theorem | 691 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzCycleExclusion.shortCycleChunk_021` | — | theorem | 695 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzCycleExclusion.shortCycleChunk_022` | — | theorem | 699 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzCycleExclusion.shortCycleChunk_023` | — | theorem | 703 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzCycleExclusion.shortCycleChunk_024` | — | theorem | 707 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzCycleExclusion.shortCycleChunk_025` | — | theorem | 711 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzCycleExclusion.shortCycleChunk_026` | — | theorem | 715 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzCycleExclusion.shortCycleChunk_027` | — | theorem | 719 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzCycleExclusion.shortCycleChunk_028` | — | theorem | 723 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzCycleExclusion.shortCycleChunk_029` | — | theorem | 727 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzCycleExclusion.shortCycleChunk_030` | — | theorem | 731 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzCycleExclusion.shortCycleChunk_031` | — | theorem | 735 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzCycleExclusion.shortCycleChunk_032` | — | theorem | 739 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzCycleExclusion.shortCycleChunk_033` | — | theorem | 743 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzCycleExclusion.shortCycleChunk_034` | — | theorem | 747 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzCycleExclusion.shortCycleChunk_035` | — | theorem | 751 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzCycleExclusion.shortCycleChunk_036` | — | theorem | 755 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzCycleExclusion.shortCycleChunk_037` | — | theorem | 759 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzCycleExclusion.shortCycleChunk_038` | — | theorem | 763 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzCycleExclusion.shortCycleChunk_039` | — | theorem | 767 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzCycleExclusion.shortCycleChunk_040` | — | theorem | 771 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzCycleExclusion.shortCycleChunk_041` | — | theorem | 775 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzCycleExclusion.shortCycleChunk_042` | — | theorem | 779 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzCycleExclusion.shortCycleChunk_043` | — | theorem | 783 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzCycleExclusion.shortCycleChunk_044` | — | theorem | 787 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzCycleExclusion.shortCycleChunk_045` | — | theorem | 791 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzCycleExclusion.shortCycleChunk_046` | — | theorem | 795 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzCycleExclusion.shortCycleChunk_047` | — | theorem | 799 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzCycleExclusion.shortCycleChunk_048` | — | theorem | 803 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzCycleExclusion.shortCycleChunk_049` | — | theorem | 807 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzCycleExclusion.shortCycleChunk_050` | — | theorem | 811 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzCycleExclusion.shortCycleChunk_051` | — | theorem | 815 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzCycleExclusion.shortCycleChunk_052` | — | theorem | 819 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzCycleExclusion.shortCycleChunk_053` | — | theorem | 823 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzCycleExclusion.shortCycleChunk_054` | — | theorem | 827 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzCycleExclusion.shortCycleChunk_055` | — | theorem | 831 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzCycleExclusion.shortCycleChunk_056` | — | theorem | 835 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzCycleExclusion.shortCycleChunk_057` | — | theorem | 839 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzCycleExclusion.shortCycleChunk_058` | — | theorem | 843 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzCycleExclusion.shortCycleChunk_059` | — | theorem | 847 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzCycleExclusion.shortCycleChunk_060` | — | theorem | 851 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzCycleExclusion.shortCycleChunk_061` | — | theorem | 855 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzCycleExclusion.shortCycleChunk_062` | — | theorem | 859 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzCycleExclusion.shortCycleChunk_063` | — | theorem | 863 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzCycleExclusion.shortCycleChunk_064` | — | theorem | 867 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzCycleExclusion.shortCycleChunk_065` | — | theorem | 871 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzCycleExclusion.shortCycleChunk_066` | — | theorem | 875 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzCycleExclusion.shortCycleChunk_067` | — | theorem | 879 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzCycleExclusion.shortCycleChunk_068` | — | theorem | 883 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzCycleExclusion.shortCycleChunk_069` | — | theorem | 887 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzCycleExclusion.shortCycleChunk_070` | — | theorem | 891 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzCycleExclusion.shortCycleChunk_071` | — | theorem | 895 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzCycleExclusion.shortCycleChunk_072` | — | theorem | 899 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzCycleExclusion.shortCycleChunk_073` | — | theorem | 903 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzCycleExclusion.shortCycleChunk_074` | — | theorem | 907 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzCycleExclusion.shortCycleChunk_075` | — | theorem | 911 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzCycleExclusion.shortCycleChunk_076` | — | theorem | 915 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzCycleExclusion.shortCycleChunk_077` | — | theorem | 919 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzCycleExclusion.shortCycleChunk_078` | — | theorem | 923 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzCycleExclusion.shortCycleChunk_079` | — | theorem | 927 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzCycleExclusion.shortCycleChunk_080` | — | theorem | 931 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzCycleExclusion.shortCycleChunk_081` | — | theorem | 935 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzCycleExclusion.shortCycleChunk_082` | — | theorem | 939 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzCycleExclusion.shortCycleChunk_083` | — | theorem | 943 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzCycleExclusion.shortCycleChunk_084` | — | theorem | 947 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzCycleExclusion.shortCycleChunk_085` | — | theorem | 951 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzCycleExclusion.shortCycleChunk_086` | — | theorem | 955 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzCycleExclusion.shortCycleChunk_087` | — | theorem | 959 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzCycleExclusion.shortCycleChunk_088` | — | theorem | 963 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzCycleExclusion.shortCycleChunk_089` | — | theorem | 967 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzCycleExclusion.shortCycleChunk_090` | — | theorem | 971 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzCycleExclusion.shortCycleChunk_091` | — | theorem | 975 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzCycleExclusion.shortCycleChunk_092` | — | theorem | 979 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzCycleExclusion.shortCycleChunk_093` | — | theorem | 983 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzCycleExclusion.shortCycleChunk_094` | — | theorem | 987 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzCycleExclusion.shortCycleChunk_095` | — | theorem | 991 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzCycleExclusion.shortCycleChunk_096` | — | theorem | 995 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzCycleExclusion.shortCycleChunk_097` | — | theorem | 999 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzCycleExclusion.shortCycleChunk_098` | — | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzCycleExclusion.shortCycleChunk_099` | — | theorem | 1007 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzCycleExclusion.shortCycleChunk_100` | — | theorem | 1011 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzCycleExclusion.shortCycleChunk_101` | — | theorem | 1015 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzCycleExclusion.shortCycleChunk_102` | — | theorem | 1019 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzCycleExclusion.shortCycleChunk_103` | — | theorem | 1023 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzCycleExclusion.shortCycleChunk_104` | — | theorem | 1027 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzCycleExclusion.shortCycleChunk_105` | — | theorem | 1031 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzCycleExclusion.shortCycleChunk_106` | — | theorem | 1035 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzCycleExclusion.shortCycleChunk_107` | — | theorem | 1039 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzCycleExclusion.shortCycleChunk_108` | — | theorem | 1043 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzCycleExclusion.shortCycleChunk_109` | — | theorem | 1047 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzCycleExclusion.shortCycleChunk_110` | — | theorem | 1051 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzCycleExclusion.shortCycleChunk_111` | — | theorem | 1055 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzCycleExclusion.shortCycleChunk_112` | — | theorem | 1059 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzCycleExclusion.shortCycleChunk_113` | — | theorem | 1063 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzCycleExclusion.shortCycleChunk_114` | — | theorem | 1067 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzCycleExclusion.shortCycleChunk_115` | — | theorem | 1071 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzCycleExclusion.shortCycleChunk_116` | — | theorem | 1075 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzCycleExclusion.shortCycleChunk_117` | — | theorem | 1079 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzCycleExclusion.shortCycleChunk_118` | — | theorem | 1083 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzCycleExclusion.shortCycleChunk_119` | — | theorem | 1087 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzCycleExclusion.shortCycleChunk_120` | — | theorem | 1091 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzCycleExclusion.shortCycleChunk_121` | — | theorem | 1095 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzCycleExclusion.shortCycleChunk_122` | — | theorem | 1099 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzCycleExclusion.shortCycleChunk_123` | — | theorem | 1103 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzCycleExclusion.shortCycleChunk_124` | — | theorem | 1107 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzCycleExclusion.shortCycleChunk_125` | — | theorem | 1111 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzCycleExclusion.shortCycleChunk_126` | — | theorem | 1115 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzCycleExclusion.shortCycleChunk_127` | — | theorem | 1119 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzCycleExclusion.shortCycleChunk_all` | — | theorem | 1123 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzCycleExclusion.no_shortCycle_bounded` | — | theorem | 1257 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzCycleExclusion.no_acceleratedCycle_of_le_32` | — | theorem | 1274 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzCycleExclusion.acceleratedOrbit_ne_of_le_32` | — | theorem | 1282 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzCycleExclusion.acceleratedOrbit_succ_shift` | — | theorem | 1290 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzCycleExclusion.acceleratedStep_of_even` | @[simp] | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzCycleExclusion.acceleratedStep_of_odd` | @[simp] | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzCycleExclusion.acceleratedOrbit_odd_run_add_one` | — | theorem | 1308 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzCycleExclusion.two_pow_mul_acceleratedOrbit_even_run` | — | theorem | 1345 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzCycleExclusion.acceleratedOrbit_even_run` | — | theorem | 1373 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzCycleExclusion.acceleratedOrbit_add` | — | theorem | 1381 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzCycleExclusion.acceleratedOrbit_one_peak` | — | theorem | 1389 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzCycleExclusion.two_pow_mul_acceleratedOrbit_one_peak` | — | theorem | 1409 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzCycleExclusion.one_peak_cycle_diophantine_int` | — | theorem | 1424 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzCycleExclusion.three_pow_lt_two_pow_of_one_peak_diophantine_int` | — | theorem | 1467 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzCycleExclusion.one_peak_diophantine_int_of_nat` | — | theorem | 1491 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzCycleExclusion.one_peak_cycle_diophantine` | — | theorem | 1503 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzCycleExclusion.two_pow_dvd_three_pow_mul_sub_one_of_one_peak_diophantine_int` | — | theorem | 1524 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzCycleExclusion.acceleratedOrbit_one_peak_eq_of_diophantine_int` | — | theorem | 1548 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzCycleExclusion.acceleratedOrbit_one_peak_eq_of_diophantine` | — | theorem | 1556 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzCycleExclusion.acceleratedOrbit_odd_run_add_one_of_le` | — | theorem | 1569 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzCycleExclusion.odd_acceleratedOrbit_of_lt_of_odd_run` | — | theorem | 1586 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzCycleExclusion.even_acceleratedOrbit_of_lt_of_two_pow_dvd` | — | theorem | 1600 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzCycleExclusion.even_acceleratedOrbit_one_peak_tail` | — | theorem | 1617 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzCycleExclusion.one_peak_cycle_diophantine_of_gap` | — | theorem | 1632 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzCycleExclusion.one_peak_cycle_one` | — | theorem | 1650 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzCycleExclusion.one_peak_return_without_even_tail_counterexample` | — | theorem | 1657 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzCycleExclusion.onePeakEvenSteps` | — | def | 1668 | propext, Quot.sound |
| 222 | `CollatzCycleExclusion.OnePeakGap` | — | def | 1672 | propext |
| 223 | `CollatzCycleExclusion.three_pow_lt_two_pow_of_onePeak_equation` | — | theorem | 1675 | propext, Quot.sound |
| 224 | `CollatzCycleExclusion.onePeak_denominator_le` | — | theorem | 1689 | propext, Quot.sound |
| 225 | `CollatzCycleExclusion.onePeak_archimedean_window` | — | theorem | 1700 | propext, Quot.sound |
| 226 | `CollatzCycleExclusion.onePeak_evenSteps_unique` | — | theorem | 1720 | propext, Quot.sound |
| 227 | `CollatzCycleExclusion.onePeak_evenSteps_eq` | — | theorem | 1739 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzCycleExclusion.no_onePeak_equation_of_gap` | — | theorem | 1751 | propext, Quot.sound |
| 229 | `CollatzCycleExclusion.onePeak_r_one_unique` | — | theorem | 1762 | propext, Quot.sound |
| 230 | `CollatzCycleExclusion.onePeakGap_iff` | — | theorem | 1782 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzCycleExclusion.onePeak_certificate_two_to_64` | — | theorem | 1791 | propext, Quot.sound |
| 232 | `CollatzCycleExclusion.onePeak_gap_two_to_64` | — | theorem | 1798 | propext, Quot.sound |
| 233 | `CollatzCycleExclusion.onePeak_nondivisibility_two_to_64` | — | theorem | 1803 | propext, Quot.sound |
| 234 | `CollatzCycleExclusion.onePeak_parameters_trivial_of_r_le_64` | — | theorem | 1809 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzCycleExclusion.no_nontrivial_onePeak_parameters_of_r_le_64` | — | theorem | 1826 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzCycleExclusion.onePeak_parameters_trivial_of_forall_gap` | — | theorem | 1838 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzCycleExclusion.no_nontrivial_one_peak_cycle_of_r_le_64` | — | theorem | 1860 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzCycleExclusion.descentSearch` | — | def | 1874 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzCycleExclusion.firstDescent` | — | def | 1881 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzCycleExclusion.descentSearch_some` | — | theorem | 1884 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzCycleExclusion.firstDescent_some` | — | theorem | 1911 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzCycleExclusion.descentChunkCertified` | — | def | 1920 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzCycleExclusion.DescentCertified` | — | def | 1925 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzCycleExclusion.descentChunkCertified_sound` | — | theorem | 1929 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzCycleExclusion.descentCertified_union` | — | theorem | 1940 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzCycleExclusion.firstDescent_27` | — | theorem | 1950 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzCycleExclusion.descent_27` | — | theorem | 1952 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzCycleExclusion.descent_chunk_000` | — | theorem | 1957 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzCycleExclusion.descent_chunk_001` | — | theorem | 1960 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzCycleExclusion.descent_chunk_002` | — | theorem | 1963 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzCycleExclusion.descent_chunk_003` | — | theorem | 1966 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzCycleExclusion.descent_chunk_004` | — | theorem | 1969 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzCycleExclusion.descent_chunk_005` | — | theorem | 1972 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzCycleExclusion.descent_chunk_006` | — | theorem | 1975 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzCycleExclusion.descent_chunk_007` | — | theorem | 1978 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzCycleExclusion.descent_chunk_008` | — | theorem | 1981 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzCycleExclusion.descent_chunk_009` | — | theorem | 1984 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzCycleExclusion.descent_chunk_010` | — | theorem | 1987 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzCycleExclusion.descent_chunk_011` | — | theorem | 1990 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzCycleExclusion.descent_chunk_012` | — | theorem | 1993 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzCycleExclusion.descent_chunk_013` | — | theorem | 1996 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzCycleExclusion.descent_chunk_014` | — | theorem | 1999 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzCycleExclusion.descent_chunk_015` | — | theorem | 2002 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzCycleExclusion.descent_chunk_016` | — | theorem | 2005 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzCycleExclusion.descent_chunk_017` | — | theorem | 2008 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzCycleExclusion.descent_chunk_018` | — | theorem | 2011 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzCycleExclusion.descent_chunk_019` | — | theorem | 2014 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzCycleExclusion.descent_chunk_020` | — | theorem | 2017 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzCycleExclusion.descent_chunk_021` | — | theorem | 2020 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzCycleExclusion.descent_chunk_022` | — | theorem | 2023 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzCycleExclusion.descent_chunk_023` | — | theorem | 2026 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzCycleExclusion.descent_chunk_024` | — | theorem | 2029 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzCycleExclusion.descent_chunk_025` | — | theorem | 2032 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzCycleExclusion.descent_chunk_026` | — | theorem | 2035 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzCycleExclusion.descent_chunk_027` | — | theorem | 2038 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzCycleExclusion.descent_chunk_028` | — | theorem | 2041 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzCycleExclusion.descent_chunk_029` | — | theorem | 2044 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzCycleExclusion.descent_chunk_030` | — | theorem | 2047 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzCycleExclusion.descent_chunk_031` | — | theorem | 2050 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzCycleExclusion.descent_chunk_032` | — | theorem | 2053 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzCycleExclusion.descent_chunk_033` | — | theorem | 2056 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzCycleExclusion.descent_chunk_034` | — | theorem | 2059 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzCycleExclusion.descent_chunk_035` | — | theorem | 2062 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzCycleExclusion.descent_chunk_036` | — | theorem | 2065 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzCycleExclusion.descent_chunk_037` | — | theorem | 2068 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzCycleExclusion.descent_chunk_038` | — | theorem | 2071 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzCycleExclusion.descent_chunk_039` | — | theorem | 2074 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzCycleExclusion.descent_chunk_040` | — | theorem | 2077 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzCycleExclusion.descent_chunk_041` | — | theorem | 2080 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzCycleExclusion.descent_chunk_042` | — | theorem | 2083 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzCycleExclusion.descent_chunk_043` | — | theorem | 2086 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzCycleExclusion.descent_chunk_044` | — | theorem | 2089 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzCycleExclusion.descent_chunk_045` | — | theorem | 2092 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzCycleExclusion.descent_chunk_046` | — | theorem | 2095 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzCycleExclusion.descent_chunk_047` | — | theorem | 2098 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzCycleExclusion.descent_chunk_048` | — | theorem | 2101 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzCycleExclusion.descent_chunk_049` | — | theorem | 2104 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzCycleExclusion.descent_chunk_050` | — | theorem | 2107 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzCycleExclusion.descent_chunk_051` | — | theorem | 2110 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzCycleExclusion.descent_chunk_052` | — | theorem | 2113 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzCycleExclusion.descent_chunk_053` | — | theorem | 2116 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzCycleExclusion.descent_chunk_054` | — | theorem | 2119 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzCycleExclusion.descent_chunk_055` | — | theorem | 2122 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzCycleExclusion.descent_chunk_056` | — | theorem | 2125 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzCycleExclusion.descent_chunk_057` | — | theorem | 2128 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzCycleExclusion.descent_chunk_058` | — | theorem | 2131 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzCycleExclusion.descent_chunk_059` | — | theorem | 2134 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzCycleExclusion.descent_chunk_060` | — | theorem | 2137 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzCycleExclusion.descent_chunk_061` | — | theorem | 2140 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzCycleExclusion.descent_chunk_062` | — | theorem | 2143 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzCycleExclusion.descent_chunk_063` | — | theorem | 2146 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzCycleExclusion.descent_chunk_064` | — | theorem | 2149 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzCycleExclusion.descent_chunk_065` | — | theorem | 2152 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzCycleExclusion.descent_chunk_066` | — | theorem | 2155 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzCycleExclusion.descent_chunk_067` | — | theorem | 2158 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzCycleExclusion.descent_chunk_068` | — | theorem | 2161 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzCycleExclusion.descent_chunk_069` | — | theorem | 2164 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzCycleExclusion.descent_chunk_070` | — | theorem | 2167 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzCycleExclusion.descent_chunk_071` | — | theorem | 2170 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzCycleExclusion.descent_chunk_072` | — | theorem | 2173 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzCycleExclusion.descent_chunk_073` | — | theorem | 2176 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzCycleExclusion.descent_chunk_074` | — | theorem | 2179 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzCycleExclusion.descent_chunk_075` | — | theorem | 2182 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzCycleExclusion.descent_chunk_076` | — | theorem | 2185 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzCycleExclusion.descent_chunk_077` | — | theorem | 2188 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzCycleExclusion.descent_chunk_078` | — | theorem | 2191 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzCycleExclusion.descent_chunk_079` | — | theorem | 2194 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzCycleExclusion.descent_chunk_080` | — | theorem | 2197 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzCycleExclusion.descent_chunk_081` | — | theorem | 2200 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzCycleExclusion.descent_chunk_082` | — | theorem | 2203 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzCycleExclusion.descent_chunk_083` | — | theorem | 2206 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzCycleExclusion.descent_chunk_084` | — | theorem | 2209 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzCycleExclusion.descent_chunk_085` | — | theorem | 2212 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzCycleExclusion.descent_chunk_086` | — | theorem | 2215 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzCycleExclusion.descent_chunk_087` | — | theorem | 2218 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzCycleExclusion.descent_chunk_088` | — | theorem | 2221 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzCycleExclusion.descent_chunk_089` | — | theorem | 2224 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzCycleExclusion.descent_chunk_090` | — | theorem | 2227 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzCycleExclusion.descent_chunk_091` | — | theorem | 2230 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzCycleExclusion.descent_chunk_092` | — | theorem | 2233 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzCycleExclusion.descent_chunk_093` | — | theorem | 2236 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzCycleExclusion.descent_chunk_094` | — | theorem | 2239 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzCycleExclusion.descent_chunk_095` | — | theorem | 2242 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzCycleExclusion.descent_chunk_096` | — | theorem | 2245 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzCycleExclusion.descent_chunk_097` | — | theorem | 2248 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzCycleExclusion.descent_chunk_098` | — | theorem | 2251 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzCycleExclusion.descent_chunk_099` | — | theorem | 2254 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzCycleExclusion.descent_chunk_100` | — | theorem | 2257 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzCycleExclusion.descent_chunk_101` | — | theorem | 2260 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzCycleExclusion.descent_chunk_102` | — | theorem | 2263 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzCycleExclusion.descent_chunk_103` | — | theorem | 2266 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzCycleExclusion.descent_chunk_104` | — | theorem | 2269 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzCycleExclusion.descent_chunk_105` | — | theorem | 2272 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzCycleExclusion.descent_chunk_106` | — | theorem | 2275 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzCycleExclusion.descent_chunk_107` | — | theorem | 2278 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzCycleExclusion.descent_chunk_108` | — | theorem | 2281 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzCycleExclusion.descent_chunk_109` | — | theorem | 2284 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzCycleExclusion.descent_chunk_110` | — | theorem | 2287 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzCycleExclusion.descent_chunk_111` | — | theorem | 2290 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzCycleExclusion.descent_chunk_112` | — | theorem | 2293 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzCycleExclusion.descent_chunk_113` | — | theorem | 2296 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzCycleExclusion.descent_chunk_114` | — | theorem | 2299 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzCycleExclusion.descent_chunk_115` | — | theorem | 2302 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzCycleExclusion.descent_chunk_116` | — | theorem | 2305 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzCycleExclusion.descent_chunk_117` | — | theorem | 2308 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzCycleExclusion.descent_chunk_118` | — | theorem | 2311 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzCycleExclusion.descent_chunk_119` | — | theorem | 2314 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzCycleExclusion.descent_chunk_120` | — | theorem | 2317 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzCycleExclusion.descent_chunk_121` | — | theorem | 2320 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzCycleExclusion.descent_chunk_122` | — | theorem | 2323 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzCycleExclusion.descent_chunk_123` | — | theorem | 2326 | propext, Classical.choice, Quot.sound |
| 372 | `CollatzCycleExclusion.descent_chunk_124` | — | theorem | 2329 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzCycleExclusion.descent_chunk_125` | — | theorem | 2332 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzCycleExclusion.descent_chunk_126` | — | theorem | 2335 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzCycleExclusion.descent_chunk_127` | — | theorem | 2338 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzCycleExclusion.descent_chunk_128` | — | theorem | 2341 | propext, Classical.choice, Quot.sound |
| 377 | `CollatzCycleExclusion.descent_chunk_129` | — | theorem | 2344 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzCycleExclusion.descent_chunk_130` | — | theorem | 2347 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzCycleExclusion.descent_chunk_131` | — | theorem | 2350 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzCycleExclusion.descent_chunk_132` | — | theorem | 2353 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzCycleExclusion.descent_chunk_133` | — | theorem | 2356 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzCycleExclusion.descent_chunk_134` | — | theorem | 2359 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzCycleExclusion.descent_chunk_135` | — | theorem | 2362 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzCycleExclusion.descent_chunk_136` | — | theorem | 2365 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzCycleExclusion.descent_chunk_137` | — | theorem | 2368 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzCycleExclusion.descent_chunk_138` | — | theorem | 2371 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzCycleExclusion.descent_chunk_139` | — | theorem | 2374 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzCycleExclusion.descent_chunk_140` | — | theorem | 2377 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzCycleExclusion.descent_chunk_141` | — | theorem | 2380 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzCycleExclusion.descent_chunk_142` | — | theorem | 2383 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzCycleExclusion.descent_chunk_143` | — | theorem | 2386 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzCycleExclusion.descent_chunk_144` | — | theorem | 2389 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzCycleExclusion.descent_chunk_145` | — | theorem | 2392 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzCycleExclusion.descent_chunk_146` | — | theorem | 2395 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzCycleExclusion.descent_chunk_147` | — | theorem | 2398 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzCycleExclusion.descent_chunk_148` | — | theorem | 2401 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzCycleExclusion.descent_chunk_149` | — | theorem | 2404 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzCycleExclusion.descent_chunk_150` | — | theorem | 2407 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzCycleExclusion.descent_chunk_151` | — | theorem | 2410 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzCycleExclusion.descent_chunk_152` | — | theorem | 2413 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzCycleExclusion.descent_chunk_153` | — | theorem | 2416 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzCycleExclusion.descent_chunk_154` | — | theorem | 2419 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzCycleExclusion.descent_chunk_155` | — | theorem | 2422 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzCycleExclusion.descent_chunk_156` | — | theorem | 2425 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzCycleExclusion.descent_chunk_157` | — | theorem | 2428 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzCycleExclusion.descent_chunk_158` | — | theorem | 2431 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzCycleExclusion.descent_chunk_159` | — | theorem | 2434 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzCycleExclusion.descent_chunk_160` | — | theorem | 2437 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzCycleExclusion.descent_chunk_161` | — | theorem | 2440 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzCycleExclusion.descent_chunk_162` | — | theorem | 2443 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzCycleExclusion.descent_chunk_163` | — | theorem | 2446 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzCycleExclusion.descent_chunk_164` | — | theorem | 2449 | propext, Classical.choice, Quot.sound |
| 413 | `CollatzCycleExclusion.descent_chunk_165` | — | theorem | 2452 | propext, Classical.choice, Quot.sound |
| 414 | `CollatzCycleExclusion.descent_chunk_166` | — | theorem | 2455 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzCycleExclusion.descent_chunk_167` | — | theorem | 2458 | propext, Classical.choice, Quot.sound |
| 416 | `CollatzCycleExclusion.descent_chunk_168` | — | theorem | 2461 | propext, Classical.choice, Quot.sound |
| 417 | `CollatzCycleExclusion.descent_chunk_169` | — | theorem | 2464 | propext, Classical.choice, Quot.sound |
| 418 | `CollatzCycleExclusion.descent_chunk_170` | — | theorem | 2467 | propext, Classical.choice, Quot.sound |
| 419 | `CollatzCycleExclusion.descent_chunk_171` | — | theorem | 2470 | propext, Classical.choice, Quot.sound |
| 420 | `CollatzCycleExclusion.descent_chunk_172` | — | theorem | 2473 | propext, Classical.choice, Quot.sound |
| 421 | `CollatzCycleExclusion.descent_chunk_173` | — | theorem | 2476 | propext, Classical.choice, Quot.sound |
| 422 | `CollatzCycleExclusion.descent_chunk_174` | — | theorem | 2479 | propext, Classical.choice, Quot.sound |
| 423 | `CollatzCycleExclusion.descent_chunk_175` | — | theorem | 2482 | propext, Classical.choice, Quot.sound |
| 424 | `CollatzCycleExclusion.descent_chunk_176` | — | theorem | 2485 | propext, Classical.choice, Quot.sound |
| 425 | `CollatzCycleExclusion.descent_chunk_177` | — | theorem | 2488 | propext, Classical.choice, Quot.sound |
| 426 | `CollatzCycleExclusion.descent_chunk_178` | — | theorem | 2491 | propext, Classical.choice, Quot.sound |
| 427 | `CollatzCycleExclusion.descent_chunk_179` | — | theorem | 2494 | propext, Classical.choice, Quot.sound |
| 428 | `CollatzCycleExclusion.descent_chunk_180` | — | theorem | 2497 | propext, Classical.choice, Quot.sound |
| 429 | `CollatzCycleExclusion.descent_chunk_181` | — | theorem | 2500 | propext, Classical.choice, Quot.sound |
| 430 | `CollatzCycleExclusion.descent_chunk_182` | — | theorem | 2503 | propext, Classical.choice, Quot.sound |
| 431 | `CollatzCycleExclusion.descent_chunk_183` | — | theorem | 2506 | propext, Classical.choice, Quot.sound |
| 432 | `CollatzCycleExclusion.descent_chunk_184` | — | theorem | 2509 | propext, Classical.choice, Quot.sound |
| 433 | `CollatzCycleExclusion.descent_chunk_185` | — | theorem | 2512 | propext, Classical.choice, Quot.sound |
| 434 | `CollatzCycleExclusion.descent_chunk_186` | — | theorem | 2515 | propext, Classical.choice, Quot.sound |
| 435 | `CollatzCycleExclusion.descent_chunk_187` | — | theorem | 2518 | propext, Classical.choice, Quot.sound |
| 436 | `CollatzCycleExclusion.descent_chunk_188` | — | theorem | 2521 | propext, Classical.choice, Quot.sound |
| 437 | `CollatzCycleExclusion.descent_chunk_189` | — | theorem | 2524 | propext, Classical.choice, Quot.sound |
| 438 | `CollatzCycleExclusion.descent_chunk_190` | — | theorem | 2527 | propext, Classical.choice, Quot.sound |
| 439 | `CollatzCycleExclusion.descent_chunk_191` | — | theorem | 2530 | propext, Classical.choice, Quot.sound |
| 440 | `CollatzCycleExclusion.descent_chunk_192` | — | theorem | 2533 | propext, Classical.choice, Quot.sound |
| 441 | `CollatzCycleExclusion.descent_chunk_193` | — | theorem | 2536 | propext, Classical.choice, Quot.sound |
| 442 | `CollatzCycleExclusion.descent_chunk_194` | — | theorem | 2539 | propext, Classical.choice, Quot.sound |
| 443 | `CollatzCycleExclusion.descent_chunk_195` | — | theorem | 2542 | propext, Classical.choice, Quot.sound |
| 444 | `CollatzCycleExclusion.descent_chunk_196` | — | theorem | 2545 | propext, Classical.choice, Quot.sound |
| 445 | `CollatzCycleExclusion.descent_chunk_197` | — | theorem | 2548 | propext, Classical.choice, Quot.sound |
| 446 | `CollatzCycleExclusion.descent_chunk_198` | — | theorem | 2551 | propext, Classical.choice, Quot.sound |
| 447 | `CollatzCycleExclusion.descent_chunk_199` | — | theorem | 2554 | propext, Classical.choice, Quot.sound |
| 448 | `CollatzCycleExclusion.descent_chunk_200` | — | theorem | 2557 | propext, Classical.choice, Quot.sound |
| 449 | `CollatzCycleExclusion.descent_chunk_201` | — | theorem | 2560 | propext, Classical.choice, Quot.sound |
| 450 | `CollatzCycleExclusion.descent_chunk_202` | — | theorem | 2563 | propext, Classical.choice, Quot.sound |
| 451 | `CollatzCycleExclusion.descent_chunk_203` | — | theorem | 2566 | propext, Classical.choice, Quot.sound |
| 452 | `CollatzCycleExclusion.descent_chunk_204` | — | theorem | 2569 | propext, Classical.choice, Quot.sound |
| 453 | `CollatzCycleExclusion.descent_chunk_205` | — | theorem | 2572 | propext, Classical.choice, Quot.sound |
| 454 | `CollatzCycleExclusion.descent_chunk_206` | — | theorem | 2575 | propext, Classical.choice, Quot.sound |
| 455 | `CollatzCycleExclusion.descent_chunk_207` | — | theorem | 2578 | propext, Classical.choice, Quot.sound |
| 456 | `CollatzCycleExclusion.descent_chunk_208` | — | theorem | 2581 | propext, Classical.choice, Quot.sound |
| 457 | `CollatzCycleExclusion.descent_chunk_209` | — | theorem | 2584 | propext, Classical.choice, Quot.sound |
| 458 | `CollatzCycleExclusion.descent_chunk_210` | — | theorem | 2587 | propext, Classical.choice, Quot.sound |
| 459 | `CollatzCycleExclusion.descent_chunk_211` | — | theorem | 2590 | propext, Classical.choice, Quot.sound |
| 460 | `CollatzCycleExclusion.descent_chunk_212` | — | theorem | 2593 | propext, Classical.choice, Quot.sound |
| 461 | `CollatzCycleExclusion.descent_chunk_213` | — | theorem | 2596 | propext, Classical.choice, Quot.sound |
| 462 | `CollatzCycleExclusion.descent_chunk_214` | — | theorem | 2599 | propext, Classical.choice, Quot.sound |
| 463 | `CollatzCycleExclusion.descent_chunk_215` | — | theorem | 2602 | propext, Classical.choice, Quot.sound |
| 464 | `CollatzCycleExclusion.descent_chunk_216` | — | theorem | 2605 | propext, Classical.choice, Quot.sound |
| 465 | `CollatzCycleExclusion.descent_chunk_217` | — | theorem | 2608 | propext, Classical.choice, Quot.sound |
| 466 | `CollatzCycleExclusion.descent_chunk_218` | — | theorem | 2611 | propext, Classical.choice, Quot.sound |
| 467 | `CollatzCycleExclusion.descent_chunk_219` | — | theorem | 2614 | propext, Classical.choice, Quot.sound |
| 468 | `CollatzCycleExclusion.descent_chunk_220` | — | theorem | 2617 | propext, Classical.choice, Quot.sound |
| 469 | `CollatzCycleExclusion.descent_chunk_221` | — | theorem | 2620 | propext, Classical.choice, Quot.sound |
| 470 | `CollatzCycleExclusion.descent_chunk_222` | — | theorem | 2623 | propext, Classical.choice, Quot.sound |
| 471 | `CollatzCycleExclusion.descent_chunk_223` | — | theorem | 2626 | propext, Classical.choice, Quot.sound |
| 472 | `CollatzCycleExclusion.descent_chunk_224` | — | theorem | 2629 | propext, Classical.choice, Quot.sound |
| 473 | `CollatzCycleExclusion.descent_chunk_225` | — | theorem | 2632 | propext, Classical.choice, Quot.sound |
| 474 | `CollatzCycleExclusion.descent_chunk_226` | — | theorem | 2635 | propext, Classical.choice, Quot.sound |
| 475 | `CollatzCycleExclusion.descent_chunk_227` | — | theorem | 2638 | propext, Classical.choice, Quot.sound |
| 476 | `CollatzCycleExclusion.descent_chunk_228` | — | theorem | 2641 | propext, Classical.choice, Quot.sound |
| 477 | `CollatzCycleExclusion.descent_chunk_229` | — | theorem | 2644 | propext, Classical.choice, Quot.sound |
| 478 | `CollatzCycleExclusion.descent_chunk_230` | — | theorem | 2647 | propext, Classical.choice, Quot.sound |
| 479 | `CollatzCycleExclusion.descent_chunk_231` | — | theorem | 2650 | propext, Classical.choice, Quot.sound |
| 480 | `CollatzCycleExclusion.descent_chunk_232` | — | theorem | 2653 | propext, Classical.choice, Quot.sound |
| 481 | `CollatzCycleExclusion.descent_chunk_233` | — | theorem | 2656 | propext, Classical.choice, Quot.sound |
| 482 | `CollatzCycleExclusion.descent_chunk_234` | — | theorem | 2659 | propext, Classical.choice, Quot.sound |
| 483 | `CollatzCycleExclusion.descent_chunk_235` | — | theorem | 2662 | propext, Classical.choice, Quot.sound |
| 484 | `CollatzCycleExclusion.descent_chunk_236` | — | theorem | 2665 | propext, Classical.choice, Quot.sound |
| 485 | `CollatzCycleExclusion.descent_chunk_237` | — | theorem | 2668 | propext, Classical.choice, Quot.sound |
| 486 | `CollatzCycleExclusion.descent_chunk_238` | — | theorem | 2671 | propext, Classical.choice, Quot.sound |
| 487 | `CollatzCycleExclusion.descent_chunk_239` | — | theorem | 2674 | propext, Classical.choice, Quot.sound |
| 488 | `CollatzCycleExclusion.descent_chunk_240` | — | theorem | 2677 | propext, Classical.choice, Quot.sound |
| 489 | `CollatzCycleExclusion.descent_chunk_241` | — | theorem | 2680 | propext, Classical.choice, Quot.sound |
| 490 | `CollatzCycleExclusion.descent_chunk_242` | — | theorem | 2683 | propext, Classical.choice, Quot.sound |
| 491 | `CollatzCycleExclusion.descent_chunk_243` | — | theorem | 2686 | propext, Classical.choice, Quot.sound |
| 492 | `CollatzCycleExclusion.descent_chunk_244` | — | theorem | 2689 | propext, Classical.choice, Quot.sound |
| 493 | `CollatzCycleExclusion.descent_chunk_245` | — | theorem | 2692 | propext, Classical.choice, Quot.sound |
| 494 | `CollatzCycleExclusion.descent_chunk_246` | — | theorem | 2695 | propext, Classical.choice, Quot.sound |
| 495 | `CollatzCycleExclusion.descent_chunk_247` | — | theorem | 2698 | propext, Classical.choice, Quot.sound |
| 496 | `CollatzCycleExclusion.descent_chunk_248` | — | theorem | 2701 | propext, Classical.choice, Quot.sound |
| 497 | `CollatzCycleExclusion.descent_chunk_249` | — | theorem | 2704 | propext, Classical.choice, Quot.sound |
| 498 | `CollatzCycleExclusion.descent_chunk_250` | — | theorem | 2707 | propext, Classical.choice, Quot.sound |
| 499 | `CollatzCycleExclusion.descent_chunk_251` | — | theorem | 2710 | propext, Classical.choice, Quot.sound |
| 500 | `CollatzCycleExclusion.descent_chunk_252` | — | theorem | 2713 | propext, Classical.choice, Quot.sound |
| 501 | `CollatzCycleExclusion.descent_chunk_253` | — | theorem | 2716 | propext, Classical.choice, Quot.sound |
| 502 | `CollatzCycleExclusion.descent_chunk_254` | — | theorem | 2719 | propext, Classical.choice, Quot.sound |
| 503 | `CollatzCycleExclusion.descent_chunk_255` | — | theorem | 2722 | propext, Classical.choice, Quot.sound |
| 504 | `CollatzCycleExclusion.descent_group_00` | — | theorem | 2725 | propext, Classical.choice, Quot.sound |
| 505 | `CollatzCycleExclusion.descent_group_01` | — | theorem | 2759 | propext, Classical.choice, Quot.sound |
| 506 | `CollatzCycleExclusion.descent_group_02` | — | theorem | 2793 | propext, Classical.choice, Quot.sound |
| 507 | `CollatzCycleExclusion.descent_group_03` | — | theorem | 2827 | propext, Classical.choice, Quot.sound |
| 508 | `CollatzCycleExclusion.descent_group_04` | — | theorem | 2861 | propext, Classical.choice, Quot.sound |
| 509 | `CollatzCycleExclusion.descent_group_05` | — | theorem | 2895 | propext, Classical.choice, Quot.sound |
| 510 | `CollatzCycleExclusion.descent_group_06` | — | theorem | 2929 | propext, Classical.choice, Quot.sound |
| 511 | `CollatzCycleExclusion.descent_group_07` | — | theorem | 2963 | propext, Classical.choice, Quot.sound |
| 512 | `CollatzCycleExclusion.descent_group_08` | — | theorem | 2997 | propext, Classical.choice, Quot.sound |
| 513 | `CollatzCycleExclusion.descent_group_09` | — | theorem | 3031 | propext, Classical.choice, Quot.sound |
| 514 | `CollatzCycleExclusion.descent_group_10` | — | theorem | 3065 | propext, Classical.choice, Quot.sound |
| 515 | `CollatzCycleExclusion.descent_group_11` | — | theorem | 3099 | propext, Classical.choice, Quot.sound |
| 516 | `CollatzCycleExclusion.descent_group_12` | — | theorem | 3133 | propext, Classical.choice, Quot.sound |
| 517 | `CollatzCycleExclusion.descent_group_13` | — | theorem | 3167 | propext, Classical.choice, Quot.sound |
| 518 | `CollatzCycleExclusion.descent_group_14` | — | theorem | 3201 | propext, Classical.choice, Quot.sound |
| 519 | `CollatzCycleExclusion.descent_group_15` | — | theorem | 3235 | propext, Classical.choice, Quot.sound |
| 520 | `CollatzCycleExclusion.accelerated_descent_below_65536` | — | theorem | 3271 | propext, Classical.choice, Quot.sound |
| 521 | `CollatzCycleExclusion.finite_descent_15_size` | — | theorem | 3310 | propext, Classical.choice, Quot.sound |
| 522 | `CollatzLevel13Affine.Block` | — | structure | 3329 | Nessuno |
| 523 | `CollatzLevel13Affine.Block.length` | — | def | 3334 | Nessuno |
| 524 | `CollatzLevel13Affine.Affine` | — | structure | 3337 | Nessuno |
| 525 | `CollatzLevel13Affine.Block.affine` | — | def | 3343 | propext |
| 526 | `CollatzLevel13Affine.Affine.comp` | — | def | 3349 | Nessuno |
| 527 | `CollatzLevel13Affine.Affine.id` | — | def | 3355 | Nessuno |
| 528 | `CollatzLevel13Affine.Affine.Holds` | — | def | 3358 | Nessuno |
| 529 | `CollatzLevel13Affine.Affine.comp_holds` | — | theorem | 3362 | propext, Classical.choice, Quot.sound |
| 530 | `CollatzLevel13Affine.totalOdds` | — | def | 3370 | propext |
| 531 | `CollatzLevel13Affine.totalLength` | — | def | 3373 | propext |
| 532 | `CollatzLevel13Affine.correction` | — | def | 3378 | propext |
| 533 | `CollatzLevel13Affine.composeAll` | — | def | 3385 | propext |
| 534 | `CollatzLevel13Affine.composeAll_den` | @[simp] | theorem | 3389 | propext |
| 535 | `CollatzLevel13Affine.composeAll_num` | @[simp] | theorem | 3397 | propext |
| 536 | `CollatzLevel13Affine.composeAll_cor` | @[simp] | theorem | 3404 | propext |
| 537 | `CollatzLevel13Affine.Run` | — | inductive | 3412 | propext |
| 538 | `CollatzLevel13Affine.run_composeAll_holds` | — | theorem | 3419 | propext, Classical.choice, Quot.sound |
| 539 | `CollatzLevel13Affine.cycle_equation` | — | theorem | 3428 | propext, Classical.choice, Quot.sound |
| 540 | `CollatzLevel13Affine.correction_nonneg` | — | theorem | 3436 | propext, Classical.choice, Quot.sound |
| 541 | `CollatzLevel13Affine.correction_pos_cons` | — | theorem | 3448 | propext, Classical.choice, Quot.sound |
| 542 | `CollatzLevel13Affine.correction_pos` | — | theorem | 3458 | propext, Classical.choice, Quot.sound |
| 543 | `CollatzLevel13Affine.cycle_gap_pos` | — | theorem | 3466 | propext, Classical.choice, Quot.sound |
| 544 | `CollatzLevel13Affine.three_pow_lt_two_pow_of_cycle` | — | theorem | 3477 | propext, Classical.choice, Quot.sound |
| 545 | `CollatzLevel13AffineAudit.unbounded_abstract_sharp_data` | — | theorem | 3499 | propext, Classical.choice, Quot.sound |
| 546 | `CollatzLevel13AffineAudit.trivial_cycle_fails_power_legendre_comparison` | — | theorem | 3527 | propext, Classical.choice, Quot.sound |
| 547 | `CollatzCycleExclusionAudit.acceleratedStep` | — | def | 3541 | propext, Classical.choice, Quot.sound |
| 548 | `CollatzCycleExclusionAudit.acceleratedOrbit` | — | def | 3545 | propext, Classical.choice, Quot.sound |
| 549 | `CollatzCycleExclusionAudit.acceleratedOrbit_zero` | @[simp] | theorem | 3547 | propext, Classical.choice, Quot.sound |
| 550 | `CollatzCycleExclusionAudit.acceleratedOrbit_succ` | — | theorem | 3549 | propext, Classical.choice, Quot.sound |
| 551 | `CollatzCycleExclusionAudit.acceleratedStep_zero` | @[simp] | theorem | 3553 | propext, Classical.choice, Quot.sound |
| 552 | `CollatzCycleExclusionAudit.acceleratedStep_one` | @[simp] | theorem | 3556 | propext, Classical.choice, Quot.sound |
| 553 | `CollatzCycleExclusionAudit.acceleratedStep_two` | @[simp] | theorem | 3559 | propext, Classical.choice, Quot.sound |
| 554 | `CollatzCycleExclusionAudit.acceleratedStep_eq_self_iff` | — | theorem | 3563 | propext, Classical.choice, Quot.sound |
| 555 | `CollatzCycleExclusionAudit.trivial_two_cycle` | — | theorem | 3581 | propext, Classical.choice, Quot.sound |
| 556 | `CollatzCycleExclusionAudit.one_peak_iff_needs_even_run` | — | theorem | 3587 | propext, Classical.choice, Quot.sound |
| 557 | `CollatzCycleExclusionAudit.one_peak_quotient_needs_divisibility` | — | theorem | 3594 | propext, Classical.choice, Quot.sound |
| 558 | `CollatzCycleExclusionAudit.one_peak_nat_subtraction_needs_e_pos` | — | theorem | 3601 | propext, Classical.choice, Quot.sound |
| 559 | `CollatzCycleExclusionAudit.descent_27_witness` | — | theorem | 3607 | propext, Classical.choice, Quot.sound |
| 560 | `CollatzCycleExclusionKernelAudit.acceleratedStep` | — | def | 3622 | propext, Classical.choice, Quot.sound |
| 561 | `CollatzCycleExclusionKernelAudit.acceleratedOrbit` | — | def | 3625 | propext, Classical.choice, Quot.sound |
| 562 | `CollatzCycleExclusionKernelAudit.acceleratedOrbit_zero` | @[simp] | theorem | 3627 | propext, Classical.choice, Quot.sound |
| 563 | `CollatzCycleExclusionKernelAudit.acceleratedOrbit_succ` | — | theorem | 3629 | propext, Classical.choice, Quot.sound |
| 564 | `CollatzCycleExclusionKernelAudit.descentCheck` | — | def | 3635 | propext, Classical.choice, Quot.sound |
| 565 | `CollatzCycleExclusionKernelAudit.descentCheck_sound` | — | theorem | 3639 | propext, Classical.choice, Quot.sound |
| 566 | `CollatzCycleExclusionKernelAudit.descentListCheck` | — | def | 3644 | propext, Classical.choice, Quot.sound |
| 567 | `CollatzCycleExclusionKernelAudit.descentListCheck_sound` | — | theorem | 3647 | propext, Classical.choice, Quot.sound |
| 568 | `CollatzCycleExclusionKernelAudit.descent_27_least_witness` | — | theorem | 3655 | propext, Classical.choice, Quot.sound |
| 569 | `CollatzCycleExclusionKernelAudit.descent_27_alternate_witness` | — | theorem | 3659 | propext, Classical.choice, Quot.sound |
| 570 | `CollatzCycleExclusionKernelAudit.sampleRows` | — | def | 3665 | Nessuno |
| 571 | `CollatzCycleExclusionKernelAudit.sampleRows_check` | — | theorem | 3667 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
