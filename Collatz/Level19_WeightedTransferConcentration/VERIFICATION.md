# Verification — Level 19 Weighted Transfer and Concentration

## Esito

**Release corretta verificata; obiettivo letterale congiunto `REFUTED #12`.** Il modulo compila senza errori o warning e usa soltanto gli assiomi standard ammessi. La proiezione normalizzata non è presentata come contrazione globale; la contrazione stretta appartiene al fattore supplementare `(1+λ)⁻¹W`. La riduzione globale dei sopravvissuti resta aperta.

## Identità del sorgente

- File: `Collatz/Level19_WeightedTransferConcentration/CollatzWeightedTransfer.lean`.
- Lunghezza: 2980 linee; 128144 byte.
- SHA-256: `e4f73dfe5ee6c60e1c94b4d5ebd1464f5efdd675858007e28983dfc44b6189a7`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 20000` e `maxHeartbeats 1000000` regolano soltanto elaborazione e riduzione ordinaria; nessun controllo del kernel viene saltato.
- Audit lessicale sul codice, esclusi commenti e stringhe: zero occorrenze di `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `axiom`.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:02.09 | 6.911.705.088 |
| Build diretta installata | PASS, zero errori/warning | 0:04.10 | 7.122.055.168 |
| Sorgente esatto + 321 `#print axioms` | PASS, zero errori/warning | 0:04.23 | 7.124.426.752 |
| `lake build Collatz` | PASS, 8726 job, zero errori/warning | 0:06.95 | 7.165.771.776 |
| 41 `#check` sul modulo importato | PASS | 0:02.39 | 6.923.862.016 |

- Baseline: 6.911.705.088 byte.
- Massimo picco osservato: 7.165.771.776 byte, sotto 8,5 GB e 12 GB decimali.
- Massimo scarto rispetto alla baseline: 254.066.688 byte, sotto 3 GB decimali.
- Tutte le build finali sono state eseguite in serie e misurate con `/usr/bin/time -v`.

Comandi principali:

```bash
lean Collatz/Level19_WeightedTransferConcentration/CollatzWeightedTransfer.lean
lake build Collatz
lake env lean Collatz/Level19_WeightedTransferConcentration/checks/KeyStatements.lean
python3 Collatz/Level19_WeightedTransferConcentration/checks/verify_release.py
```

## Copertura matematica

### A — Generatrice e massa [P]

Per ogni `lambda : ℚ` e ogni `k`, `sum_lambda_pow_cycleOdds` dimostra

$$\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{cycleOdds(n,k)}=(1+\lambda)^k.$$

La dimostrazione usa la biezione completa delle due fibre e i conteggi `S`/`S+1` delle controimmagini pari/dispari. Il caso `k=0` è incluso e non serve alcuna positività del peso. Per `k≤K`, `weightedTransfer_iterate_one` dà la massa come `2^(K-k)` volte la stessa somma.

### B — Chernoff e decadimento [P]

`minOddsForGrowth` è il minimo testimone calcolato con `Nat.find`. `rebel_cylinder_count_bound` dimostra, per ogni `λ≥1`,

$$R_k\lambda^{m_k}\le(1+\lambda)^k.$$

Da `3^5<2^8` segue `5k≤8m_k`. I certificati razionali all'ottava potenza danno `rebelDensity_two` e `rebelDensity_threeHalves`:

$$R_k/2^k\le(39/40)^k$$

per ogni `k`, incluso zero. Non si rivendica il tasso ottimo né il caso `λ=1` come stretto. La scrittura senza denominatore 2, `(1+λ)/λ^θ<1` per `λ≥1`, è refutata dalla monotonia elementare.

### C — Rango uno e contrazione [P]

`weightedTransfer_basis_collapse` è generale in `K` e `λ` e non richiede alcun `decide`:

$$W^K\delta_x(r)=2^{-K}\lambda^{cycleOdds(x,K)}.$$

Il primo argomento dimezza il periodo; il secondo usa due biezioni per la formula duale di massa. Ne seguono rango uno, autovettori destri/sinistri e autovalore `((1+λ)/2)^K`. I quattro valori richiesti sono `625/256`, `81/16`, `15625/4096`, `729/64`.

La normalizzazione `2/(1+λ)` produce una proiezione idempotente con righe di probabilità, che fissa il vettore uno e si annulla sul kernel del pairing pesato. Non è una contrazione globale. Per `K>0`, `λ>0` e ogni `μ≠0`, `contractiveTransfer_K_norm_lt` dimostra invece la contrazione stretta in norma sup del fattore supplementare `(1+λ)⁻¹W`.

### D — Ponte affine [P]

Sono integrati la rigidità parola/residuo, l'identità `2^k*x_k=3^S*n+C`, l'equivalenza

$$x_k<n\iff C<(2^k-3^S)n\quad(3^S\le2^k),$$

la forma intera senza sottrazione troncata, i criteri di discesa e i controesempi. La misura globale dei sopravvissuti non viene dedotta e resta aperta. Nessun ponte viene usato per escludere cicli non banali o affermare Collatz.

## Certificati computazionali

Il collasso generale non usa `decide`. Il codice contiene soltanto 10 occorrenze lessicali di `decide`, tutte legate a piccoli testimoni concreti del ponte; non contiene `native_decide`, matrici dense da valutare o grandi certificati interi. Le 128 prove per riga del fallback C non sono state incluse: la dimostrazione generale le ha rese inutili.

## Audit esterni e limiti

- `orbit-python-audit.log`: 94.225 controlli su orbita e conteggi.
- `sparse-api-python-audit.log`: preimmagini, 27.305 valori su basi, 1.270 azioni dense/sparse e 140 masse.
- `A-python-audit.log`: binomiale, 2.730 fibre e 224 casi di massa.
- `rebel-python-audit.log`: threshold, conteggi, Chernoff e tasso 39/40.
- `projection-python-audit.log`: audit esatto per K=k≤6, rango uno e proiezioni.
- `bridge-python-audit.log`: identità affine, rigidità e controesempi.
- `static-audit.json`: PASS su sorgente, assiomi, build, 41 controlli, 8726 job e risorse.
- `checks/SHA256SUMS`: manifest deterministico generato due volte e confrontato byte per byte.

I controlli Python non sostituiscono il kernel. Non viene affermata una prova globale di Collatz, un tasso ottimo, una contrazione della sola proiezione o una misura globale dei sopravvissuti.

## Tabella completa degli assiomi

Le 321 righe seguono l'ordine dei `#print axioms` in `checks/axioms-build.log`. «Nessuno» indica `does not depend on any axioms`; tutte le altre voci sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzWeightedTransfer.acceleratedStep` | def | 9 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzWeightedTransfer.acceleratedOrbit` | def | 13 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzWeightedTransfer.cycleOdds` | def | 16 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzWeightedTransfer.Obs` | abbrev | 21 | propext |
| 5 | `CollatzWeightedTransfer.residue` | def | 24 | propext |
| 6 | `CollatzWeightedTransfer.stepResidue` | def | 28 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzWeightedTransfer.acceleratedOrbit_zero` | theorem | 31 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzWeightedTransfer.acceleratedOrbit_succ` | theorem | 33 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzWeightedTransfer.cycleOdds_zero` | theorem | 37 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzWeightedTransfer.residue_val` | theorem | 39 | propext |
| 11 | `CollatzWeightedTransfer.stepResidue_val` | theorem | 42 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzWeightedTransfer.acceleratedStep_of_even` | lemma | 51 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzWeightedTransfer.acceleratedStep_of_odd` | lemma | 55 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzWeightedTransfer.coprime_three_two_pow_succ` | lemma | 61 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzWeightedTransfer.coprimeMulMod` | def | 68 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzWeightedTransfer.coprimeMulMod_spec` | lemma | 71 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzWeightedTransfer.coprimeMulMod_lt` | lemma | 86 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzWeightedTransfer.coprimeMulMod_unique` | lemma | 90 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzWeightedTransfer.evenPreimage` | def | 97 | propext, Quot.sound |
| 20 | `CollatzWeightedTransfer.oddPreimage` | def | 105 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzWeightedTransfer.evenPreimage_val` | lemma | 110 | propext, Quot.sound |
| 22 | `CollatzWeightedTransfer.evenPreimage_even` | lemma | 113 | propext, Quot.sound |
| 23 | `CollatzWeightedTransfer.acceleratedStep_evenPreimage` | lemma | 119 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzWeightedTransfer.evenPreimage_mod` | lemma | 125 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzWeightedTransfer.oddPreimage_numerator_modEq` | lemma | 131 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzWeightedTransfer.oddPreimage_unique_modEq` | lemma | 149 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzWeightedTransfer.oddPreimage_odd` | lemma | 156 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzWeightedTransfer.oddPreimage_mod` | lemma | 176 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzWeightedTransfer.evenPreimage_ne_oddPreimage` | lemma | 192 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzWeightedTransfer.acceleratedStep_modEq_of_modEq_two_mul` | lemma | 201 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzWeightedTransfer.modEq_two_pow_succ_of_acceleratedStep_modEq` | lemma | 225 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzWeightedTransfer.acceleratedStep_mod_of_modEq` | theorem | 256 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzWeightedTransfer.acceleratedStep_mod_reduce` | theorem | 262 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzWeightedTransfer.preimage_unique_of_even` | lemma | 268 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzWeightedTransfer.preimage_unique_of_odd` | lemma | 281 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzWeightedTransfer.exists_unique_even_preimage` | theorem | 294 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzWeightedTransfer.exists_unique_odd_preimage` | theorem | 302 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzWeightedTransfer.preimage_eq_even_or_odd` | theorem | 310 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzWeightedTransfer.preimage_iff` | theorem | 320 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzWeightedTransfer.residue_modEq` | theorem | 336 | propext |
| 41 | `CollatzWeightedTransfer.eK` | def | 342 | propext, Quot.sound |
| 42 | `CollatzWeightedTransfer.oK` | def | 346 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzWeightedTransfer.eK_val` | theorem | 349 | propext, Quot.sound |
| 44 | `CollatzWeightedTransfer.oK_val` | theorem | 352 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzWeightedTransfer.eK_zero_eq_oK` | theorem | 356 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzWeightedTransfer.eK_succ_even` | theorem | 362 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzWeightedTransfer.oK_succ_odd` | theorem | 376 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzWeightedTransfer.eK_succ_ne_oK` | theorem | 390 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzWeightedTransfer.weightedTransfer` | def | 399 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzWeightedTransfer.ones` | def | 403 | propext, Quot.sound |
| 51 | `CollatzWeightedTransfer.mass` | def | 406 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzWeightedTransfer.ones_apply` | theorem | 408 | propext, Quot.sound |
| 53 | `CollatzWeightedTransfer.weightedTransfer_const` | theorem | 412 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzWeightedTransfer.weightedTransfer_ones` | theorem | 419 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzWeightedTransfer.weightedTransfer_smul` | theorem | 426 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzWeightedTransfer.weightedTransfer_add` | theorem | 433 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzWeightedTransfer.weightedTransfer_zero` | theorem | 439 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzWeightedTransfer.weightedTransfer_sum` | theorem | 445 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzWeightedTransfer.obs_eq_sum_single` | theorem | 456 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzWeightedTransfer.weightedTransfer_eq_sum_single` | theorem | 462 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzWeightedTransfer.weightedTransfer_iterate_ones` | theorem | 473 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzWeightedTransfer.mass_ones` | theorem | 481 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzWeightedTransfer.mass_smul` | theorem | 484 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzWeightedTransfer.mass_weightedTransfer_iterate_ones` | theorem | 491 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzWeightedTransfer.mass_weightedTransfer_iterate_ones_of_le` | theorem | 499 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzWeightedTransfer.weightedMatrix` | def | 510 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzWeightedTransfer.weightedTransfer_eq_mulVec` | theorem | 517 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzWeightedTransfer.weightedMatrix_row_sum` | theorem | 526 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzWeightedTransfer.weightedTransfer_basis` | theorem | 534 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzWeightedTransfer.oddPreimage_one_zero` | lemma | 544 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzWeightedTransfer.eK_not_output_identity` | theorem | 552 | propext, Quot.sound |
| 72 | `CollatzWeightedTransfer.oK_not_output_identity` | theorem | 560 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzWeightedTransfer.acceleratedOrbit_succ_apply` | theorem | 569 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzWeightedTransfer.acceleratedOrbit_one` | theorem | 573 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzWeightedTransfer.acceleratedOrbit_add` | theorem | 578 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzWeightedTransfer.cycleOdds_succ` | theorem | 583 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzWeightedTransfer.cycleOdds_succ_of_even` | theorem | 587 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzWeightedTransfer.cycleOdds_succ_of_odd` | theorem | 592 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzWeightedTransfer.cycleOdds_add` | theorem | 598 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzWeightedTransfer.cycleOdds_succ_apply` | theorem | 615 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzWeightedTransfer.parityPreimagePair` | def | 637 | Nessuno |
| 82 | `CollatzWeightedTransfer.parityPreimagePair_bijective` | theorem | 640 | propext |
| 83 | `CollatzWeightedTransfer.stepResidue_evenPreimage` | lemma | 663 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzWeightedTransfer.stepResidue_oddPreimage` | lemma | 668 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzWeightedTransfer.cycleOdds_eq_of_modEq` | theorem | 674 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzWeightedTransfer.cycleOdds_evenPreimage` | theorem | 689 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzWeightedTransfer.cycleOdds_oddPreimage` | theorem | 697 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzWeightedTransfer.sum_cycleOdds_pow_succ` | theorem | 706 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzWeightedTransfer.sum_cycleOdds_pow` | theorem | 741 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzWeightedTransfer.sum_cycleOdds_pow_zero` | theorem | 750 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzWeightedTransfer.mass_weightedTransfer_iterate_ones_eq_sum` | theorem | 756 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzWeightedTransfer.growthWitness` | theorem | 769 | propext, Quot.sound |
| 93 | `CollatzWeightedTransfer.minOddsForGrowth` | def | 773 | propext, Quot.sound |
| 94 | `CollatzWeightedTransfer.minOddsForGrowth_spec` | lemma | 776 | propext, Quot.sound |
| 95 | `CollatzWeightedTransfer.minOddsForGrowth_le` | lemma | 780 | propext, Quot.sound |
| 96 | `CollatzWeightedTransfer.minOddsForGrowth_eq` | lemma | 784 | propext, Quot.sound |
| 97 | `CollatzWeightedTransfer.minOddsForGrowth_zero` | lemma | 789 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzWeightedTransfer.rebelResidues` | def | 793 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzWeightedTransfer.rebelCount` | def | 796 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzWeightedTransfer.rebelCount_zero` | lemma | 799 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzWeightedTransfer.five_mul_le_eight_of_growth` | lemma | 810 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzWeightedTransfer.five_mul_le_eight_minOdds` | lemma | 827 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzWeightedTransfer.rebelCount_chernoff` | theorem | 832 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzWeightedTransfer.chernoff_eighth` | lemma | 855 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzWeightedTransfer.density_le_of_eighth` | lemma | 867 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzWeightedTransfer.rebelDensity_le_of_certificate` | theorem | 890 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzWeightedTransfer.rebelDensity_two_le` | theorem | 904 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzWeightedTransfer.rebelDensity_threeHalves_le` | theorem | 912 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzWeightedTransfer.lambda_one_no_small_certificate` | lemma | 920 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzWeightedTransfer.rebelDensity_le_one` | theorem | 930 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzWeightedTransfer.RebelCount` | def | 951 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzWeightedTransfer.RebelCount_zero` | theorem | 954 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzWeightedTransfer.RebelCount_chernoff` | theorem | 958 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzWeightedTransfer.rebelDensity_two` | theorem | 964 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzWeightedTransfer.rebelDensity_threeHalves` | theorem | 970 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzWeightedTransfer.rebelDensity_one` | theorem | 976 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzWeightedTransfer.constantOne` | def | 988 | propext, Quot.sound |
| 118 | `CollatzWeightedTransfer.probabilityProjection` | def | 991 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzWeightedTransfer.probabilityProjection_constantOne` | lemma | 994 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzWeightedTransfer.probabilityProjection_idempotent` | lemma | 1001 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzWeightedTransfer.probabilityProjection_eq_zero_of_weighted_sum_eq_zero` | lemma | 1008 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzWeightedTransfer.normalizedFactor` | def | 1016 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzWeightedTransfer.normalizedFactor_pos` | lemma | 1018 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzWeightedTransfer.normalizedFactor_lt_one_iff` | lemma | 1022 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzWeightedTransfer.one_lt_normalizedFactor_iff` | lemma | 1032 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzWeightedTransfer.normalizedFactor_one` | lemma | 1042 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzWeightedTransfer.normalizedFactor_three_halves` | lemma | 1045 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzWeightedTransfer.normalizedFactor_two` | lemma | 1048 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzWeightedTransfer.chernoff_integer_certificates` | lemma | 1052 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzWeightedTransfer.chernoff_rate_two_certificate` | lemma | 1060 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzWeightedTransfer.chernoff_rate_threeHalves_certificate` | lemma | 1064 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzWeightedTransfer.cycleCorrection` | def | 1076 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzWeightedTransfer.cycleCorrection_zero` | theorem | 1082 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzWeightedTransfer.cycleCorrection_succ_of_even` | theorem | 1084 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzWeightedTransfer.cycleCorrection_succ_of_odd` | theorem | 1089 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzWeightedTransfer.two_mul_acceleratedStep_of_even` | theorem | 1095 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzWeightedTransfer.two_mul_acceleratedStep_of_odd` | theorem | 1102 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzWeightedTransfer.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 1113 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzWeightedTransfer.cycleOdds_le` | theorem | 1143 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzWeightedTransfer.cycleOdds_monotone` | theorem | 1154 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzWeightedTransfer.cycleCorrection_eq_zero_of_cycleOdds_eq_zero` | theorem | 1163 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzWeightedTransfer.cycleCorrection_pos_of_cycleOdds_pos` | theorem | 1177 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzWeightedTransfer.cycleCorrection_pos_iff_cycleOdds_pos` | theorem | 1192 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzWeightedTransfer.correctionSummand` | def | 1204 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzWeightedTransfer.correctionSummand_add_one` | theorem | 1210 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzWeightedTransfer.cycleCorrection_eq_sum` | theorem | 1223 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzWeightedTransfer.cycleCorrection_scaled_bound` | theorem | 1262 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzWeightedTransfer.cycleCorrection_add_two_pow_bound` | theorem | 1292 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzWeightedTransfer.cycleCorrection_bound` | theorem | 1311 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzWeightedTransfer.OddSuffix` | def | 1329 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzWeightedTransfer.cycleOdds_eq_zero_of_all_even` | theorem | 1334 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzWeightedTransfer.cycleCorrection_scaled_bound_eq_of_oddSuffix` | theorem | 1345 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzWeightedTransfer.cycleCorrection_add_two_pow_eq_of_oddSuffix` | theorem | 1380 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzWeightedTransfer.cycleCorrection_bound_eq_of_oddSuffix` | theorem | 1400 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzWeightedTransfer.parityBit` | def | 1437 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzWeightedTransfer.parityVector` | def | 1440 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzWeightedTransfer.parityWord` | def | 1443 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzWeightedTransfer.parityVector_zero` | theorem | 1447 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzWeightedTransfer.parityWord_zero` | theorem | 1449 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzWeightedTransfer.parityWord_length` | theorem | 1452 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzWeightedTransfer.parityVector_succ` | theorem | 1455 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzWeightedTransfer.parityVector_succ'` | theorem | 1459 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzWeightedTransfer.parityBit_of_odd` | theorem | 1463 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzWeightedTransfer.parityBit_of_even` | theorem | 1466 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzWeightedTransfer.parityBit_eq_true` | theorem | 1470 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzWeightedTransfer.parityBit_eq_false` | theorem | 1473 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzWeightedTransfer.parityBit_eq_decide_mod` | theorem | 1476 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzWeightedTransfer.parityWord_succ` | theorem | 1480 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzWeightedTransfer.parityWord_succ_cons` | theorem | 1486 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzWeightedTransfer.parityWord_get` | theorem | 1490 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzWeightedTransfer.parityWord_eq_iff` | theorem | 1496 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzWeightedTransfer.parityWord_add` | theorem | 1504 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzWeightedTransfer.cycleOdds_eq_count_true` | theorem | 1516 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzWeightedTransfer.cycleOdds_add_count_false` | theorem | 1528 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzWeightedTransfer.count_false_parityWord` | theorem | 1535 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzWeightedTransfer.cycleOdds_pos_iff` | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzWeightedTransfer.true_mem_parityWord_iff` | theorem | 1566 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzWeightedTransfer.cycleOdds_eq_zero_iff` | theorem | 1571 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzWeightedTransfer.acceleratedStep_pos` | theorem | 1586 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzWeightedTransfer.acceleratedOrbit_pos` | theorem | 1596 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzWeightedTransfer.acceleratedOrbit_add_eq_of_cycle` | theorem | 1605 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzWeightedTransfer.acceleratedOrbit_add_mul_of_cycle` | theorem | 1611 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzWeightedTransfer.acceleratedStep_zero` | theorem | 1620 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzWeightedTransfer.acceleratedStep_one` | theorem | 1623 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzWeightedTransfer.acceleratedStep_two` | theorem | 1626 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzWeightedTransfer.wordNext` | def | 1645 | propext |
| 187 | `CollatzWeightedTransfer.wordData` | def | 1649 | propext |
| 188 | `CollatzWeightedTransfer.wordOdds` | def | 1652 | Nessuno |
| 189 | `CollatzWeightedTransfer.wordCorrection` | def | 1655 | propext |
| 190 | `CollatzWeightedTransfer.wordData_nil` | theorem | 1657 | propext |
| 191 | `CollatzWeightedTransfer.wordOdds_nil` | theorem | 1659 | Nessuno |
| 192 | `CollatzWeightedTransfer.wordCorrection_nil` | theorem | 1661 | propext |
| 193 | `CollatzWeightedTransfer.wordData_snoc` | theorem | 1663 | propext, Quot.sound |
| 194 | `CollatzWeightedTransfer.foldl_wordNext_fst` | theorem | 1668 | propext, Quot.sound |
| 195 | `CollatzWeightedTransfer.wordData_time` | theorem | 1677 | propext, Quot.sound |
| 196 | `CollatzWeightedTransfer.wordOdds_snoc` | theorem | 1682 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzWeightedTransfer.wordCorrection_snoc` | theorem | 1686 | propext, Quot.sound |
| 198 | `CollatzWeightedTransfer.cycleOdds_eq_wordOdds` | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzWeightedTransfer.cycleCorrection_eq_wordCorrection` | theorem | 1697 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzWeightedTransfer.cycleOdds_eq_of_parityWord_eq` | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzWeightedTransfer.cycleCorrection_eq_of_parityWord_eq` | theorem | 1720 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzWeightedTransfer.cycleOdds_and_cycleCorrection_eq_of_parityWord_eq` | theorem | 1726 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzWeightedTransfer.parityWord_eq_of_modEq` | theorem | 1746 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzWeightedTransfer.modEq_of_parityWord_eq` | theorem | 1764 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzWeightedTransfer.parity_word_fixes_residue_mod_pow2` | theorem | 1784 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzWeightedTransfer.parityWord_eq_iff_mod` | theorem | 1789 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzWeightedTransfer.non_descent_class_uniqueness` | theorem | 1794 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzWeightedTransfer.two_pow_dvd_three_pow_mul_add_correction` | theorem | 1802 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzWeightedTransfer.affine_data_eq_of_parityWord_eq` | theorem | 1807 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzWeightedTransfer.non_descent_class_uniqueness_and_dvd` | theorem | 1814 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzWeightedTransfer.BridgeNonincreasing` | def | 1840 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzWeightedTransfer.BridgePairwiseNonincreasing` | def | 1844 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzWeightedTransfer.bridge_nonincreasing_of_pairwise` | theorem | 1848 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzWeightedTransfer.BridgeNonDescent` | def | 1866 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzWeightedTransfer.BridgeRebel` | def | 1870 | propext |
| 216 | `CollatzWeightedTransfer.BridgeRebelResidue` | def | 1873 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzWeightedTransfer.bridgeResidue` | def | 1877 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzWeightedTransfer.bridge_affine_tsub_mul_le` | theorem | 1882 | propext |
| 219 | `CollatzWeightedTransfer.bridge_affine_lt_iff` | theorem | 1890 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzWeightedTransfer.bridge_affine_le_iff` | theorem | 1905 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzWeightedTransfer.bridge_affine_upper_tsub` | theorem | 1910 | propext, Quot.sound |
| 222 | `CollatzWeightedTransfer.bridge_affine_int_lt_iff` | theorem | 1920 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzWeightedTransfer.bridge_endpoint_lt_iff_correction_lt_int` | theorem | 1942 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzWeightedTransfer.bridge_endpoint_lt_iff_correction_lt` | theorem | 1953 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzWeightedTransfer.bridge_correction_le_of_nonincreasing` | theorem | 1961 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzWeightedTransfer.bridge_correction_lower_bound` | theorem | 1970 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzWeightedTransfer.bridge_correction_lower_bound_of_nonDescent` | theorem | 1981 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzWeightedTransfer.bridge_descent_at_end_of_correction_lt` | theorem | 1992 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzWeightedTransfer.bridge_exists_descent_of_correction_lt` | theorem | 1999 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzWeightedTransfer.bridge_not_nonDescent_of_correction_lt` | theorem | 2011 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzWeightedTransfer.bridge_not_rebel_of_positive_gap` | theorem | 2020 | propext |
| 232 | `CollatzWeightedTransfer.bridge_not_rebel_of_nonincreasing` | theorem | 2027 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzWeightedTransfer.bridge_not_rebel_of_pairwise_nonincreasing` | theorem | 2051 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzWeightedTransfer.bridge_not_rebel_of_nonincreasing_three` | theorem | 2058 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzWeightedTransfer.bridge_rebel_zero` | theorem | 2064 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzWeightedTransfer.bridge_nonincreasing_zero` | theorem | 2068 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzWeightedTransfer.bridge_parity_data_residue` | theorem | 2074 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzWeightedTransfer.bridge_rebel_residue_iff` | theorem | 2084 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzWeightedTransfer.bridge_mem_rebel_residue_iff` | theorem | 2091 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzWeightedTransfer.bridge_descent_at_end_of_residue_correction_lt` | theorem | 2102 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzWeightedTransfer.bridge_overstrong_rebel_reading_refuted` | theorem | 2119 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzWeightedTransfer.bridge_overstrong_pairwise_rebel_reading_refuted` | theorem | 2139 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzWeightedTransfer.bridge_nonstrict_bound_not_sufficient` | theorem | 2160 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzWeightedTransfer.bridge_small_correction_alone_not_sufficient` | theorem | 2170 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzWeightedTransfer.PeriodicMod` | def | 2189 | propext |
| 246 | `CollatzWeightedTransfer.periodicMod_self` | theorem | 2193 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzWeightedTransfer.periodicMod_weightedTransfer` | theorem | 2199 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzWeightedTransfer.periodicMod_weightedTransfer_iterate` | theorem | 2234 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzWeightedTransfer.weightedTransfer_iterate_rows_eq` | theorem | 2253 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzWeightedTransfer.pathWeight` | def | 2263 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzWeightedTransfer.pathWeight_of_residue` | theorem | 2268 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzWeightedTransfer.sum_pathWeight_eq_transfer` | theorem | 2296 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzWeightedTransfer.residueLiftEquiv` | def | 2334 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzWeightedTransfer.residueLiftEquiv_symm_snd` | theorem | 2338 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzWeightedTransfer.residue_residueLiftEquiv_apply` | theorem | 2343 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzWeightedTransfer.sum_pathWeight_eq_next` | theorem | 2351 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzWeightedTransfer.mass_weightedTransfer_iterate_eq_sum` | theorem | 2382 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzWeightedTransfer.weightedTransfer_basis_collapse` | theorem | 2399 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzWeightedTransfer.oddWeight` | def | 2457 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzWeightedTransfer.weightedRankOneMatrix` | def | 2461 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzWeightedTransfer.normalizedTransfer` | def | 2466 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzWeightedTransfer.normalizedMatrix` | def | 2470 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzWeightedTransfer.weightedPairing` | def | 2475 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzWeightedTransfer.weightedProjectionMatrix` | def | 2479 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzWeightedTransfer.weightedTransfer_iterate_matrix` | theorem | 2485 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzWeightedTransfer.weightedMatrix_smul_pow` | theorem | 2499 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzWeightedTransfer.weightedMatrix_pow_of_basis_collapse` | theorem | 2509 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzWeightedTransfer.weightedMatrix_power_rankOne` | theorem | 2523 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzWeightedTransfer.weightedTransfer_apply_of_matrix_pow` | theorem | 2528 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzWeightedTransfer.normalizedTransfer_eq_mulVec` | theorem | 2542 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzWeightedTransfer.normalizedTransfer_iterate_matrix` | theorem | 2548 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzWeightedTransfer.normalizedMatrix_pow_of_basis_collapse` | theorem | 2563 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzWeightedTransfer.normalizedTransfer_K_apply_of_basis_collapse` | theorem | 2577 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzWeightedTransfer.normalizedMatrix_power_projection` | theorem | 2586 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzWeightedTransfer.normalizedTransfer_K_projection` | theorem | 2591 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzWeightedTransfer.weightedPairing_ones` | theorem | 2599 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzWeightedTransfer.weightedProjectionMatrix_mulVec` | theorem | 2605 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzWeightedTransfer.weightedProjectionMatrix_mulVec_ones` | theorem | 2615 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzWeightedTransfer.weightedProjectionMatrix_idempotent_action` | theorem | 2623 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzWeightedTransfer.weightedProjectionMatrix_row_sum` | theorem | 2644 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzWeightedTransfer.weightedProjectionMatrix_entry_nonneg` | theorem | 2652 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzWeightedTransfer.weightedProjectionMatrix_one_entry` | theorem | 2658 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzWeightedTransfer.weightedMatrix_pow_mulVec_ones` | theorem | 2664 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzWeightedTransfer.oddWeight_vecMul_weightedMatrix_pow` | theorem | 2676 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzWeightedTransfer.weightedMatrix_power_eigen_ones` | theorem | 2689 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzWeightedTransfer.oddWeight_vecMul_weightedMatrix_power` | theorem | 2695 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzWeightedTransfer.weightedProjectionMatrix_mulVec_zero_of_pairing_zero` | theorem | 2703 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzWeightedTransfer.normalizedTransfer_K_eq_zero_of_pairing_zero` | theorem | 2710 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzWeightedTransfer.normalizedTransfer_K_zero` | theorem | 2720 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzWeightedTransfer.normalizedTransfer_ones` | theorem | 2727 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzWeightedTransfer.normalizedTransfer_one_operator` | theorem | 2735 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzWeightedTransfer.weightedPairing_one` | theorem | 2740 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzWeightedTransfer.weightedTransfer_K_one_eq_zero_of_mass_zero` | theorem | 2746 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzWeightedTransfer.normalization_factor_pos_lt_one` | theorem | 2758 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzWeightedTransfer.normalization_factor_gt_one` | theorem | 2765 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzWeightedTransfer.normalization_factor_one` | theorem | 2770 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzWeightedTransfer.normalization_factor_threeHalves` | theorem | 2773 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzWeightedTransfer.normalization_factor_two` | theorem | 2777 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzWeightedTransfer.weightedMatrix_pow_mulVec_ones_general` | theorem | 2792 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzWeightedTransfer.oddWeight_vecMul_weightedMatrix_pow_general` | theorem | 2798 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzWeightedTransfer.normalizedTransfer_K_ones` | theorem | 2805 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzWeightedTransfer.weightedMatrix_four_threeHalves_eigen` | theorem | 2811 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzWeightedTransfer.weightedMatrix_four_two_eigen` | theorem | 2817 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzWeightedTransfer.weightedMatrix_six_threeHalves_eigen` | theorem | 2823 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzWeightedTransfer.weightedMatrix_six_two_eigen` | theorem | 2829 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzWeightedTransfer.normalizedTransfer_four_threeHalves_projection` | theorem | 2835 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzWeightedTransfer.normalizedTransfer_four_two_projection` | theorem | 2840 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzWeightedTransfer.normalizedTransfer_six_threeHalves_projection` | theorem | 2845 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzWeightedTransfer.normalizedTransfer_six_two_projection` | theorem | 2850 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzWeightedTransfer.contractiveTransfer` | def | 2856 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzWeightedTransfer.contractiveMatrix` | def | 2860 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzWeightedTransfer.contractiveTransfer_eq_one_div_smul` | theorem | 2864 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzWeightedTransfer.contractiveTransfer_eq_mulVec` | theorem | 2871 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzWeightedTransfer.contractiveTransfer_iterate_matrix` | theorem | 2877 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzWeightedTransfer.contractiveMatrix_power_projection` | theorem | 2890 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzWeightedTransfer.contractiveTransfer_K_projection` | theorem | 2895 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzWeightedTransfer.weightedProjectionMatrix_mulVec_norm_le` | theorem | 2903 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzWeightedTransfer.contractiveTransfer_K_norm_lt` | theorem | 2935 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzWeightedTransfer.weightedTransfer_iterate_one` | theorem | 2963 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzWeightedTransfer.sum_lambda_pow_cycleOdds` | theorem | 2970 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzWeightedTransfer.rebel_cylinder_count_bound` | theorem | 2975 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
