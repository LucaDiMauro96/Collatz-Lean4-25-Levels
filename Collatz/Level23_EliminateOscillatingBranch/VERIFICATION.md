# Verification — Level 23 Eliminate Oscillating Branch

## Esito: `PROVED #11`; FSNT e NoCompWindow OPEN

Il modulo installato dimostra la formula di Eulero, i bound geometrici, il congelamento sulle code pari, la riduzione oscillante, i certificati finiti e il lifting ciclotomico. La chiusura di Collatz resta condizionata alle due premesse esplicite; non viene dimostrata né assunta alcuna frontiera.

## Identità del sorgente

- File: `Collatz/Level23_EliminateOscillatingBranch/CollatzEliminateOscillating.lean`.
- Lunghezza: 3108 linee; 132108 byte.
- SHA-256: `b6da40eb744a344f7e4c3ac5abca8ed4a8a072f19620dade9e18bb6d26900215`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- Tutti i predicati `Prop` sono `abbrev`; nessun `def` proposizionale o commento doc isolato.
- Zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `axiom`, `λ`, `Fin.univ`, `Finset.univ` nel codice, esclusi commenti e stringhe.
- `work/assemble.py --check CollatzEliminateOscillating.lean` conferma rigenerazione byte-identica e hash sigillato del sorgente Level 22.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:02.10 | 6.908.932.096 |
| Build diretta installata | PASS, zero errori/warning | 0:57.35 | 11.373.711.360 |
| `lake env lean` sul file Level 23 | PASS, zero errori/warning | 0:57.05 | 11.574.628.352 |
| `lake build Collatz` | PASS, 8730 job, zero errori/warning | 1:00.88 | 10.962.788.352 |
| Sorgente esatto + 450 `#print axioms` | PASS, zero errori/warning | 0:56.44 | 11.177.881.600 |
| 50 `#check` sul modulo importato | PASS | 0:02.43 | 6.917.513.216 |

- Baseline: 6.908.932.096 byte.
- Massimo picco finale: 11.574.628.352 byte, sotto 13 GB decimali.
- Massimo scarto dalla baseline: 4.665.696.256 byte.
- Tutte le build finali sono state eseguite in serie; quelle dirette hanno un monitor con soglia 13 GB.

Comandi principali:

```bash
lake env lean Collatz/Level23_EliminateOscillatingBranch/CollatzEliminateOscillating.lean
lake build Collatz
lake env lean Collatz/Level23_EliminateOscillatingBranch/checks/KeyStatements.lean
python3 Collatz/Level23_EliminateOscillatingBranch/checks/verify_release.py
```

## Copertura matematica

### Formula di Eulero [P]

`weightedOddSum` contiene, per ogni $j<k$ dispari, il termine $3^{S_k-1-S_j}2^j$. L'invariante $S_j<S_k$ giustifica la triplicazione dei termini nell'induzione, senza errori da sottrazione naturale. Il cap cross-moltiplicato usa $S_k\le k$ per riscrivere $2^{k-S_k}2^{S_k}=2^k$. Il bound da ultimo passo dispari e i congelamenti di odd count/correction hanno ricorrenze separate per input pari e dispari.

### Code pari [P]

Dopo $m$ passi pari, $S$ e $C$ restano congelati e

$$2^{k+m}T^{k+m}(n)=3^{S_k}n+C_k.$$

Il numeratore non viene moltiplicato per $2^m$. Per un minimale, la non-discesa esclude $3^{S_k}n+C_k<2^{k+m}n$; il caso $k+m=0$ è banale. La forma letterale richiesta è quindi dimostrata senza alterazioni.

### Riduzione oscillante [C sulle frontiere]

`NoCompensatedDropWindow` fornisce la disuguaglianza stretta di discesa, mentre il ramo compensato contiene il lower bound opposto. La soglia $n\ge4097$ viene dal Level 22. Ne segue ONC e poi la chiusura condizionata. Le premesse non vengono abitate o eliminate.

### Certificati finiti [P, domini limitati]

Per $3\le n\le4096$, il tempo $k\le150$ con orbita 1 dà una discesa; da $n>0$ segue il gap $3^{S_k}<2^k$ e la forma sottrattiva esatta. La prova riutilizza i 16 blocchi fuel e non rimuove limiti o premesse.

Per ogni parola non ribelle, `nonCompensationCritical` è $C/g+1$ e il lemma `Nat.div_lt_iff_lt_mul` dimostra che è la soglia minima. `boolWords` è completa per lunghezza; il fold di coppia calcola in una traversata i massimi non ribelli. Il massimo all-word 527345 non viene confuso con il massimo non ribelle 65888.

### Motore ciclotomico [P]

La fattorizzazione $(1-A)(A+1)=1-A^2$ e la parità di $A+1$ danno il lifting da $2^k$ a $2^{k+1}$. `pow_mul` è usato con $2e=e\cdot2$ per ottenere $(a^e)^2$. La famiglia è provata solo per $k\ge3$; $k=2$ è un controesempio esplicito.

## Audit esterni e limiti

- `audit_direction_a.py`: 2.665 identità pesate, 25.431 invarianti, 13.137 aggiornamenti, 1.138 congelamenti.
- `audit_even_tail.py`: 2.376 casi base e 626 code pari, con fixture distinte per base/scalato e endpoint/non scalato.
- `audit_no_comp_window.py`: 4.815 identità affini, 3.321 equivalenze di discesa e 1.518 lower bound.
- `audit_cyclotomic_words.py`: 218 lifting generici, 8191 parole e 16.382 estensioni snoc.
- `work/audit_arithmetic.py`: 8.385 identità affini e somme pesate, 4.102 bound last-step, 263.343 controlli critici e 22 identità ciclotomiche.
- `audit_finite_certificate.py` del Level 22: tutti i 4096 tempi verificati due volte, massimo 150 unico a 3711.
- `checks/11-model.md` e `checks/independent-installed-release.json`: audit indipendente m8 sul prefisso sigillato e sulle 67 nuove dichiarazioni, `PASS_NO_GAP_FOUND_IN_REVIEWED_SCOPE`, rieseguito byte-identico dal coordinatore.
- I controlli Python non sostituiscono il kernel. Non sono state usate fonti bibliografiche esterne e non è stata effettuata una revisione umana indipendente.
- `level22-sealed-sources-verify.log`: 88/88 voci non-Lake del manifest Level 22 coincidono. `lakefile.toml` differisce intenzionalmente per il nuovo root.

La prima tabella E includeva tutte le parole: è stata corretta con filtro non ribelle, prova esplicita del caso `w∈[]` e fold congiunto. Questo ha ridotto il picco del preview da 12.744 GB a 11.139 GB. La versione finale non usa `native_decide`.

## Tabella completa degli assiomi

Le 450 righe seguono l'ordine delle dichiarazioni nel sorgente e i rapporti reali in `checks/axioms-build.log`. Ogni dipendenza è un sottoinsieme di `propext`, `Classical.choice`, `Quot.sound`; sei dichiarazioni non richiedono assiomi e sono indicate con `—`. Nessun report contiene `sorryAx`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzEliminateOscillating.acceleratedStep` | def | 19 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzEliminateOscillating.acceleratedOrbit` | def | 23 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzEliminateOscillating.parityBit` | def | 26 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzEliminateOscillating.parityVector` | def | 29 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzEliminateOscillating.parityWord` | def | 32 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzEliminateOscillating.cycleOdds` | def | 36 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzEliminateOscillating.cycleCorrection` | def | 41 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzEliminateOscillating.acceleratedOrbit_zero` | theorem | 47 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzEliminateOscillating.cycleOdds_zero` | theorem | 48 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzEliminateOscillating.cycleCorrection_zero` | theorem | 49 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzEliminateOscillating.parityWord_zero` | theorem | 51 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzEliminateOscillating.parityWord_length` | theorem | 54 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzEliminateOscillating.acceleratedOrbit_succ` | theorem | 57 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzEliminateOscillating.parityWord_succ` | theorem | 62 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzEliminateOscillating.parityBit_of_odd` | theorem | 67 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzEliminateOscillating.parityBit_of_even` | theorem | 70 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzEliminateOscillating.cycleOdds_eq_count_true` | theorem | 75 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzEliminateOscillating.wordNext` | def | 88 | propext |
| 19 | `CollatzEliminateOscillating.wordData` | def | 92 | propext |
| 20 | `CollatzEliminateOscillating.wordOdds` | def | 95 | — |
| 21 | `CollatzEliminateOscillating.wordCorrection` | def | 98 | propext |
| 22 | `CollatzEliminateOscillating.wordData_nil` | theorem | 100 | propext |
| 23 | `CollatzEliminateOscillating.wordOdds_nil` | theorem | 101 | — |
| 24 | `CollatzEliminateOscillating.wordCorrection_nil` | theorem | 102 | propext |
| 25 | `CollatzEliminateOscillating.wordData_snoc` | theorem | 104 | propext, Quot.sound |
| 26 | `CollatzEliminateOscillating.foldl_wordNext_fst` | theorem | 109 | propext, Quot.sound |
| 27 | `CollatzEliminateOscillating.wordData_time` | theorem | 118 | propext, Quot.sound |
| 28 | `CollatzEliminateOscillating.wordOdds_snoc` | theorem | 123 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzEliminateOscillating.wordCorrection_snoc` | theorem | 127 | propext, Quot.sound |
| 30 | `CollatzEliminateOscillating.cycleCorrection_eq_wordCorrection` | theorem | 133 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzEliminateOscillating.two_mul_acceleratedStep_of_even` | theorem | 151 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzEliminateOscillating.two_mul_acceleratedStep_of_odd` | theorem | 158 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzEliminateOscillating.affine_identity` | theorem | 169 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzEliminateOscillating.IsMinimalCounterexample` | abbrev | 199 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzEliminateOscillating.two_le_size_of_three_le` | theorem | 205 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzEliminateOscillating.size_bounds` | theorem | 211 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzEliminateOscillating.size_lt_two_pow` | theorem | 217 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzEliminateOscillating.gaussClass` | def | 226 | propext, Quot.sound |
| 39 | `CollatzEliminateOscillating.gaussCanonicalResidue` | def | 231 | propext, Quot.sound |
| 40 | `CollatzEliminateOscillating.three_pow_coprime_two_pow` | theorem | 234 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzEliminateOscillating.three_pow_mul_gcdA` | theorem | 239 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzEliminateOscillating.gaussCanonicalResidue_lt` | theorem | 248 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzEliminateOscillating.gaussCanonicalResidue_eq_emod` | theorem | 255 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzEliminateOscillating.gaussCanonicalResidue_modEq` | theorem | 265 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzEliminateOscillating.gaussCanonicalResidue_nil` | theorem | 282 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzEliminateOscillating.eq_gaussCanonicalResidue_of_modEq` | theorem | 288 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzEliminateOscillating.eq_gaussCanonicalResidue_of_affine` | theorem | 304 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzEliminateOscillating.gaussCanonicalResidue_parityWord` | theorem | 314 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzEliminateOscillating.gaussCanonicalResidue_mem_size_shell` | theorem | 324 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzEliminateOscillating.gaussCanonicalResidue_high_bits` | theorem | 333 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzEliminateOscillating.minimalCounterexample_gauss_shell_and_high_bits` | theorem | 342 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzEliminateOscillating.cycleOdds_le` | theorem | 367 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzEliminateOscillating.cycleOdds_monotone` | theorem | 375 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzEliminateOscillating.two_mul_acceleratedStep` | theorem | 380 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzEliminateOscillating.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 392 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzEliminateOscillating.correctionCap_odd` | theorem | 398 | propext, Quot.sound |
| 57 | `CollatzEliminateOscillating.cycleCorrection_le` | theorem | 410 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzEliminateOscillating.cycleCorrection_bound` | theorem | 427 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzEliminateOscillating.affine_tsub_mul_le` | theorem | 434 | propext |
| 60 | `CollatzEliminateOscillating.affine_endpoint_lt_iff_add` | theorem | 441 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzEliminateOscillating.orbit_lt_iff_correction_add_three_pow_mul_lt` | theorem | 456 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzEliminateOscillating.affine_endpoint_lt_iff_tsub` | theorem | 463 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzEliminateOscillating.orbit_lt_iff_correction_lt_of_three_pow_lt` | theorem | 480 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzEliminateOscillating.orbit_lt_iff_correction_lt` | theorem | 487 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzEliminateOscillating.minimal_counterexample_correction_lower_bound` | theorem | 495 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzEliminateOscillating.size_eq_lower_bound` | theorem | 508 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzEliminateOscillating.minimal_counterexample_shell_gap_le_cap` | theorem | 513 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzEliminateOscillating.minimal_counterexample_not_cap_lt_shell_gap` | theorem | 527 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzEliminateOscillating.minimal_counterexample_not_cap_lt_own_shell_gap` | theorem | 535 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzEliminateOscillating.cycleOdds_eventually_constant_of_bounded` | theorem | 561 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzEliminateOscillating.cycleCorrection_eventually_constant_of_bounded` | theorem | 568 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzEliminateOscillating.affine_numerator_eventually_constant_of_bounded` | theorem | 593 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzEliminateOscillating.bounded_odds_forces_descent` | theorem | 606 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzEliminateOscillating.minimal_counterexample_no_bounded_odds_descent` | theorem | 613 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzEliminateOscillating.minimal_counterexample_not_exists_bounded_odds_descent` | theorem | 621 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzEliminateOscillating.exists_descent_of_bounded_cycleOdds` | theorem | 631 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzEliminateOscillating.tendsto_cycleOdds_of_no_descent` | theorem | 656 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzEliminateOscillating.tendsto_cycleOdds_minimalCounterexample` | theorem | 671 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzEliminateOscillating.IsRebelWord` | abbrev | 696 | propext |
| 80 | `CollatzEliminateOscillating.realizedParityWords` | def | 703 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzEliminateOscillating.gaussRebelWordSet` | def | 707 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzEliminateOscillating.gaussRebelWordCount` | def | 715 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzEliminateOscillating.rebelShellResidues` | def | 719 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzEliminateOscillating.gaussRebelWordNatCount` | def | 724 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzEliminateOscillating.mem_rebelShellResidues` | theorem | 728 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzEliminateOscillating.rebelShellResidues_card_eq_natCount` | theorem | 735 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzEliminateOscillating.two_pow_shell_eq` | theorem | 742 | propext, Quot.sound |
| 88 | `CollatzEliminateOscillating.mem_rebelShellResidues_lt_two_pow` | theorem | 750 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzEliminateOscillating.gaussRebelWordSet_zero_left` | theorem | 758 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzEliminateOscillating.gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss` | theorem | 771 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzEliminateOscillating.gaussRebelWordCount_eq_natCount_of_gauss` | theorem | 818 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzEliminateOscillating.gaussRebelWordCount_eq_natCount` | theorem | 828 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_1` | theorem | 843 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_2` | theorem | 847 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_2` | theorem | 849 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_3` | theorem | 853 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_3` | theorem | 855 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_3` | theorem | 857 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_4` | theorem | 861 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_4` | theorem | 863 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_4` | theorem | 865 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_4` | theorem | 867 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_5` | theorem | 871 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_5` | theorem | 873 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_5` | theorem | 875 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_5` | theorem | 877 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_5` | theorem | 879 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_6` | theorem | 883 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_6` | theorem | 885 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_6` | theorem | 887 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_6` | theorem | 889 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_6` | theorem | 891 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzEliminateOscillating.gaussRebelWordNatCount_6_6` | theorem | 893 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_7` | theorem | 897 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_7` | theorem | 899 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_7` | theorem | 901 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_7` | theorem | 903 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_7` | theorem | 905 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzEliminateOscillating.gaussRebelWordNatCount_6_7` | theorem | 907 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzEliminateOscillating.gaussRebelWordNatCount_7_7` | theorem | 909 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_8` | theorem | 913 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_8` | theorem | 915 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_8` | theorem | 917 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_8` | theorem | 919 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_8` | theorem | 921 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzEliminateOscillating.gaussRebelWordNatCount_6_8` | theorem | 923 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzEliminateOscillating.gaussRebelWordNatCount_7_8` | theorem | 925 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzEliminateOscillating.gaussRebelWordNatCount_8_8` | theorem | 927 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_9` | theorem | 931 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_9` | theorem | 933 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_9` | theorem | 935 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_9` | theorem | 937 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_9` | theorem | 939 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzEliminateOscillating.gaussRebelWordNatCount_6_9` | theorem | 941 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzEliminateOscillating.gaussRebelWordNatCount_7_9` | theorem | 943 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzEliminateOscillating.gaussRebelWordNatCount_8_9` | theorem | 945 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzEliminateOscillating.gaussRebelWordNatCount_9_9` | theorem | 947 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_10` | theorem | 951 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_10` | theorem | 953 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_10` | theorem | 955 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_10` | theorem | 957 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_10` | theorem | 959 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzEliminateOscillating.gaussRebelWordNatCount_6_10` | theorem | 961 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzEliminateOscillating.gaussRebelWordNatCount_7_10` | theorem | 963 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzEliminateOscillating.gaussRebelWordNatCount_8_10` | theorem | 965 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzEliminateOscillating.gaussRebelWordNatCount_9_10` | theorem | 967 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzEliminateOscillating.gaussRebelWordNatCount_10_10` | theorem | 969 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_11` | theorem | 973 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_11` | theorem | 975 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_11` | theorem | 977 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_11` | theorem | 979 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_11` | theorem | 981 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzEliminateOscillating.gaussRebelWordNatCount_6_11` | theorem | 983 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzEliminateOscillating.gaussRebelWordNatCount_7_11` | theorem | 985 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzEliminateOscillating.gaussRebelWordNatCount_8_11` | theorem | 987 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzEliminateOscillating.gaussRebelWordNatCount_9_11` | theorem | 989 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzEliminateOscillating.gaussRebelWordNatCount_10_11` | theorem | 991 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzEliminateOscillating.gaussRebelWordNatCount_11_11` | theorem | 993 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzEliminateOscillating.gaussRebelWordNatCount_1_12` | theorem | 997 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzEliminateOscillating.gaussRebelWordNatCount_2_12` | theorem | 999 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzEliminateOscillating.gaussRebelWordNatCount_3_12` | theorem | 1001 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzEliminateOscillating.gaussRebelWordNatCount_4_12` | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzEliminateOscillating.gaussRebelWordNatCount_5_12` | theorem | 1005 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzEliminateOscillating.gaussRebelWordNatCount_6_12` | theorem | 1007 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzEliminateOscillating.gaussRebelWordNatCount_7_12` | theorem | 1009 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzEliminateOscillating.gaussRebelWordNatCount_8_12` | theorem | 1011 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzEliminateOscillating.gaussRebelWordNatCount_9_12` | theorem | 1013 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzEliminateOscillating.gaussRebelWordNatCount_10_12` | theorem | 1015 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzEliminateOscillating.gaussRebelWordNatCount_11_12` | theorem | 1017 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzEliminateOscillating.gaussRebelWordNatCount_12_12` | theorem | 1019 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzEliminateOscillating.gaussRebelWordCount_1_1` | theorem | 1030 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzEliminateOscillating.gaussRebelWordCount_1_2` | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzEliminateOscillating.gaussRebelWordCount_2_2` | theorem | 1040 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzEliminateOscillating.gaussRebelWordCount_1_3` | theorem | 1046 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzEliminateOscillating.gaussRebelWordCount_2_3` | theorem | 1050 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzEliminateOscillating.gaussRebelWordCount_3_3` | theorem | 1054 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzEliminateOscillating.gaussRebelWordCount_1_4` | theorem | 1060 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzEliminateOscillating.gaussRebelWordCount_2_4` | theorem | 1064 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzEliminateOscillating.gaussRebelWordCount_3_4` | theorem | 1068 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzEliminateOscillating.gaussRebelWordCount_4_4` | theorem | 1072 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzEliminateOscillating.gaussRebelWordCount_1_5` | theorem | 1078 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzEliminateOscillating.gaussRebelWordCount_2_5` | theorem | 1082 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzEliminateOscillating.gaussRebelWordCount_3_5` | theorem | 1086 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzEliminateOscillating.gaussRebelWordCount_4_5` | theorem | 1090 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzEliminateOscillating.gaussRebelWordCount_5_5` | theorem | 1094 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzEliminateOscillating.gaussRebelWordCount_1_6` | theorem | 1100 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzEliminateOscillating.gaussRebelWordCount_2_6` | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzEliminateOscillating.gaussRebelWordCount_3_6` | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzEliminateOscillating.gaussRebelWordCount_4_6` | theorem | 1112 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzEliminateOscillating.gaussRebelWordCount_5_6` | theorem | 1116 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzEliminateOscillating.gaussRebelWordCount_6_6` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzEliminateOscillating.gaussRebelWordCount_1_7` | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzEliminateOscillating.gaussRebelWordCount_2_7` | theorem | 1130 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzEliminateOscillating.gaussRebelWordCount_3_7` | theorem | 1134 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzEliminateOscillating.gaussRebelWordCount_4_7` | theorem | 1138 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzEliminateOscillating.gaussRebelWordCount_5_7` | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzEliminateOscillating.gaussRebelWordCount_6_7` | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzEliminateOscillating.gaussRebelWordCount_7_7` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzEliminateOscillating.gaussRebelWordCount_1_8` | theorem | 1156 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzEliminateOscillating.gaussRebelWordCount_2_8` | theorem | 1160 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzEliminateOscillating.gaussRebelWordCount_3_8` | theorem | 1164 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzEliminateOscillating.gaussRebelWordCount_4_8` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzEliminateOscillating.gaussRebelWordCount_5_8` | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzEliminateOscillating.gaussRebelWordCount_6_8` | theorem | 1176 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzEliminateOscillating.gaussRebelWordCount_7_8` | theorem | 1180 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzEliminateOscillating.gaussRebelWordCount_8_8` | theorem | 1184 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzEliminateOscillating.gaussRebelWordCount_1_9` | theorem | 1190 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzEliminateOscillating.gaussRebelWordCount_2_9` | theorem | 1194 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzEliminateOscillating.gaussRebelWordCount_3_9` | theorem | 1198 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzEliminateOscillating.gaussRebelWordCount_4_9` | theorem | 1202 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzEliminateOscillating.gaussRebelWordCount_5_9` | theorem | 1206 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzEliminateOscillating.gaussRebelWordCount_6_9` | theorem | 1210 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzEliminateOscillating.gaussRebelWordCount_7_9` | theorem | 1214 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzEliminateOscillating.gaussRebelWordCount_8_9` | theorem | 1218 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzEliminateOscillating.gaussRebelWordCount_9_9` | theorem | 1222 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzEliminateOscillating.gaussRebelWordCount_1_10` | theorem | 1228 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzEliminateOscillating.gaussRebelWordCount_2_10` | theorem | 1232 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzEliminateOscillating.gaussRebelWordCount_3_10` | theorem | 1236 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzEliminateOscillating.gaussRebelWordCount_4_10` | theorem | 1240 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzEliminateOscillating.gaussRebelWordCount_5_10` | theorem | 1244 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzEliminateOscillating.gaussRebelWordCount_6_10` | theorem | 1248 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzEliminateOscillating.gaussRebelWordCount_7_10` | theorem | 1252 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzEliminateOscillating.gaussRebelWordCount_8_10` | theorem | 1256 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzEliminateOscillating.gaussRebelWordCount_9_10` | theorem | 1260 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzEliminateOscillating.gaussRebelWordCount_10_10` | theorem | 1264 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzEliminateOscillating.gaussRebelWordCount_1_11` | theorem | 1270 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzEliminateOscillating.gaussRebelWordCount_2_11` | theorem | 1274 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzEliminateOscillating.gaussRebelWordCount_3_11` | theorem | 1278 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzEliminateOscillating.gaussRebelWordCount_4_11` | theorem | 1282 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzEliminateOscillating.gaussRebelWordCount_5_11` | theorem | 1286 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzEliminateOscillating.gaussRebelWordCount_6_11` | theorem | 1290 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzEliminateOscillating.gaussRebelWordCount_7_11` | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzEliminateOscillating.gaussRebelWordCount_8_11` | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzEliminateOscillating.gaussRebelWordCount_9_11` | theorem | 1302 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzEliminateOscillating.gaussRebelWordCount_10_11` | theorem | 1306 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzEliminateOscillating.gaussRebelWordCount_11_11` | theorem | 1310 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzEliminateOscillating.gaussRebelWordCount_1_12` | theorem | 1316 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzEliminateOscillating.gaussRebelWordCount_2_12` | theorem | 1320 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzEliminateOscillating.gaussRebelWordCount_3_12` | theorem | 1324 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzEliminateOscillating.gaussRebelWordCount_4_12` | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzEliminateOscillating.gaussRebelWordCount_5_12` | theorem | 1332 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzEliminateOscillating.gaussRebelWordCount_6_12` | theorem | 1336 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzEliminateOscillating.gaussRebelWordCount_7_12` | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzEliminateOscillating.gaussRebelWordCount_8_12` | theorem | 1344 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzEliminateOscillating.gaussRebelWordCount_9_12` | theorem | 1348 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzEliminateOscillating.gaussRebelWordCount_10_12` | theorem | 1352 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzEliminateOscillating.gaussRebelWordCount_11_12` | theorem | 1356 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzEliminateOscillating.gaussRebelWordCount_12_12` | theorem | 1360 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzEliminateOscillating.gaussRebelWordCount_edge_L0_k0` | theorem | 1366 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzEliminateOscillating.gaussRebelWordSet_one_zero` | theorem | 1371 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzEliminateOscillating.gaussRebelWordCount_edge_L1_k0` | theorem | 1382 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzEliminateOscillating.parityVectorResidue` | def | 1394 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzEliminateOscillating.parityVectorResidue_injective` | theorem | 1398 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzEliminateOscillating.parityVectorResidue_surjective` | theorem | 1414 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzEliminateOscillating.exists_parityWord_eq_of_length` | theorem | 1422 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzEliminateOscillating.parityWord_gaussCanonicalResidue` | theorem | 1434 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzEliminateOscillating.mem_realizedParityWords_iff` | theorem | 1447 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzEliminateOscillating.mem_gaussRebelWordSet_iff` | theorem | 1463 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_2` | theorem | 1477 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_4` | theorem | 1481 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_4` | theorem | 1485 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_5` | theorem | 1489 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_5` | theorem | 1493 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_6` | theorem | 1497 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_6` | theorem | 1501 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_7` | theorem | 1505 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_7` | theorem | 1509 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_3_7` | theorem | 1513 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_8` | theorem | 1517 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_8` | theorem | 1521 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_3_8` | theorem | 1525 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_4_8` | theorem | 1529 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_9` | theorem | 1533 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_9` | theorem | 1537 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_3_9` | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_4_9` | theorem | 1545 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_10` | theorem | 1549 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_10` | theorem | 1553 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_3_10` | theorem | 1557 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_4_10` | theorem | 1561 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_11` | theorem | 1565 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_11` | theorem | 1569 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_3_11` | theorem | 1573 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_4_11` | theorem | 1577 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_1_12` | theorem | 1581 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_2_12` | theorem | 1585 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_3_12` | theorem | 1589 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzEliminateOscillating.gaussRebelWordSet_empty_4_12` | theorem | 1593 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzEliminateOscillating.FiniteSupportNonTrapping` | abbrev | 1614 | propext, Quot.sound |
| 290 | `CollatzEliminateOscillating.not_isRebelWord_parityWord_iff` | theorem | 1623 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzEliminateOscillating.eventually_not_isRebelWord_parityWord` | theorem | 1629 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzEliminateOscillating.eventually_nonrebel_growth_of_nonTrapping` | theorem | 1650 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzEliminateOscillating.correction_lower_bound_of_le_orbit` | theorem | 1663 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzEliminateOscillating.minimalCounterexample_eventually_nonrebel_correction` | theorem | 1676 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzEliminateOscillating.minimalCounterexample_rebelSteps_finite` | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzEliminateOscillating.minimalCounterexample_rebelSteps_not_infinite` | theorem | 1705 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzEliminateOscillating.minimalCounterexample_correctedNonrebelSteps_infinite` | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzEliminateOscillating.minimalCounterexample_nonrebelSteps_infinite` | theorem | 1731 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzEliminateOscillating.acceleratedOrbit_succ_apply` | theorem | 1747 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzEliminateOscillating.acceleratedOrbit_one` | theorem | 1751 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzEliminateOscillating.acceleratedOrbit_add` | theorem | 1755 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzEliminateOscillating.acceleratedStep_of_even` | theorem | 1760 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzEliminateOscillating.acceleratedStep_of_odd` | theorem | 1764 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzEliminateOscillating.acceleratedStep_pos` | theorem | 1769 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzEliminateOscillating.acceleratedOrbit_pos` | theorem | 1779 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzEliminateOscillating.acceleratedStep_zero` | theorem | 1787 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzEliminateOscillating.acceleratedStep_one` | theorem | 1790 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzEliminateOscillating.acceleratedStep_two` | theorem | 1793 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzEliminateOscillating.acceleratedOrbit_zero_start` | theorem | 1796 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzEliminateOscillating.acceleratedOrbit_two_one` | theorem | 1802 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzEliminateOscillating.ReachesOne` | abbrev | 1812 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzEliminateOscillating.NeverReachesOne` | abbrev | 1815 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzEliminateOscillating.reachesOneFuel` | def | 1818 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzEliminateOscillating.reachesOne_of_reachesOneFuel` | theorem | 1822 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzEliminateOscillating.reachesOneFuel_all_1_256` | theorem | 1840 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzEliminateOscillating.reachesOneFuel_all_257_256` | theorem | 1845 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzEliminateOscillating.reachesOneFuel_all_513_256` | theorem | 1850 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzEliminateOscillating.reachesOneFuel_all_769_256` | theorem | 1855 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzEliminateOscillating.reachesOneFuel_all_1025_256` | theorem | 1860 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzEliminateOscillating.reachesOneFuel_all_1281_256` | theorem | 1865 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzEliminateOscillating.reachesOneFuel_all_1537_256` | theorem | 1870 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzEliminateOscillating.reachesOneFuel_all_1793_256` | theorem | 1875 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzEliminateOscillating.reachesOneFuel_all_2049_256` | theorem | 1880 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzEliminateOscillating.reachesOneFuel_all_2305_256` | theorem | 1885 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzEliminateOscillating.reachesOneFuel_all_2561_256` | theorem | 1890 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzEliminateOscillating.reachesOneFuel_all_2817_256` | theorem | 1895 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzEliminateOscillating.reachesOneFuel_all_3073_256` | theorem | 1900 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzEliminateOscillating.reachesOneFuel_all_3329_256` | theorem | 1905 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzEliminateOscillating.reachesOneFuel_all_3585_256` | theorem | 1910 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzEliminateOscillating.reachesOneFuel_all_3841_256` | theorem | 1915 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzEliminateOscillating.reachesOne_of_mem_fuel_chunk` | theorem | 1920 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzEliminateOscillating.reachesOne_of_pos_of_le_4096` | theorem | 1928 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzEliminateOscillating.reachesOne_iff_exists` | theorem | 1984 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzEliminateOscillating.neverReachesOne_iff_forall_orbit_ne_one` | theorem | 1987 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzEliminateOscillating.neverReachesOne_zero` | theorem | 1996 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzEliminateOscillating.reachesOne_of_orbit_eq_one` | theorem | 2002 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzEliminateOscillating.reachesOne_of_tail` | theorem | 2006 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzEliminateOscillating.neverReachesOne_tail` | theorem | 2012 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzEliminateOscillating.neverReachesOne_of_orbit_eq` | theorem | 2017 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzEliminateOscillating.reachesOne_one` | theorem | 2023 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzEliminateOscillating.reachesOne_two` | theorem | 2025 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzEliminateOscillating.reachesOne_step` | theorem | 2029 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzEliminateOscillating.reachesOne_orbit` | theorem | 2043 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzEliminateOscillating.reachesOne_tail_iff` | theorem | 2052 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzEliminateOscillating.neverReachesOne_tail_iff` | theorem | 2060 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzEliminateOscillating.reachesOne_of_orbit_eq_two` | theorem | 2065 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzEliminateOscillating.reachesOne_of_orbit_eq_one_or_two` | theorem | 2070 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzEliminateOscillating.reachesOne_of_orbit_lt_three` | theorem | 2077 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzEliminateOscillating.exists_pos_orbit_lt_of_reachesOne` | theorem | 2085 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzEliminateOscillating.neverReachesOne_of_forall_le_orbit` | theorem | 2099 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzEliminateOscillating.minimalCounterexample_4097_le` | theorem | 2112 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzEliminateOscillating.minimalCounterexample_thirteen_le_size` | theorem | 2130 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzEliminateOscillating.DefinitiveRebelBranch` | abbrev | 2145 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzEliminateOscillating.CompensatedOscillatingBranch` | abbrev | 2151 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzEliminateOscillating.minimal_counterexample_dichotomy` | theorem | 2158 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzEliminateOscillating.no_definitive_rebel_branch_of_nonTrapping` | theorem | 2190 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzEliminateOscillating.NonreachingFromThree` | abbrev | 2222 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzEliminateOscillating.minimalNonreaching` | def | 2228 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzEliminateOscillating.minimalNonreaching_spec` | theorem | 2232 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzEliminateOscillating.minimalNonreaching_three_le` | theorem | 2237 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzEliminateOscillating.minimalNonreaching_neverReachesOne` | theorem | 2241 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzEliminateOscillating.not_nonreachingFromThree_of_lt_minimal` | theorem | 2245 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzEliminateOscillating.minimalNonreaching_le_of_nonreaching` | theorem | 2250 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzEliminateOscillating.minimalNonreaching_le_orbit` | theorem | 2259 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzEliminateOscillating.reachesOne_of_lt_minimalNonreaching` | theorem | 2274 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzEliminateOscillating.minimalNonreaching_isMinimalCounterexample` | theorem | 2282 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzEliminateOscillating.exists_minimalCounterexample_of_nonreaching` | theorem | 2294 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzEliminateOscillating.OscillatingNonCompensation` | abbrev | 2303 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzEliminateOscillating.no_minimal_counterexample_of_bridge` | theorem | 2310 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzEliminateOscillating.collatz_reaches_one_of_bridge` | theorem | 2323 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzEliminateOscillating.GaussInShell` | abbrev | 2347 | propext, Quot.sound |
| 372 | `CollatzEliminateOscillating.not_gaussInShell_of_set_empty` | theorem | 2352 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzEliminateOscillating.gaussRebelWordSet_two_empty_of_bounds` | theorem | 2362 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzEliminateOscillating.gaussRebelWordSet_three_empty_of_bounds` | theorem | 2376 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzEliminateOscillating.gaussRebelWordSet_four_empty_of_bounds` | theorem | 2387 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzEliminateOscillating.finiteSupportCutoff` | def | 2398 | — |
| 377 | `CollatzEliminateOscillating.no_rebel_shell_of_finiteSupportCutoff` | theorem | 2403 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzEliminateOscillating.gaussRebelWordSet_nonempty_at_twelve_of_five_le` | theorem | 2420 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzEliminateOscillating.FiniteSupportCompatibilityThrough12` | abbrev | 2447 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzEliminateOscillating.finiteSupportCompatibilityThrough12` | theorem | 2453 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzEliminateOscillating.reachesOneFuel_bounded_sound` | theorem | 2473 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzEliminateOscillating.reachesOneFuel_bounded_of_mem_fuel_chunk` | theorem | 2489 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzEliminateOscillating.reachesOneFuel_sharp_3711` | theorem | 2504 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzEliminateOscillating.exists_hit_time_le_150_of_pos_of_le_4096` | theorem | 2516 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzEliminateOscillating.NoCompensatedDropWindow` | abbrev | 2575 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzEliminateOscillating.noCompensatedDropWindow_implies_oscillatingNonCompensation` | theorem | 2581 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzEliminateOscillating.oscillatingNonCompensation_of_noCompensatedDropWindow` | theorem | 2590 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzEliminateOscillating.collatz_of_single_nonTrapping_and_noCompWindow` | theorem | 2596 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzEliminateOscillating.exists_nonCompensatedDropWindow_of_three_le_le_4096` | theorem | 2605 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzEliminateOscillating.weightedOddTerm` | def | 2642 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzEliminateOscillating.weightedOddSum` | def | 2648 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzEliminateOscillating.cycleOdds_lt_of_odd_of_lt` | theorem | 2652 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzEliminateOscillating.weightedOddTerm_succ_of_even` | theorem | 2662 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzEliminateOscillating.weightedOddTerm_succ_of_odd` | theorem | 2668 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzEliminateOscillating.weightedOddTerm_succ_self_of_odd` | theorem | 2683 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzEliminateOscillating.weightedOddTerm_succ_self_of_even` | theorem | 2692 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzEliminateOscillating.weightedOddSum_succ_of_even` | theorem | 2698 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzEliminateOscillating.weightedOddSum_succ_of_odd` | theorem | 2712 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzEliminateOscillating.cycleCorrection_eq_weighted_odd_sum` | theorem | 2731 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzEliminateOscillating.cycleCorrection_mul_two_pow_le_geometric` | theorem | 2744 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzEliminateOscillating.cycleCorrection_le_truncated_geometric` | theorem | 2759 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzEliminateOscillating.two_pow_le_cycleCorrection_succ_of_odd` | theorem | 2765 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzEliminateOscillating.two_pow_pred_le_cycleCorrection_of_odd_last` | theorem | 2772 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzEliminateOscillating.cycleOdds_add_of_even_tail` | theorem | 2779 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzEliminateOscillating.cycleCorrection_add_of_even_tail` | theorem | 2791 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzEliminateOscillating.cycleCorrection_add_of_range_even_tail` | theorem | 2803 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzEliminateOscillating.cycleCorrection_le_geometric_window` | theorem | 2809 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzEliminateOscillating.cycleCorrection_odd_last_step` | theorem | 2815 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzEliminateOscillating.cycleCorrection_freeze_on_even_tail` | theorem | 2821 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzEliminateOscillating.affine_identity_even_tail` | theorem | 2832 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzEliminateOscillating.minimalCounterexample_no_even_tail_drop_window` | theorem | 2841 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzEliminateOscillating.odd_pow_modEq_two_pow_succ` | theorem | 2863 | propext, Quot.sound |
| 413 | `CollatzEliminateOscillating.three_sq_modEq_eight` | theorem | 2881 | propext |
| 414 | `CollatzEliminateOscillating.three_pow_two_pow_sub_two_modEq` | theorem | 2885 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzEliminateOscillating.three_pow_two_pow_sub_two_not_modEq_two` | theorem | 2897 | propext |
| 416 | `CollatzEliminateOscillating.nonCompensationCritical` | def | 2913 | propext |
| 417 | `CollatzEliminateOscillating.gap_pos_of_not_isRebelWord` | theorem | 2917 | propext |
| 418 | `CollatzEliminateOscillating.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le` | theorem | 2923 | propext |
| 419 | `CollatzEliminateOscillating.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le_of_not_rebel` | theorem | 2932 | propext |
| 420 | `CollatzEliminateOscillating.boolWords` | def | 2940 | — |
| 421 | `CollatzEliminateOscillating.mem_boolWords_iff` | theorem | 2945 | propext, Classical.choice, Quot.sound |
| 422 | `CollatzEliminateOscillating.natListMax` | def | 2968 | — |
| 423 | `CollatzEliminateOscillating.le_natListMax` | theorem | 2971 | propext |
| 424 | `CollatzEliminateOscillating.natListMax_le` | theorem | 2976 | propext |
| 425 | `CollatzEliminateOscillating.nonRebelCorrection` | def | 2986 | propext |
| 426 | `CollatzEliminateOscillating.nonRebelCritical` | def | 2990 | propext |
| 427 | `CollatzEliminateOscillating.wordMetrics` | def | 2994 | propext |
| 428 | `CollatzEliminateOscillating.pairMax` | def | 2998 | — |
| 429 | `CollatzEliminateOscillating.maxWordMetrics` | def | 3002 | propext |
| 430 | `CollatzEliminateOscillating.maxWordCorrection` | def | 3006 | propext |
| 431 | `CollatzEliminateOscillating.maxNonCompensationCritical` | def | 3010 | propext |
| 432 | `CollatzEliminateOscillating.le_pairFoldMax_left` | theorem | 3014 | propext |
| 433 | `CollatzEliminateOscillating.le_pairFoldMax_right` | theorem | 3026 | propext |
| 434 | `CollatzEliminateOscillating.nonRebelCorrection_le_maxWordCorrection` | theorem | 3038 | propext, Quot.sound |
| 435 | `CollatzEliminateOscillating.wordCorrection_le_maxWordCorrection_of_not_rebel` | theorem | 3043 | propext, Quot.sound |
| 436 | `CollatzEliminateOscillating.nonRebelCritical_le_maxNonCompensationCritical` | theorem | 3050 | propext, Quot.sound |
| 437 | `CollatzEliminateOscillating.nonCompensationCritical_le_maxNonCompensationCritical` | theorem | 3055 | propext, Quot.sound |
| 438 | `CollatzEliminateOscillating.maxWordMetrics_0` | theorem | 3070 | propext |
| 439 | `CollatzEliminateOscillating.maxWordMetrics_1` | theorem | 3073 | propext |
| 440 | `CollatzEliminateOscillating.maxWordMetrics_2` | theorem | 3076 | propext |
| 441 | `CollatzEliminateOscillating.maxWordMetrics_3` | theorem | 3079 | propext |
| 442 | `CollatzEliminateOscillating.maxWordMetrics_4` | theorem | 3082 | propext |
| 443 | `CollatzEliminateOscillating.maxWordMetrics_5` | theorem | 3085 | propext |
| 444 | `CollatzEliminateOscillating.maxWordMetrics_6` | theorem | 3088 | propext |
| 445 | `CollatzEliminateOscillating.maxWordMetrics_7` | theorem | 3091 | propext |
| 446 | `CollatzEliminateOscillating.maxWordMetrics_8` | theorem | 3094 | propext |
| 447 | `CollatzEliminateOscillating.maxWordMetrics_9` | theorem | 3097 | propext |
| 448 | `CollatzEliminateOscillating.maxWordMetrics_10` | theorem | 3100 | propext |
| 449 | `CollatzEliminateOscillating.maxWordMetrics_11` | theorem | 3103 | propext |
| 450 | `CollatzEliminateOscillating.maxWordMetrics_12` | theorem | 3106 | propext |
<!-- AXIOM_TABLE_END -->
