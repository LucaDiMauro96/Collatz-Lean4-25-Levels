# Verification — Level 25 Gauss Finite Support Closure

## Esito: `PROVED #11`; FSNT dinamica e NoCompWindow OPEN

Il modulo installato dimostra la coerenza dei prefissi, la fuga uniforme dei suffissi, la rigidità periodica e l'equivalenza FSNT/dinamica. La chiusura di Collatz resta condizionata a `FiniteSupportNonTrappingDynamic` e `NoCompensatedDropWindow`; non viene affermata una dimostrazione incondizionata.

## Identità del sorgente

- File: `Collatz/Level25_GaussFiniteSupportClosure/CollatzGaussClosure.lean`.
- Lunghezza: 5.595 righe; 243.867 byte.
- SHA-256: `795b5fa47a84b5e5d2143ce3b5fe4dc451760417e28eeae1c48acdaa54951ad8`.
- 644 dichiarazioni totali: 503 nella base sigillata rinominata e 141 nuove.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- Tutti i predicati `Prop` sono `abbrev`; nessun `def` proposizionale o commento doc isolato.
- Zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assiomi custom o bypass del kernel nel codice.
- `work/assemble.py --check CollatzGaussClosure.lean` conferma rigenerazione byte-identica e hash sigillato del sorgente Level 24.
- `work/IntegrationFull.lean` è byte-identico al modulo installato.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:02.12 | 6.906.777.600 |
| Build diretta installata | PASS, zero errori/warning | 0:58.88 | 11.134.410.752 |
| `lake env lean` sul file Level 25 | PASS, zero errori/warning | 0:58.87 | 11.147.587.584 |
| `lake build Collatz` | PASS, 8.732 job, zero errori/warning | 1:04.02 | 11.034.398.720 |
| Sorgente esatto + 644 `#print axioms` | PASS, zero errori/warning | 1:00.14 | **11.230.347.264** |
| 196 `#check` sul modulo importato | PASS | 0:02.55 | 6.925.496.320 |

- Massimo picco finale: **11.230.347.264 byte**, sotto 13 GB decimali.
- Massimo scarto dalla baseline: **4.323.569.664 byte**.
- Tutte le build finali sono state eseguite in serie; le build dirette e l'audit assiomatico hanno un monitor RSS a 13 GB.

Comandi principali:

```bash
lake env lean Collatz/Level25_GaussFiniteSupportClosure/CollatzGaussClosure.lean
lake build Collatz
lake env lean Collatz/Level25_GaussFiniteSupportClosure/checks/KeyStatements.lean
python3 Collatz/Level25_GaussFiniteSupportClosure/checks/verify_release.py
```

## Copertura matematica

### Prefissi e congruenze [P]

La coerenza è induzione inversa sul suffisso. La stazionarietà finale implica prima quella del prefisso per unicità del residuo canonico; `snoc_eq_self_iff` identifica l'ultimo bit e `parityVector_add` trasla il tempo. Il toolkit separato prova ricostruzione modulo `2^k`, iniettività canonica e trasporto affine senza sottrazioni naturali.

### Suffissi all-true [P]

Il cap `C_k+2^k≤3^k` produce `2^k(T^kn+1)≤3^k(n+1)`. La divisibilità `2^m∣T^{k₀}N+1` contraddice `N<2^L` quando `m≥k₀+L+1`; la soglia richiesta `3k₀+L+2` segue. Il caso `m=k₀+L` è refutato uniformemente dal prefisso vuoto.

### Parole periodiche [P]

Per ogni prefisso dei blocchi `TT`, `TTF`, `TFT`, `FTT`, `2^k∣R(w)+d` con `d=1,5,7,10`. La dimostrazione usa la legge di append della correzione, testimoni finiti per ogni fase e cancellazione coprima. Ne derivano formule esatte, escape dalle fasce e size propria oltre le soglie. I blocchi pieni sono ribelli; prefissi parziali non ribelli e piccole eccezioni sono certificati separatamente fino a `k=12`.

### Equivalenza FSNT [P/C]

La direzione FSNT→dinamica conserva `K₁`; il ritorno per `L≥13` usa l'inverso di Gauss. Per `2≤L<13`, il certificato di hit≤150 e il ciclo `1↔2` danno `cycleOdds≤151+q`. Per `q=755+r`, `3^{151+q}=729^{151}3^r<1024^{151}4^r=2^{2q}`, quindi `K₁=1660` è uniforme. Il maestro 25 converte la premessa dinamica in FSNT e applica il ponte Level 24 con `NoCompensatedDropWindow`. Entrambe le frontiere restano OPEN.

## Audit esterni e limiti

- Prefissi: 8.001 coppie e zero mismatch; congruenza/affine: 890.455 asserzioni; supporto aritmetico: 262.416 equivalenze size/shell e 6.400 identità affini.
- Suffissi: 65.504 controlli sharp/affini, 129.497 divisibilità all-true e 24.585 controlli diretti, con 2.785 testimoni sotto soglia.
- Periodicità: tutte le fasi e orbite fino a `k=12`, testimoni affini `t≤8`, prefissi indipendenti fino a 60 e blocchi pieni fino a 30 ripetizioni.
- FSNT: tutti i 4096 input, tutte le fasce `L=2..12`, 8.191 parole e 8.188 controlli dinamici indipendenti a `k=1660,1661`.
- Revisione indipendente m6: 30/30 controlli e 14/14 mutation test, esito `PASS_NO_GAP` (`checks/12-model.md`, `checks/independent-installed-release.json`).
- Gli audit Python non sostituiscono il kernel. Non sono state usate fonti bibliografiche esterne e non è stata effettuata una revisione umana indipendente.
- I certificati `decide` restano limitati a orizzonti stretti; i valori del residuo di Gauss sono provati per unicità modulare quando la valutazione diretta non riduce.

## Tabella completa degli assiomi

Le 644 righe seguono l'ordine delle dichiarazioni nel sorgente e i rapporti reali in `checks/axioms-build.log`. Ogni dipendenza è un sottoinsieme di `propext`, `Classical.choice`, `Quot.sound`; dieci dichiarazioni non richiedono assiomi e sono indicate con `—`. Nessun report contiene `sorryAx`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzGaussClosure.acceleratedStep` | def | 19 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzGaussClosure.acceleratedOrbit` | def | 23 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzGaussClosure.parityBit` | def | 26 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzGaussClosure.parityVector` | def | 29 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzGaussClosure.parityWord` | def | 32 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzGaussClosure.cycleOdds` | def | 36 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzGaussClosure.cycleCorrection` | def | 41 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzGaussClosure.acceleratedOrbit_zero` | theorem | 47 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzGaussClosure.cycleOdds_zero` | theorem | 48 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzGaussClosure.cycleCorrection_zero` | theorem | 49 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzGaussClosure.parityWord_zero` | theorem | 51 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzGaussClosure.parityWord_length` | theorem | 54 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzGaussClosure.acceleratedOrbit_succ` | theorem | 57 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzGaussClosure.parityWord_succ` | theorem | 62 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzGaussClosure.parityBit_of_odd` | theorem | 67 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzGaussClosure.parityBit_of_even` | theorem | 70 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzGaussClosure.cycleOdds_eq_count_true` | theorem | 75 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzGaussClosure.wordNext` | def | 88 | propext |
| 19 | `CollatzGaussClosure.wordData` | def | 92 | propext |
| 20 | `CollatzGaussClosure.wordOdds` | def | 95 | — |
| 21 | `CollatzGaussClosure.wordCorrection` | def | 98 | propext |
| 22 | `CollatzGaussClosure.wordData_nil` | theorem | 100 | propext |
| 23 | `CollatzGaussClosure.wordOdds_nil` | theorem | 101 | — |
| 24 | `CollatzGaussClosure.wordCorrection_nil` | theorem | 102 | propext |
| 25 | `CollatzGaussClosure.wordData_snoc` | theorem | 104 | propext, Quot.sound |
| 26 | `CollatzGaussClosure.foldl_wordNext_fst` | theorem | 109 | propext, Quot.sound |
| 27 | `CollatzGaussClosure.wordData_time` | theorem | 118 | propext, Quot.sound |
| 28 | `CollatzGaussClosure.wordOdds_snoc` | theorem | 123 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzGaussClosure.wordCorrection_snoc` | theorem | 127 | propext, Quot.sound |
| 30 | `CollatzGaussClosure.cycleCorrection_eq_wordCorrection` | theorem | 133 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzGaussClosure.two_mul_acceleratedStep_of_even` | theorem | 151 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzGaussClosure.two_mul_acceleratedStep_of_odd` | theorem | 158 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzGaussClosure.affine_identity` | theorem | 169 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzGaussClosure.IsMinimalCounterexample` | abbrev | 199 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzGaussClosure.two_le_size_of_three_le` | theorem | 205 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzGaussClosure.size_bounds` | theorem | 211 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzGaussClosure.size_lt_two_pow` | theorem | 217 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzGaussClosure.gaussClass` | def | 226 | propext, Quot.sound |
| 39 | `CollatzGaussClosure.gaussCanonicalResidue` | def | 231 | propext, Quot.sound |
| 40 | `CollatzGaussClosure.three_pow_coprime_two_pow` | theorem | 234 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzGaussClosure.three_pow_mul_gcdA` | theorem | 239 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzGaussClosure.gaussCanonicalResidue_lt` | theorem | 248 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzGaussClosure.gaussCanonicalResidue_eq_emod` | theorem | 255 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzGaussClosure.gaussCanonicalResidue_modEq` | theorem | 265 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzGaussClosure.gaussCanonicalResidue_nil` | theorem | 282 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzGaussClosure.eq_gaussCanonicalResidue_of_modEq` | theorem | 288 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzGaussClosure.eq_gaussCanonicalResidue_of_affine` | theorem | 304 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzGaussClosure.gaussCanonicalResidue_parityWord` | theorem | 314 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzGaussClosure.gaussCanonicalResidue_mem_size_shell` | theorem | 324 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzGaussClosure.gaussCanonicalResidue_high_bits` | theorem | 333 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzGaussClosure.minimalCounterexample_gauss_shell_and_high_bits` | theorem | 342 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzGaussClosure.cycleOdds_le` | theorem | 367 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzGaussClosure.cycleOdds_monotone` | theorem | 375 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzGaussClosure.two_mul_acceleratedStep` | theorem | 380 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzGaussClosure.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 392 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzGaussClosure.correctionCap_odd` | theorem | 398 | propext, Quot.sound |
| 57 | `CollatzGaussClosure.cycleCorrection_le` | theorem | 410 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzGaussClosure.cycleCorrection_bound` | theorem | 427 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzGaussClosure.affine_tsub_mul_le` | theorem | 434 | propext |
| 60 | `CollatzGaussClosure.affine_endpoint_lt_iff_add` | theorem | 441 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzGaussClosure.orbit_lt_iff_correction_add_three_pow_mul_lt` | theorem | 456 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzGaussClosure.affine_endpoint_lt_iff_tsub` | theorem | 463 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzGaussClosure.orbit_lt_iff_correction_lt_of_three_pow_lt` | theorem | 480 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzGaussClosure.orbit_lt_iff_correction_lt` | theorem | 487 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzGaussClosure.minimal_counterexample_correction_lower_bound` | theorem | 495 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzGaussClosure.size_eq_lower_bound` | theorem | 508 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzGaussClosure.minimal_counterexample_shell_gap_le_cap` | theorem | 513 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzGaussClosure.minimal_counterexample_not_cap_lt_shell_gap` | theorem | 527 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzGaussClosure.minimal_counterexample_not_cap_lt_own_shell_gap` | theorem | 535 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzGaussClosure.cycleOdds_eventually_constant_of_bounded` | theorem | 561 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzGaussClosure.cycleCorrection_eventually_constant_of_bounded` | theorem | 568 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzGaussClosure.affine_numerator_eventually_constant_of_bounded` | theorem | 593 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzGaussClosure.bounded_odds_forces_descent` | theorem | 606 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzGaussClosure.minimal_counterexample_no_bounded_odds_descent` | theorem | 613 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzGaussClosure.minimal_counterexample_not_exists_bounded_odds_descent` | theorem | 621 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzGaussClosure.exists_descent_of_bounded_cycleOdds` | theorem | 631 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzGaussClosure.tendsto_cycleOdds_of_no_descent` | theorem | 656 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzGaussClosure.tendsto_cycleOdds_minimalCounterexample` | theorem | 671 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzGaussClosure.IsRebelWord` | abbrev | 696 | propext |
| 80 | `CollatzGaussClosure.realizedParityWords` | def | 703 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzGaussClosure.gaussRebelWordSet` | def | 707 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzGaussClosure.gaussRebelWordCount` | def | 715 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzGaussClosure.rebelShellResidues` | def | 719 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzGaussClosure.gaussRebelWordNatCount` | def | 724 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzGaussClosure.mem_rebelShellResidues` | theorem | 728 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzGaussClosure.rebelShellResidues_card_eq_natCount` | theorem | 735 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzGaussClosure.two_pow_shell_eq` | theorem | 742 | propext, Quot.sound |
| 88 | `CollatzGaussClosure.mem_rebelShellResidues_lt_two_pow` | theorem | 750 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzGaussClosure.gaussRebelWordSet_zero_left` | theorem | 758 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzGaussClosure.gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss` | theorem | 771 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzGaussClosure.gaussRebelWordCount_eq_natCount_of_gauss` | theorem | 818 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzGaussClosure.gaussRebelWordCount_eq_natCount` | theorem | 828 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzGaussClosure.gaussRebelWordNatCount_1_1` | theorem | 843 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzGaussClosure.gaussRebelWordNatCount_1_2` | theorem | 847 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzGaussClosure.gaussRebelWordNatCount_2_2` | theorem | 849 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzGaussClosure.gaussRebelWordNatCount_1_3` | theorem | 853 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzGaussClosure.gaussRebelWordNatCount_2_3` | theorem | 855 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzGaussClosure.gaussRebelWordNatCount_3_3` | theorem | 857 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzGaussClosure.gaussRebelWordNatCount_1_4` | theorem | 861 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzGaussClosure.gaussRebelWordNatCount_2_4` | theorem | 863 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzGaussClosure.gaussRebelWordNatCount_3_4` | theorem | 865 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzGaussClosure.gaussRebelWordNatCount_4_4` | theorem | 867 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzGaussClosure.gaussRebelWordNatCount_1_5` | theorem | 871 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzGaussClosure.gaussRebelWordNatCount_2_5` | theorem | 873 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzGaussClosure.gaussRebelWordNatCount_3_5` | theorem | 875 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzGaussClosure.gaussRebelWordNatCount_4_5` | theorem | 877 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzGaussClosure.gaussRebelWordNatCount_5_5` | theorem | 879 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzGaussClosure.gaussRebelWordNatCount_1_6` | theorem | 883 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzGaussClosure.gaussRebelWordNatCount_2_6` | theorem | 885 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzGaussClosure.gaussRebelWordNatCount_3_6` | theorem | 887 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzGaussClosure.gaussRebelWordNatCount_4_6` | theorem | 889 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzGaussClosure.gaussRebelWordNatCount_5_6` | theorem | 891 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzGaussClosure.gaussRebelWordNatCount_6_6` | theorem | 893 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzGaussClosure.gaussRebelWordNatCount_1_7` | theorem | 897 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzGaussClosure.gaussRebelWordNatCount_2_7` | theorem | 899 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzGaussClosure.gaussRebelWordNatCount_3_7` | theorem | 901 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzGaussClosure.gaussRebelWordNatCount_4_7` | theorem | 903 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzGaussClosure.gaussRebelWordNatCount_5_7` | theorem | 905 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzGaussClosure.gaussRebelWordNatCount_6_7` | theorem | 907 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzGaussClosure.gaussRebelWordNatCount_7_7` | theorem | 909 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzGaussClosure.gaussRebelWordNatCount_1_8` | theorem | 913 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzGaussClosure.gaussRebelWordNatCount_2_8` | theorem | 915 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzGaussClosure.gaussRebelWordNatCount_3_8` | theorem | 917 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzGaussClosure.gaussRebelWordNatCount_4_8` | theorem | 919 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzGaussClosure.gaussRebelWordNatCount_5_8` | theorem | 921 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzGaussClosure.gaussRebelWordNatCount_6_8` | theorem | 923 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzGaussClosure.gaussRebelWordNatCount_7_8` | theorem | 925 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzGaussClosure.gaussRebelWordNatCount_8_8` | theorem | 927 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzGaussClosure.gaussRebelWordNatCount_1_9` | theorem | 931 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzGaussClosure.gaussRebelWordNatCount_2_9` | theorem | 933 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzGaussClosure.gaussRebelWordNatCount_3_9` | theorem | 935 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzGaussClosure.gaussRebelWordNatCount_4_9` | theorem | 937 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzGaussClosure.gaussRebelWordNatCount_5_9` | theorem | 939 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzGaussClosure.gaussRebelWordNatCount_6_9` | theorem | 941 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzGaussClosure.gaussRebelWordNatCount_7_9` | theorem | 943 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzGaussClosure.gaussRebelWordNatCount_8_9` | theorem | 945 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzGaussClosure.gaussRebelWordNatCount_9_9` | theorem | 947 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzGaussClosure.gaussRebelWordNatCount_1_10` | theorem | 951 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzGaussClosure.gaussRebelWordNatCount_2_10` | theorem | 953 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzGaussClosure.gaussRebelWordNatCount_3_10` | theorem | 955 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzGaussClosure.gaussRebelWordNatCount_4_10` | theorem | 957 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzGaussClosure.gaussRebelWordNatCount_5_10` | theorem | 959 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzGaussClosure.gaussRebelWordNatCount_6_10` | theorem | 961 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzGaussClosure.gaussRebelWordNatCount_7_10` | theorem | 963 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzGaussClosure.gaussRebelWordNatCount_8_10` | theorem | 965 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzGaussClosure.gaussRebelWordNatCount_9_10` | theorem | 967 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzGaussClosure.gaussRebelWordNatCount_10_10` | theorem | 969 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzGaussClosure.gaussRebelWordNatCount_1_11` | theorem | 973 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzGaussClosure.gaussRebelWordNatCount_2_11` | theorem | 975 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzGaussClosure.gaussRebelWordNatCount_3_11` | theorem | 977 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzGaussClosure.gaussRebelWordNatCount_4_11` | theorem | 979 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzGaussClosure.gaussRebelWordNatCount_5_11` | theorem | 981 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzGaussClosure.gaussRebelWordNatCount_6_11` | theorem | 983 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzGaussClosure.gaussRebelWordNatCount_7_11` | theorem | 985 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzGaussClosure.gaussRebelWordNatCount_8_11` | theorem | 987 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzGaussClosure.gaussRebelWordNatCount_9_11` | theorem | 989 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzGaussClosure.gaussRebelWordNatCount_10_11` | theorem | 991 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzGaussClosure.gaussRebelWordNatCount_11_11` | theorem | 993 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzGaussClosure.gaussRebelWordNatCount_1_12` | theorem | 997 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzGaussClosure.gaussRebelWordNatCount_2_12` | theorem | 999 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzGaussClosure.gaussRebelWordNatCount_3_12` | theorem | 1001 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzGaussClosure.gaussRebelWordNatCount_4_12` | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzGaussClosure.gaussRebelWordNatCount_5_12` | theorem | 1005 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzGaussClosure.gaussRebelWordNatCount_6_12` | theorem | 1007 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzGaussClosure.gaussRebelWordNatCount_7_12` | theorem | 1009 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzGaussClosure.gaussRebelWordNatCount_8_12` | theorem | 1011 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzGaussClosure.gaussRebelWordNatCount_9_12` | theorem | 1013 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzGaussClosure.gaussRebelWordNatCount_10_12` | theorem | 1015 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzGaussClosure.gaussRebelWordNatCount_11_12` | theorem | 1017 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzGaussClosure.gaussRebelWordNatCount_12_12` | theorem | 1019 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzGaussClosure.gaussRebelWordCount_1_1` | theorem | 1030 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzGaussClosure.gaussRebelWordCount_1_2` | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzGaussClosure.gaussRebelWordCount_2_2` | theorem | 1040 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzGaussClosure.gaussRebelWordCount_1_3` | theorem | 1046 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzGaussClosure.gaussRebelWordCount_2_3` | theorem | 1050 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzGaussClosure.gaussRebelWordCount_3_3` | theorem | 1054 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzGaussClosure.gaussRebelWordCount_1_4` | theorem | 1060 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzGaussClosure.gaussRebelWordCount_2_4` | theorem | 1064 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzGaussClosure.gaussRebelWordCount_3_4` | theorem | 1068 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzGaussClosure.gaussRebelWordCount_4_4` | theorem | 1072 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzGaussClosure.gaussRebelWordCount_1_5` | theorem | 1078 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzGaussClosure.gaussRebelWordCount_2_5` | theorem | 1082 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzGaussClosure.gaussRebelWordCount_3_5` | theorem | 1086 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzGaussClosure.gaussRebelWordCount_4_5` | theorem | 1090 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzGaussClosure.gaussRebelWordCount_5_5` | theorem | 1094 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzGaussClosure.gaussRebelWordCount_1_6` | theorem | 1100 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzGaussClosure.gaussRebelWordCount_2_6` | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzGaussClosure.gaussRebelWordCount_3_6` | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzGaussClosure.gaussRebelWordCount_4_6` | theorem | 1112 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzGaussClosure.gaussRebelWordCount_5_6` | theorem | 1116 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzGaussClosure.gaussRebelWordCount_6_6` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzGaussClosure.gaussRebelWordCount_1_7` | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzGaussClosure.gaussRebelWordCount_2_7` | theorem | 1130 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzGaussClosure.gaussRebelWordCount_3_7` | theorem | 1134 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzGaussClosure.gaussRebelWordCount_4_7` | theorem | 1138 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzGaussClosure.gaussRebelWordCount_5_7` | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzGaussClosure.gaussRebelWordCount_6_7` | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzGaussClosure.gaussRebelWordCount_7_7` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzGaussClosure.gaussRebelWordCount_1_8` | theorem | 1156 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzGaussClosure.gaussRebelWordCount_2_8` | theorem | 1160 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzGaussClosure.gaussRebelWordCount_3_8` | theorem | 1164 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzGaussClosure.gaussRebelWordCount_4_8` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzGaussClosure.gaussRebelWordCount_5_8` | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzGaussClosure.gaussRebelWordCount_6_8` | theorem | 1176 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzGaussClosure.gaussRebelWordCount_7_8` | theorem | 1180 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzGaussClosure.gaussRebelWordCount_8_8` | theorem | 1184 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzGaussClosure.gaussRebelWordCount_1_9` | theorem | 1190 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzGaussClosure.gaussRebelWordCount_2_9` | theorem | 1194 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzGaussClosure.gaussRebelWordCount_3_9` | theorem | 1198 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzGaussClosure.gaussRebelWordCount_4_9` | theorem | 1202 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzGaussClosure.gaussRebelWordCount_5_9` | theorem | 1206 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzGaussClosure.gaussRebelWordCount_6_9` | theorem | 1210 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzGaussClosure.gaussRebelWordCount_7_9` | theorem | 1214 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzGaussClosure.gaussRebelWordCount_8_9` | theorem | 1218 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzGaussClosure.gaussRebelWordCount_9_9` | theorem | 1222 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzGaussClosure.gaussRebelWordCount_1_10` | theorem | 1228 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzGaussClosure.gaussRebelWordCount_2_10` | theorem | 1232 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzGaussClosure.gaussRebelWordCount_3_10` | theorem | 1236 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzGaussClosure.gaussRebelWordCount_4_10` | theorem | 1240 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzGaussClosure.gaussRebelWordCount_5_10` | theorem | 1244 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzGaussClosure.gaussRebelWordCount_6_10` | theorem | 1248 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzGaussClosure.gaussRebelWordCount_7_10` | theorem | 1252 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzGaussClosure.gaussRebelWordCount_8_10` | theorem | 1256 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzGaussClosure.gaussRebelWordCount_9_10` | theorem | 1260 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzGaussClosure.gaussRebelWordCount_10_10` | theorem | 1264 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzGaussClosure.gaussRebelWordCount_1_11` | theorem | 1270 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzGaussClosure.gaussRebelWordCount_2_11` | theorem | 1274 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzGaussClosure.gaussRebelWordCount_3_11` | theorem | 1278 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzGaussClosure.gaussRebelWordCount_4_11` | theorem | 1282 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzGaussClosure.gaussRebelWordCount_5_11` | theorem | 1286 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzGaussClosure.gaussRebelWordCount_6_11` | theorem | 1290 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzGaussClosure.gaussRebelWordCount_7_11` | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzGaussClosure.gaussRebelWordCount_8_11` | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzGaussClosure.gaussRebelWordCount_9_11` | theorem | 1302 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzGaussClosure.gaussRebelWordCount_10_11` | theorem | 1306 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzGaussClosure.gaussRebelWordCount_11_11` | theorem | 1310 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzGaussClosure.gaussRebelWordCount_1_12` | theorem | 1316 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzGaussClosure.gaussRebelWordCount_2_12` | theorem | 1320 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzGaussClosure.gaussRebelWordCount_3_12` | theorem | 1324 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzGaussClosure.gaussRebelWordCount_4_12` | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzGaussClosure.gaussRebelWordCount_5_12` | theorem | 1332 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzGaussClosure.gaussRebelWordCount_6_12` | theorem | 1336 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzGaussClosure.gaussRebelWordCount_7_12` | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzGaussClosure.gaussRebelWordCount_8_12` | theorem | 1344 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzGaussClosure.gaussRebelWordCount_9_12` | theorem | 1348 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzGaussClosure.gaussRebelWordCount_10_12` | theorem | 1352 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzGaussClosure.gaussRebelWordCount_11_12` | theorem | 1356 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzGaussClosure.gaussRebelWordCount_12_12` | theorem | 1360 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzGaussClosure.gaussRebelWordCount_edge_L0_k0` | theorem | 1366 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzGaussClosure.gaussRebelWordSet_one_zero` | theorem | 1371 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzGaussClosure.gaussRebelWordCount_edge_L1_k0` | theorem | 1382 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzGaussClosure.parityVectorResidue` | def | 1394 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzGaussClosure.parityVectorResidue_injective` | theorem | 1398 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzGaussClosure.parityVectorResidue_surjective` | theorem | 1414 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzGaussClosure.exists_parityWord_eq_of_length` | theorem | 1422 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzGaussClosure.parityWord_gaussCanonicalResidue` | theorem | 1434 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzGaussClosure.mem_realizedParityWords_iff` | theorem | 1447 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzGaussClosure.mem_gaussRebelWordSet_iff` | theorem | 1463 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_2` | theorem | 1477 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_4` | theorem | 1481 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_4` | theorem | 1485 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_5` | theorem | 1489 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_5` | theorem | 1493 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_6` | theorem | 1497 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_6` | theorem | 1501 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_7` | theorem | 1505 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_7` | theorem | 1509 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzGaussClosure.gaussRebelWordSet_empty_3_7` | theorem | 1513 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_8` | theorem | 1517 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_8` | theorem | 1521 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzGaussClosure.gaussRebelWordSet_empty_3_8` | theorem | 1525 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzGaussClosure.gaussRebelWordSet_empty_4_8` | theorem | 1529 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_9` | theorem | 1533 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_9` | theorem | 1537 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzGaussClosure.gaussRebelWordSet_empty_3_9` | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzGaussClosure.gaussRebelWordSet_empty_4_9` | theorem | 1545 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_10` | theorem | 1549 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_10` | theorem | 1553 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzGaussClosure.gaussRebelWordSet_empty_3_10` | theorem | 1557 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzGaussClosure.gaussRebelWordSet_empty_4_10` | theorem | 1561 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_11` | theorem | 1565 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_11` | theorem | 1569 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzGaussClosure.gaussRebelWordSet_empty_3_11` | theorem | 1573 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzGaussClosure.gaussRebelWordSet_empty_4_11` | theorem | 1577 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzGaussClosure.gaussRebelWordSet_empty_1_12` | theorem | 1581 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzGaussClosure.gaussRebelWordSet_empty_2_12` | theorem | 1585 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzGaussClosure.gaussRebelWordSet_empty_3_12` | theorem | 1589 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzGaussClosure.gaussRebelWordSet_empty_4_12` | theorem | 1593 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzGaussClosure.FiniteSupportNonTrapping` | abbrev | 1614 | propext, Quot.sound |
| 290 | `CollatzGaussClosure.not_isRebelWord_parityWord_iff` | theorem | 1623 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzGaussClosure.eventually_not_isRebelWord_parityWord` | theorem | 1629 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzGaussClosure.eventually_nonrebel_growth_of_nonTrapping` | theorem | 1650 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzGaussClosure.correction_lower_bound_of_le_orbit` | theorem | 1663 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzGaussClosure.minimalCounterexample_eventually_nonrebel_correction` | theorem | 1676 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzGaussClosure.minimalCounterexample_rebelSteps_finite` | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzGaussClosure.minimalCounterexample_rebelSteps_not_infinite` | theorem | 1705 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzGaussClosure.minimalCounterexample_correctedNonrebelSteps_infinite` | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzGaussClosure.minimalCounterexample_nonrebelSteps_infinite` | theorem | 1731 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzGaussClosure.acceleratedOrbit_succ_apply` | theorem | 1747 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzGaussClosure.acceleratedOrbit_one` | theorem | 1751 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzGaussClosure.acceleratedOrbit_add` | theorem | 1755 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzGaussClosure.acceleratedStep_of_even` | theorem | 1760 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzGaussClosure.acceleratedStep_of_odd` | theorem | 1764 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzGaussClosure.acceleratedStep_pos` | theorem | 1769 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzGaussClosure.acceleratedOrbit_pos` | theorem | 1779 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzGaussClosure.acceleratedStep_zero` | theorem | 1787 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzGaussClosure.acceleratedStep_one` | theorem | 1790 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzGaussClosure.acceleratedStep_two` | theorem | 1793 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzGaussClosure.acceleratedOrbit_zero_start` | theorem | 1796 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzGaussClosure.acceleratedOrbit_two_one` | theorem | 1802 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzGaussClosure.ReachesOne` | abbrev | 1812 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzGaussClosure.NeverReachesOne` | abbrev | 1815 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzGaussClosure.reachesOneFuel` | def | 1818 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzGaussClosure.reachesOne_of_reachesOneFuel` | theorem | 1822 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzGaussClosure.reachesOneFuel_all_1_256` | theorem | 1840 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzGaussClosure.reachesOneFuel_all_257_256` | theorem | 1845 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzGaussClosure.reachesOneFuel_all_513_256` | theorem | 1850 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzGaussClosure.reachesOneFuel_all_769_256` | theorem | 1855 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzGaussClosure.reachesOneFuel_all_1025_256` | theorem | 1860 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzGaussClosure.reachesOneFuel_all_1281_256` | theorem | 1865 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzGaussClosure.reachesOneFuel_all_1537_256` | theorem | 1870 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzGaussClosure.reachesOneFuel_all_1793_256` | theorem | 1875 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzGaussClosure.reachesOneFuel_all_2049_256` | theorem | 1880 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzGaussClosure.reachesOneFuel_all_2305_256` | theorem | 1885 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzGaussClosure.reachesOneFuel_all_2561_256` | theorem | 1890 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzGaussClosure.reachesOneFuel_all_2817_256` | theorem | 1895 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzGaussClosure.reachesOneFuel_all_3073_256` | theorem | 1900 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzGaussClosure.reachesOneFuel_all_3329_256` | theorem | 1905 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzGaussClosure.reachesOneFuel_all_3585_256` | theorem | 1910 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzGaussClosure.reachesOneFuel_all_3841_256` | theorem | 1915 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzGaussClosure.reachesOne_of_mem_fuel_chunk` | theorem | 1920 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzGaussClosure.reachesOne_of_pos_of_le_4096` | theorem | 1928 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzGaussClosure.reachesOne_iff_exists` | theorem | 1984 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzGaussClosure.neverReachesOne_iff_forall_orbit_ne_one` | theorem | 1987 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzGaussClosure.neverReachesOne_zero` | theorem | 1996 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzGaussClosure.reachesOne_of_orbit_eq_one` | theorem | 2002 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzGaussClosure.reachesOne_of_tail` | theorem | 2006 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzGaussClosure.neverReachesOne_tail` | theorem | 2012 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzGaussClosure.neverReachesOne_of_orbit_eq` | theorem | 2017 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzGaussClosure.reachesOne_one` | theorem | 2023 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzGaussClosure.reachesOne_two` | theorem | 2025 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzGaussClosure.reachesOne_step` | theorem | 2029 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzGaussClosure.reachesOne_orbit` | theorem | 2043 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzGaussClosure.reachesOne_tail_iff` | theorem | 2052 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzGaussClosure.neverReachesOne_tail_iff` | theorem | 2060 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzGaussClosure.reachesOne_of_orbit_eq_two` | theorem | 2065 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzGaussClosure.reachesOne_of_orbit_eq_one_or_two` | theorem | 2070 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzGaussClosure.reachesOne_of_orbit_lt_three` | theorem | 2077 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzGaussClosure.exists_pos_orbit_lt_of_reachesOne` | theorem | 2085 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzGaussClosure.neverReachesOne_of_forall_le_orbit` | theorem | 2099 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzGaussClosure.minimalCounterexample_4097_le` | theorem | 2112 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzGaussClosure.minimalCounterexample_thirteen_le_size` | theorem | 2130 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzGaussClosure.DefinitiveRebelBranch` | abbrev | 2145 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzGaussClosure.CompensatedOscillatingBranch` | abbrev | 2151 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzGaussClosure.minimal_counterexample_dichotomy` | theorem | 2158 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzGaussClosure.no_definitive_rebel_branch_of_nonTrapping` | theorem | 2190 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzGaussClosure.NonreachingFromThree` | abbrev | 2222 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzGaussClosure.minimalNonreaching` | def | 2228 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzGaussClosure.minimalNonreaching_spec` | theorem | 2232 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzGaussClosure.minimalNonreaching_three_le` | theorem | 2237 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzGaussClosure.minimalNonreaching_neverReachesOne` | theorem | 2241 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzGaussClosure.not_nonreachingFromThree_of_lt_minimal` | theorem | 2245 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzGaussClosure.minimalNonreaching_le_of_nonreaching` | theorem | 2250 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzGaussClosure.minimalNonreaching_le_orbit` | theorem | 2259 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzGaussClosure.reachesOne_of_lt_minimalNonreaching` | theorem | 2274 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzGaussClosure.minimalNonreaching_isMinimalCounterexample` | theorem | 2282 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzGaussClosure.exists_minimalCounterexample_of_nonreaching` | theorem | 2294 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzGaussClosure.OscillatingNonCompensation` | abbrev | 2303 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzGaussClosure.no_minimal_counterexample_of_bridge` | theorem | 2310 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzGaussClosure.collatz_reaches_one_of_bridge` | theorem | 2323 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzGaussClosure.GaussInShell` | abbrev | 2347 | propext, Quot.sound |
| 372 | `CollatzGaussClosure.not_gaussInShell_of_set_empty` | theorem | 2352 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzGaussClosure.gaussRebelWordSet_two_empty_of_bounds` | theorem | 2362 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzGaussClosure.gaussRebelWordSet_three_empty_of_bounds` | theorem | 2376 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzGaussClosure.gaussRebelWordSet_four_empty_of_bounds` | theorem | 2387 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzGaussClosure.finiteSupportCutoff` | def | 2398 | — |
| 377 | `CollatzGaussClosure.no_rebel_shell_of_finiteSupportCutoff` | theorem | 2403 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzGaussClosure.gaussRebelWordSet_nonempty_at_twelve_of_five_le` | theorem | 2420 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzGaussClosure.FiniteSupportCompatibilityThrough12` | abbrev | 2447 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzGaussClosure.finiteSupportCompatibilityThrough12` | theorem | 2453 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzGaussClosure.reachesOneFuel_bounded_sound` | theorem | 2473 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzGaussClosure.reachesOneFuel_bounded_of_mem_fuel_chunk` | theorem | 2489 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzGaussClosure.reachesOneFuel_sharp_3711` | theorem | 2504 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzGaussClosure.exists_hit_time_le_150_of_pos_of_le_4096` | theorem | 2516 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzGaussClosure.NoCompensatedDropWindow` | abbrev | 2575 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzGaussClosure.noCompensatedDropWindow_implies_oscillatingNonCompensation` | theorem | 2581 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzGaussClosure.oscillatingNonCompensation_of_noCompensatedDropWindow` | theorem | 2590 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzGaussClosure.collatz_of_single_nonTrapping_and_noCompWindow` | theorem | 2596 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzGaussClosure.exists_nonCompensatedDropWindow_of_three_le_le_4096` | theorem | 2605 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzGaussClosure.weightedOddTerm` | def | 2642 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzGaussClosure.weightedOddSum` | def | 2648 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzGaussClosure.cycleOdds_lt_of_odd_of_lt` | theorem | 2652 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzGaussClosure.weightedOddTerm_succ_of_even` | theorem | 2662 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzGaussClosure.weightedOddTerm_succ_of_odd` | theorem | 2668 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzGaussClosure.weightedOddTerm_succ_self_of_odd` | theorem | 2683 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzGaussClosure.weightedOddTerm_succ_self_of_even` | theorem | 2692 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzGaussClosure.weightedOddSum_succ_of_even` | theorem | 2698 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzGaussClosure.weightedOddSum_succ_of_odd` | theorem | 2712 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzGaussClosure.cycleCorrection_eq_weighted_odd_sum` | theorem | 2731 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzGaussClosure.cycleCorrection_mul_two_pow_le_geometric` | theorem | 2744 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzGaussClosure.cycleCorrection_le_truncated_geometric` | theorem | 2759 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzGaussClosure.two_pow_le_cycleCorrection_succ_of_odd` | theorem | 2765 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzGaussClosure.two_pow_pred_le_cycleCorrection_of_odd_last` | theorem | 2772 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzGaussClosure.cycleOdds_add_of_even_tail` | theorem | 2779 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzGaussClosure.cycleCorrection_add_of_even_tail` | theorem | 2791 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzGaussClosure.cycleCorrection_add_of_range_even_tail` | theorem | 2803 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzGaussClosure.cycleCorrection_le_geometric_window` | theorem | 2809 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzGaussClosure.cycleCorrection_odd_last_step` | theorem | 2815 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzGaussClosure.cycleCorrection_freeze_on_even_tail` | theorem | 2821 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzGaussClosure.affine_identity_even_tail` | theorem | 2832 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzGaussClosure.minimalCounterexample_no_even_tail_drop_window` | theorem | 2841 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzGaussClosure.odd_pow_modEq_two_pow_succ` | theorem | 2863 | propext, Quot.sound |
| 413 | `CollatzGaussClosure.three_sq_modEq_eight` | theorem | 2881 | propext |
| 414 | `CollatzGaussClosure.three_pow_two_pow_sub_two_modEq` | theorem | 2885 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzGaussClosure.three_pow_two_pow_sub_two_not_modEq_two` | theorem | 2897 | propext |
| 416 | `CollatzGaussClosure.nonCompensationCritical` | def | 2913 | propext |
| 417 | `CollatzGaussClosure.gap_pos_of_not_isRebelWord` | theorem | 2917 | propext |
| 418 | `CollatzGaussClosure.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le` | theorem | 2923 | propext |
| 419 | `CollatzGaussClosure.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le_of_not_rebel` | theorem | 2932 | propext |
| 420 | `CollatzGaussClosure.boolWords` | def | 2940 | — |
| 421 | `CollatzGaussClosure.mem_boolWords_iff` | theorem | 2945 | propext, Classical.choice, Quot.sound |
| 422 | `CollatzGaussClosure.natListMax` | def | 2968 | — |
| 423 | `CollatzGaussClosure.le_natListMax` | theorem | 2971 | propext |
| 424 | `CollatzGaussClosure.natListMax_le` | theorem | 2976 | propext |
| 425 | `CollatzGaussClosure.nonRebelCorrection` | def | 2986 | propext |
| 426 | `CollatzGaussClosure.nonRebelCritical` | def | 2990 | propext |
| 427 | `CollatzGaussClosure.wordMetrics` | def | 2994 | propext |
| 428 | `CollatzGaussClosure.pairMax` | def | 2998 | — |
| 429 | `CollatzGaussClosure.maxWordMetrics` | def | 3002 | propext |
| 430 | `CollatzGaussClosure.maxWordCorrection` | def | 3006 | propext |
| 431 | `CollatzGaussClosure.maxNonCompensationCritical` | def | 3010 | propext |
| 432 | `CollatzGaussClosure.le_pairFoldMax_left` | theorem | 3014 | propext |
| 433 | `CollatzGaussClosure.le_pairFoldMax_right` | theorem | 3026 | propext |
| 434 | `CollatzGaussClosure.nonRebelCorrection_le_maxWordCorrection` | theorem | 3038 | propext, Quot.sound |
| 435 | `CollatzGaussClosure.wordCorrection_le_maxWordCorrection_of_not_rebel` | theorem | 3043 | propext, Quot.sound |
| 436 | `CollatzGaussClosure.nonRebelCritical_le_maxNonCompensationCritical` | theorem | 3050 | propext, Quot.sound |
| 437 | `CollatzGaussClosure.nonCompensationCritical_le_maxNonCompensationCritical` | theorem | 3055 | propext, Quot.sound |
| 438 | `CollatzGaussClosure.maxWordMetrics_0` | theorem | 3070 | propext |
| 439 | `CollatzGaussClosure.maxWordMetrics_1` | theorem | 3073 | propext |
| 440 | `CollatzGaussClosure.maxWordMetrics_2` | theorem | 3076 | propext |
| 441 | `CollatzGaussClosure.maxWordMetrics_3` | theorem | 3079 | propext |
| 442 | `CollatzGaussClosure.maxWordMetrics_4` | theorem | 3082 | propext |
| 443 | `CollatzGaussClosure.maxWordMetrics_5` | theorem | 3085 | propext |
| 444 | `CollatzGaussClosure.maxWordMetrics_6` | theorem | 3088 | propext |
| 445 | `CollatzGaussClosure.maxWordMetrics_7` | theorem | 3091 | propext |
| 446 | `CollatzGaussClosure.maxWordMetrics_8` | theorem | 3094 | propext |
| 447 | `CollatzGaussClosure.maxWordMetrics_9` | theorem | 3097 | propext |
| 448 | `CollatzGaussClosure.maxWordMetrics_10` | theorem | 3100 | propext |
| 449 | `CollatzGaussClosure.maxWordMetrics_11` | theorem | 3103 | propext |
| 450 | `CollatzGaussClosure.maxWordMetrics_12` | theorem | 3106 | propext |
| 451 | `CollatzGaussClosure.uniform_euler_drop_criterion` | theorem | 3114 | propext, Classical.choice, Quot.sound |
| 452 | `CollatzGaussClosure.minimalCounterexample_euler_contradiction` | theorem | 3127 | propext, Classical.choice, Quot.sound |
| 453 | `CollatzGaussClosure.uniform_large_n_compensation_band` | theorem | 3137 | propext, Classical.choice, Quot.sound |
| 454 | `CollatzGaussClosure.uniform_large_n_compensation_band_even_tail` | theorem | 3164 | propext, Classical.choice, Quot.sound |
| 455 | `CollatzGaussClosure.ReachesOneWithin24` | abbrev | 3203 | propext, Classical.choice, Quot.sound |
| 456 | `CollatzGaussClosure.reachesOneWithin24_of_reachesOneFuel` | theorem | 3207 | propext, Classical.choice, Quot.sound |
| 457 | `CollatzGaussClosure.reachesOne_of_reachesOneWithin24` | theorem | 3212 | propext, Classical.choice, Quot.sound |
| 458 | `CollatzGaussClosure.reachesOneWithin24_mono` | theorem | 3218 | propext, Classical.choice, Quot.sound |
| 459 | `CollatzGaussClosure.reachesOneWithin24_of_mem_fuel_chunk` | theorem | 3225 | propext, Classical.choice, Quot.sound |
| 460 | `CollatzGaussClosure.reachesOne_of_mem_fuel_chunk_24` | theorem | 3233 | propext, Classical.choice, Quot.sound |
| 461 | `CollatzGaussClosure.reachesOneWithin24_150_of_pos_of_le_4096` | theorem | 3241 | propext, Classical.choice, Quot.sound |
| 462 | `CollatzGaussClosure.tower24_reachesOne_of_pos_of_le_4096` | theorem | 3246 | propext, Classical.choice, Quot.sound |
| 463 | `CollatzGaussClosure.tower24_minimalCounterexample_4097_le` | theorem | 3251 | propext, Classical.choice, Quot.sound |
| 464 | `CollatzGaussClosure.tower24_minimalCounterexample_thirteen_le_size` | theorem | 3256 | propext, Classical.choice, Quot.sound |
| 465 | `CollatzGaussClosure.tower24_minimalCounterexample_range_and_size` | theorem | 3261 | propext, Classical.choice, Quot.sound |
| 466 | `CollatzGaussClosure.collatz_master_theorem_24` | theorem | 3267 | propext, Classical.choice, Quot.sound |
| 467 | `CollatzGaussClosure.no_minimalCounterexample_24` | theorem | 3274 | propext, Classical.choice, Quot.sound |
| 468 | `CollatzGaussClosure.odd_three_pow_mul_two_pow_succ_sub_one` | theorem | 3287 | propext, Classical.choice, Quot.sound |
| 469 | `CollatzGaussClosure.acceleratedOrbit_two_pow_add_sub_one` | theorem | 3299 | propext, Classical.choice, Quot.sound |
| 470 | `CollatzGaussClosure.uniform_acceleratedOrbit_two_pow_sub_one` | theorem | 3319 | propext, Classical.choice, Quot.sound |
| 471 | `CollatzGaussClosure.parityWord_two_pow_sub_one` | theorem | 3326 | propext, Classical.choice, Quot.sound |
| 472 | `CollatzGaussClosure.gaussCanonicalResidue_replicate_true` | theorem | 3342 | propext, Classical.choice, Quot.sound |
| 473 | `CollatzGaussClosure.uniform_all_true_escape_for_any_L` | theorem | 3353 | propext, Classical.choice, Quot.sound |
| 474 | `CollatzGaussClosure.gaussCanonicalResidue_replicate_true_ge_two_pow` | theorem | 3375 | propext, Classical.choice, Quot.sound |
| 475 | `CollatzGaussClosure.odd_pow_critical_modEq_two_pow_succ` | theorem | 3392 | propext, Classical.choice, Quot.sound |
| 476 | `CollatzGaussClosure.three_pow_critical_modEq` | theorem | 3430 | propext, Classical.choice, Quot.sound |
| 477 | `CollatzGaussClosure.three_pow_two_pow_sub_three_modEq` | theorem | 3445 | propext, Classical.choice, Quot.sound |
| 478 | `CollatzGaussClosure.three_pow_critical_not_modEq_three` | theorem | 3450 | propext |
| 479 | `CollatzGaussClosure.three_pow_inj_mod_pow2_modEq` | theorem | 3455 | propext, Classical.choice, Quot.sound |
| 480 | `CollatzGaussClosure.three_pow_inj_mod_pow2` | theorem | 3546 | propext, Classical.choice, Quot.sound |
| 481 | `CollatzGaussClosure.three_pow_inj_mod_pow2_mod` | theorem | 3552 | propext, Classical.choice, Quot.sound |
| 482 | `CollatzGaussClosure.three_pow_not_modEq_one_of_pos_of_lt` | theorem | 3558 | propext, Classical.choice, Quot.sound |
| 483 | `CollatzGaussClosure.three_pow_maximal_order_mod_pow2` | theorem | 3568 | propext, Classical.choice, Quot.sound |
| 484 | `CollatzGaussClosure.three_pow_critical_not_modEq_one` | theorem | 3576 | propext, Classical.choice, Quot.sound |
| 485 | `CollatzGaussClosure.gauss_eq_or_eq_add_of_modEq` | theorem | 3591 | propext, Classical.choice, Quot.sound |
| 486 | `CollatzGaussClosure.gaussCanonicalResidue_snoc_modEq` | theorem | 3614 | propext, Classical.choice, Quot.sound |
| 487 | `CollatzGaussClosure.gaussCanonicalResidue_snoc_eq_or_eq_add` | theorem | 3661 | propext, Classical.choice, Quot.sound |
| 488 | `CollatzGaussClosure.gaussCanonicalResidue_snoc_eq_self_iff` | theorem | 3672 | propext, Classical.choice, Quot.sound |
| 489 | `CollatzGaussClosure.gaussCanonicalResidue_snoc_update` | theorem | 3696 | propext, Classical.choice, Quot.sound |
| 490 | `CollatzGaussClosure.gaussCanonicalResidue_snoc_false` | theorem | 3711 | propext, Classical.choice, Quot.sound |
| 491 | `CollatzGaussClosure.gaussCanonicalResidue_snoc_true_congr` | theorem | 3724 | propext, Classical.choice, Quot.sound |
| 492 | `CollatzGaussClosure.gaussCanonicalResidue_snoc_true_eq_self_iff` | theorem | 3732 | propext, Classical.choice, Quot.sound |
| 493 | `CollatzGaussClosure.audit_critical_formula_k3_false` | theorem | 3749 | propext |
| 494 | `CollatzGaussClosure.audit_full_order_factor_same_modulus_k4_false` | theorem | 3754 | propext |
| 495 | `CollatzGaussClosure.audit_shifted_critical_factor_k3` | theorem | 3759 | propext |
| 496 | `CollatzGaussClosure.audit_gauss_true_false_residue` | theorem | 3764 | propext, Classical.choice, Quot.sound |
| 497 | `CollatzGaussClosure.audit_gauss_true_false_snoc_false` | theorem | 3772 | propext, Classical.choice, Quot.sound |
| 498 | `CollatzGaussClosure.audit_gauss_true_false_snoc_true` | theorem | 3780 | propext, Classical.choice, Quot.sound |
| 499 | `CollatzGaussClosure.audit_gauss_true_false_next_orbit` | theorem | 3788 | propext, Classical.choice, Quot.sound |
| 500 | `CollatzGaussClosure.audit_all_true_residue_k3` | theorem | 3793 | propext, Classical.choice, Quot.sound |
| 501 | `CollatzGaussClosure.audit_all_true_escape_weakening_k_eq_L` | theorem | 3801 | propext, Classical.choice, Quot.sound |
| 502 | `CollatzGaussClosure.audit_euler_band_requires_nonDrop` | theorem | 3806 | propext, Classical.choice, Quot.sound |
| 503 | `CollatzGaussClosure.audit_even_tail_band_requires_nonDrop` | theorem | 3817 | propext, Classical.choice, Quot.sound |
| 504 | `CollatzGaussClosure.parityVector_add` | theorem | 3838 | propext, Classical.choice, Quot.sound |
| 505 | `CollatzGaussClosure.gaussCanonicalResidue_append_eq_self_iff` | theorem | 3844 | propext, Classical.choice, Quot.sound |
| 506 | `CollatzGaussClosure.gaussCanonicalResidue_append_eq_iff` | theorem | 3884 | propext, Classical.choice, Quot.sound |
| 507 | `CollatzGaussClosure.level25_size_eq_of_shell` | theorem | 3909 | propext, Classical.choice, Quot.sound |
| 508 | `CollatzGaussClosure.level25_size_eq_iff_shell` | theorem | 3917 | propext, Classical.choice, Quot.sound |
| 509 | `CollatzGaussClosure.level25_size_ne_iff_not_shell` | theorem | 3930 | propext, Classical.choice, Quot.sound |
| 510 | `CollatzGaussClosure.level25_le_of_dvd` | theorem | 3935 | propext |
| 511 | `CollatzGaussClosure.level25_not_dvd_of_pos_of_lt` | theorem | 3939 | propext, Quot.sound |
| 512 | `CollatzGaussClosure.level25_two_pow_le_of_dvd_add_one` | theorem | 3947 | propext, Quot.sound |
| 513 | `CollatzGaussClosure.level25_eq_of_dvd_of_le` | theorem | 3953 | propext |
| 514 | `CollatzGaussClosure.level25_not_two_pow_dvd_add_one_of_lt` | theorem | 3959 | propext, Quot.sound |
| 515 | `CollatzGaussClosure.level25_int_not_dvd_of_pos_of_lt` | theorem | 3966 | propext, Classical.choice, Quot.sound |
| 516 | `CollatzGaussClosure.level25_int_affine_of_nat` | theorem | 3974 | propext |
| 517 | `CollatzGaussClosure.level25_affine_identity_int` | theorem | 3980 | propext, Classical.choice, Quot.sound |
| 518 | `CollatzGaussClosure.level25_correctionCap_cast` | theorem | 3989 | propext |
| 519 | `CollatzGaussClosure.level25_affineGap_cast` | theorem | 3997 | propext |
| 520 | `CollatzGaussClosure.level25_two_pow_sub_mul` | theorem | 4003 | propext |
| 521 | `CollatzGaussClosure.level25_audit_shell_equivalence_needs_positive_L` | theorem | 4009 | propext, Quot.sound |
| 522 | `CollatzGaussClosure.level25_audit_shell_needs_lower_bound` | theorem | 4014 | propext, Quot.sound |
| 523 | `CollatzGaussClosure.level25_audit_shell_needs_upper_bound` | theorem | 4019 | propext, Quot.sound |
| 524 | `CollatzGaussClosure.level25_audit_divisor_bound_needs_positive_dividend` | theorem | 4024 | propext |
| 525 | `CollatzGaussClosure.level25_audit_power_bound_must_be_strict` | theorem | 4029 | propext |
| 526 | `CollatzGaussClosure.gaussCanonicalResidue_parityWord_mod` | theorem | 4039 | propext, Classical.choice, Quot.sound |
| 527 | `CollatzGaussClosure.parityWord_eq_parityWord_iff_modEq` | theorem | 4062 | propext, Classical.choice, Quot.sound |
| 528 | `CollatzGaussClosure.parityWord_injective_of_lt_two_pow` | theorem | 4088 | propext, Classical.choice, Quot.sound |
| 529 | `CollatzGaussClosure.parityWord_eq_iff_modEq_gaussCanonicalResidue` | theorem | 4095 | propext, Classical.choice, Quot.sound |
| 530 | `CollatzGaussClosure.parityWord_add` | theorem | 4114 | propext, Classical.choice, Quot.sound |
| 531 | `CollatzGaussClosure.parityWord_double_iff_modEq_orbit` | theorem | 4132 | propext, Classical.choice, Quot.sound |
| 532 | `CollatzGaussClosure.acceleratedOrbit_eq_of_parityWord` | theorem | 4143 | propext, Classical.choice, Quot.sound |
| 533 | `CollatzGaussClosure.parityWord_zero_three` | theorem | 4200 | propext, Classical.choice, Quot.sound |
| 534 | `CollatzGaussClosure.parityWord_eight_three` | theorem | 4204 | propext, Classical.choice, Quot.sound |
| 535 | `CollatzGaussClosure.gaussCanonicalResidue_parityWord_eight_three` | theorem | 4208 | propext, Classical.choice, Quot.sound |
| 536 | `CollatzGaussClosure.parityWord_unbounded_injectivity_counterexample` | theorem | 4212 | propext, Classical.choice, Quot.sound |
| 537 | `CollatzGaussClosure.not_gaussCanonicalResidue_parityWord_eq_self_unbounded` | theorem | 4216 | propext, Classical.choice, Quot.sound |
| 538 | `CollatzGaussClosure.parityWord_add_25` | theorem | 4234 | propext, Classical.choice, Quot.sound |
| 539 | `CollatzGaussClosure.cycleCorrection_add_two_pow_le_three_pow_25` | theorem | 4247 | propext, Classical.choice, Quot.sound |
| 540 | `CollatzGaussClosure.two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25` | theorem | 4262 | propext, Classical.choice, Quot.sound |
| 541 | `CollatzGaussClosure.two_pow_mul_orbit_add_one_le_25` | theorem | 4290 | propext, Classical.choice, Quot.sound |
| 542 | `CollatzGaussClosure.not_lt_two_pow_of_parityWord_append_replicate_true_25` | theorem | 4306 | propext, Classical.choice, Quot.sound |
| 543 | `CollatzGaussClosure.two_pow_le_gaussCanonicalResidue_append_replicate_true_25` | theorem | 4344 | propext, Classical.choice, Quot.sound |
| 544 | `CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_size_ne_strong_25` | theorem | 4355 | propext, Classical.choice, Quot.sound |
| 545 | `CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_size_ne_25` | theorem | 4365 | propext, Classical.choice, Quot.sound |
| 546 | `CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_not_mem_shell_25` | theorem | 4373 | propext, Classical.choice, Quot.sound |
| 547 | `CollatzGaussClosure.audit_suffix_escape_weakening_k0_zero_L2_25` | theorem | 4384 | propext, Classical.choice, Quot.sound |
| 548 | `CollatzGaussClosure.periodicBlockRepeat` | def | 4401 | — |
| 549 | `CollatzGaussClosure.periodicPrefix` | def | 4405 | — |
| 550 | `CollatzGaussClosure.foldl_wordNext_snd_periodic` | theorem | 4408 | propext |
| 551 | `CollatzGaussClosure.wordCorrection_append_periodic` | theorem | 4420 | propext, Classical.choice, Quot.sound |
| 552 | `CollatzGaussClosure.periodicBlockRepeat_nil` | theorem | 4429 | — |
| 553 | `CollatzGaussClosure.periodicBlockRepeat_succ` | theorem | 4432 | — |
| 554 | `CollatzGaussClosure.periodicBlockRepeat_length` | theorem | 4435 | propext |
| 555 | `CollatzGaussClosure.periodicBlockRepeat_count` | theorem | 4442 | propext |
| 556 | `CollatzGaussClosure.periodicBlockRepeat_correction_add` | theorem | 4450 | propext, Classical.choice, Quot.sound |
| 557 | `CollatzGaussClosure.periodicBlockRepeat_append_residue_dvd` | theorem | 4475 | propext, Classical.choice, Quot.sound |
| 558 | `CollatzGaussClosure.periodicPrefix_length` | theorem | 4563 | propext |
| 559 | `CollatzGaussClosure.periodicPrefix_residue_dvd` | theorem | 4570 | propext, Classical.choice, Quot.sound |
| 560 | `CollatzGaussClosure.periodicPrefix_residue_eq_bound` | theorem | 4591 | propext, Classical.choice, Quot.sound |
| 561 | `CollatzGaussClosure.periodicPrefix_residue_add_eq` | theorem | 4604 | propext, Classical.choice, Quot.sound |
| 562 | `CollatzGaussClosure.periodicPrefix_residue_eq_inj` | theorem | 4623 | propext, Classical.choice, Quot.sound |
| 563 | `CollatzGaussClosure.periodicPrefix_shell_escape` | theorem | 4640 | propext, Classical.choice, Quot.sound |
| 564 | `CollatzGaussClosure.periodicPrefix_mem_own_shell` | theorem | 4655 | propext, Classical.choice, Quot.sound |
| 565 | `CollatzGaussClosure.periodicPrefix_size` | theorem | 4676 | propext, Classical.choice, Quot.sound |
| 566 | `CollatzGaussClosure.periodicBlockRepeat_isRebel` | theorem | 4692 | propext |
| 567 | `CollatzGaussClosure.periodicPrefixData_TT` | theorem | 4703 | propext, Classical.choice, Quot.sound |
| 568 | `CollatzGaussClosure.periodicPrefixData_TTF` | theorem | 4713 | propext, Quot.sound |
| 569 | `CollatzGaussClosure.periodicPrefixData_TFT` | theorem | 4724 | propext, Quot.sound |
| 570 | `CollatzGaussClosure.periodicPrefixData_FTT` | theorem | 4735 | propext, Quot.sound |
| 571 | `CollatzGaussClosure.periodicPrefix_TT_residue_dvd` | theorem | 4746 | propext, Classical.choice, Quot.sound |
| 572 | `CollatzGaussClosure.periodicPrefix_TTF_residue_dvd` | theorem | 4751 | propext, Classical.choice, Quot.sound |
| 573 | `CollatzGaussClosure.periodicPrefix_TFT_residue_dvd` | theorem | 4756 | propext, Classical.choice, Quot.sound |
| 574 | `CollatzGaussClosure.periodicPrefix_FTT_residue_dvd` | theorem | 4761 | propext, Classical.choice, Quot.sound |
| 575 | `CollatzGaussClosure.periodicPrefix_TT_add_one` | theorem | 4766 | propext, Classical.choice, Quot.sound |
| 576 | `CollatzGaussClosure.periodicPrefix_TTF_add_five` | theorem | 4773 | propext, Classical.choice, Quot.sound |
| 577 | `CollatzGaussClosure.periodicPrefix_TFT_add_seven` | theorem | 4779 | propext, Classical.choice, Quot.sound |
| 578 | `CollatzGaussClosure.periodicPrefix_FTT_add_ten` | theorem | 4785 | propext, Classical.choice, Quot.sound |
| 579 | `CollatzGaussClosure.periodicPrefix_TT_shell_escape` | theorem | 4791 | propext, Classical.choice, Quot.sound |
| 580 | `CollatzGaussClosure.periodicPrefix_TTF_shell_escape` | theorem | 4796 | propext, Classical.choice, Quot.sound |
| 581 | `CollatzGaussClosure.periodicPrefix_TFT_shell_escape` | theorem | 4801 | propext, Classical.choice, Quot.sound |
| 582 | `CollatzGaussClosure.periodicPrefix_FTT_shell_escape` | theorem | 4806 | propext, Classical.choice, Quot.sound |
| 583 | `CollatzGaussClosure.periodicPrefix_TT_size` | theorem | 4811 | propext, Classical.choice, Quot.sound |
| 584 | `CollatzGaussClosure.periodicPrefix_TTF_size` | theorem | 4817 | propext, Classical.choice, Quot.sound |
| 585 | `CollatzGaussClosure.periodicPrefix_TFT_size` | theorem | 4823 | propext, Classical.choice, Quot.sound |
| 586 | `CollatzGaussClosure.periodicPrefix_FTT_size` | theorem | 4829 | propext, Classical.choice, Quot.sound |
| 587 | `CollatzGaussClosure.periodicBlockRepeat_TT_isRebel` | theorem | 4835 | propext |
| 588 | `CollatzGaussClosure.periodicBlockRepeat_TTF_isRebel` | theorem | 4839 | propext |
| 589 | `CollatzGaussClosure.periodicBlockRepeat_TFT_isRebel` | theorem | 4843 | propext |
| 590 | `CollatzGaussClosure.periodicBlockRepeat_FTT_isRebel` | theorem | 4847 | propext |
| 591 | `CollatzGaussClosure.periodic_residue_eq_of_add_eq` | theorem | 4852 | propext, Quot.sound |
| 592 | `CollatzGaussClosure.audit_periodic_TTF_k0` | theorem | 4856 | propext, Classical.choice, Quot.sound |
| 593 | `CollatzGaussClosure.audit_periodic_TTF_k1` | theorem | 4864 | propext, Classical.choice, Quot.sound |
| 594 | `CollatzGaussClosure.audit_periodic_TTF_k2` | theorem | 4872 | propext, Classical.choice, Quot.sound |
| 595 | `CollatzGaussClosure.audit_periodic_TFT_k0` | theorem | 4880 | propext, Classical.choice, Quot.sound |
| 596 | `CollatzGaussClosure.audit_periodic_TFT_k1` | theorem | 4888 | propext, Classical.choice, Quot.sound |
| 597 | `CollatzGaussClosure.audit_periodic_TFT_k2` | theorem | 4896 | propext, Classical.choice, Quot.sound |
| 598 | `CollatzGaussClosure.audit_periodic_FTT_k0` | theorem | 4904 | propext, Classical.choice, Quot.sound |
| 599 | `CollatzGaussClosure.audit_periodic_FTT_k1` | theorem | 4912 | propext, Classical.choice, Quot.sound |
| 600 | `CollatzGaussClosure.audit_periodic_FTT_k2` | theorem | 4920 | propext, Classical.choice, Quot.sound |
| 601 | `CollatzGaussClosure.audit_periodic_FTT_k3` | theorem | 4928 | propext, Classical.choice, Quot.sound |
| 602 | `CollatzGaussClosure.audit_periodic_TT_residues_through_12` | theorem | 4936 | propext, Classical.choice, Quot.sound |
| 603 | `CollatzGaussClosure.audit_periodic_TTF_residues_through_12` | theorem | 4984 | propext, Classical.choice, Quot.sound |
| 604 | `CollatzGaussClosure.audit_periodic_TFT_residues_through_12` | theorem | 5029 | propext, Classical.choice, Quot.sound |
| 605 | `CollatzGaussClosure.audit_periodic_FTT_residues_through_12` | theorem | 5074 | propext, Classical.choice, Quot.sound |
| 606 | `CollatzGaussClosure.audit_periodic_TTF_exact_formula_k2_false` | theorem | 5118 | propext, Classical.choice, Quot.sound |
| 607 | `CollatzGaussClosure.audit_periodic_TFT_exact_formula_k2_false` | theorem | 5123 | propext, Classical.choice, Quot.sound |
| 608 | `CollatzGaussClosure.audit_periodic_FTT_exact_formula_k3_false` | theorem | 5128 | propext, Classical.choice, Quot.sound |
| 609 | `CollatzGaussClosure.audit_periodic_TTF_size_k3_is_two` | theorem | 5133 | propext, Classical.choice, Quot.sound |
| 610 | `CollatzGaussClosure.audit_periodic_TFT_size_k3_is_one` | theorem | 5141 | propext, Classical.choice, Quot.sound |
| 611 | `CollatzGaussClosure.audit_periodic_FTT_size_k4_is_three` | theorem | 5149 | propext, Classical.choice, Quot.sound |
| 612 | `CollatzGaussClosure.audit_periodic_TT_shell_at_length_eq_L` | theorem | 5157 | propext, Classical.choice, Quot.sound |
| 613 | `CollatzGaussClosure.audit_periodic_TFT_prefix_k2_not_rebel` | theorem | 5165 | propext |
| 614 | `CollatzGaussClosure.audit_periodic_FTT_prefix_k1_not_rebel` | theorem | 5168 | propext |
| 615 | `CollatzGaussClosure.audit_periodic_FTT_prefix_k2_not_rebel` | theorem | 5171 | propext |
| 616 | `CollatzGaussClosure.audit_general_prefix_coherence_counterexample_m8` | theorem | 5184 | propext, Classical.choice, Quot.sound |
| 617 | `CollatzGaussClosure.audit_uncano_nical_N_counterexample_m8` | theorem | 5193 | propext, Classical.choice, Quot.sound |
| 618 | `CollatzGaussClosure.audit_suffix_route_prefix_not_stationary_m8` | theorem | 5199 | propext, Classical.choice, Quot.sound |
| 619 | `CollatzGaussClosure.audit_suffix_sharp_cutoff_m8` | theorem | 5209 | propext, Classical.choice, Quot.sound |
| 620 | `CollatzGaussClosure.audit_periodic_TFT_prefix_not_rebel_m8` | theorem | 5232 | propext |
| 621 | `CollatzGaussClosure.audit_periodic_FTT_prefixes_not_rebel_m8` | theorem | 5237 | propext |
| 622 | `CollatzGaussClosure.audit_periodic_TTF_blocks_through_twelve_m8` | theorem | 5242 | propext, Classical.choice, Quot.sound |
| 623 | `CollatzGaussClosure.audit_periodic_TFT_blocks_through_twelve_m8` | theorem | 5275 | propext, Classical.choice, Quot.sound |
| 624 | `CollatzGaussClosure.audit_periodic_FTT_blocks_through_twelve_m8` | theorem | 5308 | propext, Classical.choice, Quot.sound |
| 625 | `CollatzGaussClosure.cycleOdds_add` | theorem | 5349 | propext, Classical.choice, Quot.sound |
| 626 | `CollatzGaussClosure.acceleratedOrbit_one_two_mul` | theorem | 5358 | propext, Classical.choice, Quot.sound |
| 627 | `CollatzGaussClosure.acceleratedOrbit_one_two_mul_add_one` | theorem | 5366 | propext, Classical.choice, Quot.sound |
| 628 | `CollatzGaussClosure.cycleOdds_one_two_mul` | theorem | 5370 | propext, Classical.choice, Quot.sound |
| 629 | `CollatzGaussClosure.cycleOdds_one_two_mul_add_one` | theorem | 5379 | propext, Classical.choice, Quot.sound |
| 630 | `CollatzGaussClosure.cycleOdds_one_le_div_add_one` | theorem | 5383 | propext, Classical.choice, Quot.sound |
| 631 | `CollatzGaussClosure.three_pow_151_add_lt_two_pow_two_mul` | theorem | 5398 | propext, Classical.choice, Quot.sound |
| 632 | `CollatzGaussClosure.nonrebel_growth_of_reachesOneWithin_150` | theorem | 5418 | propext, Classical.choice, Quot.sound |
| 633 | `CollatzGaussClosure.rebel_growth_contradiction` | theorem | 5441 | propext, Classical.choice, Quot.sound |
| 634 | `CollatzGaussClosure.FiniteSupportNonTrappingDynamic` | abbrev | 5454 | propext, Classical.choice, Quot.sound |
| 635 | `CollatzGaussClosure.finiteSupportNonTrappingDynamic_of_nonTrapping` | theorem | 5460 | propext, Classical.choice, Quot.sound |
| 636 | `CollatzGaussClosure.finiteSupportNonTrapping_of_dynamic` | theorem | 5480 | propext, Classical.choice, Quot.sound |
| 637 | `CollatzGaussClosure.finiteSupportNonTrapping_iff_dynamic` | theorem | 5512 | propext, Classical.choice, Quot.sound |
| 638 | `CollatzGaussClosure.collatz_master_theorem_25_of_dynamic` | theorem | 5520 | propext, Classical.choice, Quot.sound |
| 639 | `CollatzGaussClosure.no_minimalCounterexample_25_of_dynamic` | theorem | 5528 | propext, Classical.choice, Quot.sound |
| 640 | `CollatzGaussClosure.uniform_suffix_all_true_escape` | theorem | 5541 | propext, Classical.choice, Quot.sound |
| 641 | `CollatzGaussClosure.periodic_rebel_word_escape_p2_p3` | theorem | 5549 | propext, Classical.choice, Quot.sound |
| 642 | `CollatzGaussClosure.finiteSupportNonTrapping_iff_no_rebel_orbit` | theorem | 5566 | propext, Classical.choice, Quot.sound |
| 643 | `CollatzGaussClosure.collatz_master_theorem_25` | theorem | 5582 | propext, Classical.choice, Quot.sound |
| 644 | `CollatzGaussClosure.no_minimalCounterexample_25` | theorem | 5589 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
