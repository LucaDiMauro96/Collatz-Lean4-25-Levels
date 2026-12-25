# Verification — Level 22 Collatz Contradiction Closure

## Esito: `PROVED #9`; entrambe le frontiere OPEN

Il modulo installato compila senza errori o warning. La dicotomia, l'eliminazione del ramo ribelle, la costruzione `Nat.find`, i certificati finiti e le implicazioni maestre sono dimostrati nel kernel. Il teorema di Collatz resta condizionato a `FiniteSupportNonTrapping` e `OscillatingNonCompensation`; nessuna delle due premesse è dimostrata o assunta.

## Identità del sorgente

- File: `Collatz/Level22_CollatzContradictionClosure/CollatzContradictionClosure.lean`.
- Lunghezza: 2509 linee; 105217 byte.
- SHA-256: `f815606575a3eb1107439d7f68a328c744a862bc4dfcb3231c5b4ef4813bef32`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- Tutti i predicati proposizionali sono `abbrev`; nessun `def` proposizionale.
- `maxRecDepth 1000000` e `maxHeartbeats 0` regolano soltanto elaborazione/riduzione ordinaria.
- Audit lessicale sul codice, esclusi commenti e stringhe: zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `axiom`; nessun `λ` o enumerazione `Fin.univ`/`Finset.univ`.
- `work/assemble.py --check CollatzContradictionClosure.lean` conferma la rigenerazione byte-identica e l'hash sigillato del sorgente Level 21.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:02.12 | 6.913.314.816 |
| Build diretta installata | PASS, zero errori/warning | 0:46.26 | 8.846.381.056 |
| `lake env lean` sul file Level 22 | PASS, zero errori/warning | 0:49.24 | 8.847.908.864 |
| `lake build Collatz` | PASS, 8729 job, zero errori/warning | 0:51.18 | 8.799.268.864 |
| Sorgente esatto + 383 `#print axioms` | PASS, zero errori/warning | 0:49.20 | 8.780.849.152 |
| 40 `#check` sul modulo importato | PASS | 0:02.45 | 6.923.014.144 |
| Esempi avversari | PASS | 0:15.95 | 8.381.349.888 |

- Baseline: 6.913.314.816 byte.
- Massimo picco finale: 8.847.908.864 byte, sotto 13 GB decimali.
- Massimo scarto dalla baseline: 1.934.594.048 byte.
- Tutte le build finali sono state eseguite in serie; quelle dirette hanno un monitor con soglia 13 GB.

Comandi principali:

```bash
lake env lean Collatz/Level22_CollatzContradictionClosure/CollatzContradictionClosure.lean
lake build Collatz
lake env lean Collatz/Level22_CollatzContradictionClosure/checks/KeyStatements.lean
python3 Collatz/Level22_CollatzContradictionClosure/checks/verify_release.py
```

## Copertura matematica

### Dicotomia e ramo ribelle [P]

Il lower bound $(2^k-3^{S_k})n\le C_k$ segue dalla non-discesa del minimale e vale anche a $k=0$. Se non esiste un cutoff ribelle definitivo, `max K0 (Nat.size n)` non è tale cutoff e fornisce un tempo successivo non ribelle, quindi $3^{S_k}<2^k$ con compensazione. Non si usa alcuna monotonia di $C/2^k$.

Sotto NonTrapping, $L=Nat.size(n)\ge2$ e $k=\max(K_0,K_1)$ producono la contraddizione: la parola è ribelle ma $R(parityWord(n,k))=n$ appartiene alla shell esclusa. La premessa NonTrapping è esplicita.

### Chiusura condizionata [C sulle due frontiere]

La dicotomia e le due eliminazioni danno `no_minimal_counterexample_of_bridge`. Per Collatz, i casi 1/2 sono diretti. Un testimone `NonreachingFromThree` produce il minimo `Nat.find`: ogni discesa avrebbe endpoint ≥3, dando un testimone più piccolo, oppure endpoint 1/2, dando arrivo a 1 per positività. Il minimo soddisfa quindi l'esatta nozione `IsMinimalCounterexample`, contraddicendo il teorema precedente. Il risultato non usa il certificato 4096 e non abita le frontiere.

### Certificato 4096 [P, soltanto $1\le n\le4096$]

Fuel 150 ispeziona i tempi $0,\dots,150$ in una sola scansione dell'orbita. Sedici teoremi `decide` certificano i blocchi naturali da 256 elementi. `List.all_eq_true`, `List.mem_range'` e la soundness per fuel trasferiscono i risultati a `ReachesOne`. Il massimo 150 è unico a 3711 secondo due calcoli esterni; `reachesOneFuel_sharp_3711` certifica il comportamento ai fuel 149/150.

Se un minimale fosse ≤4096, l'arrivo a 1 sarebbe una discesa positiva, contro la minimalità. Dunque $n\ge4097$ e $Nat.size(n)\ge13$.

### Compatibilità finita [P, soltanto $k\le12$]

Per L=2,3,4 i cutoff 4,7,8 danno insiemi vuoti fino a k=12. `mem_gaussRebelWordSet_iff` trasferisce il risultato a ogni parola, non soltanto a un sottoinsieme realizzato. Per ogni L=5..12, `gaussRebelWordSet L 12 ≠ ∅`, escludendo ogni cutoff di annullamento ≤12 nell'intera finestra. Tutte le 36 coppie alte risultano positive nell'audit; il cutoff 13 è solo vacuo.

`FiniteSupportCompatibilityThrough12` è quindi un pacchetto di compatibilità finita, non una prova di consistenza globale della congiunzione delle due frontiere. ONC resta un obbligo asintotico su grandi $n$.

## Audit esterni e limiti

- `audit_finite_certificate.py`: due metodi per tutti i 4096 tempi, 24.571 confronti boundary, massimo 150 unico a 3711, 209.867 scansioni fuse; output e CSV byte-identici in due generazioni.
- `audit_finite.py`: orientamento `gcdA`, inversi, ricostruzione, tutte le 78 tabelle con 30 zeri e 48 valori positivi.
- `audit_integrated.py`: sole import, 16 blocchi esatti, dichiarazioni richieste e assenza di una dichiarazione globale/di consistenza congiunta.
- Direction A: 16.705 controlli affini/crescita e 67.578 casi di cutoff; Direction B: 8191 round trip Gauss; semantic core: 4623 ricostruzioni e 2047 realizzazioni canoniche.
- Esempi avversari: segno/cronologia di Gauss, limiti sharp, diagonali alte, fuel, zero e tipo della chiusura finale.
- `checks/9-model.md`: revisione indipendente m8 sulla clean proof e sul sorgente esatto, nessun gap; swarm `smy1jwl6f` concluso solved con 8/8 direzioni accettate. Il pacchetto opzionale completo ha inoltre 435/435 rapporti standard e build pulita, con picco 10.027 GB.
- `level21-sealed-sources-verify.log`: 63/63 voci non-Lake del manifest Level 21 coincidono. Il 64º file, `lakefile.toml`, differisce intenzionalmente per il nuovo root; il sorgente Level 21 conserva hash `675986d3e3faf5a6dcfb13c79b92f816b2d99b7143151b05a83d23b35f492885`.
- I controlli Python non sostituiscono il kernel. Non sono state usate fonti bibliografiche esterne e non è stata effettuata una revisione umana indipendente.

La prima scansione con ricalcolo per ogni tempo è stata uccisa a 13 GB e non appartiene alla release. Gli esempi che non riducono direttamente `Nat.gcdA` con `decide` sono provati tramite ricostruzione semantica. Non è usato `native_decide`.

## Tabella completa degli assiomi

Le 383 righe seguono l'ordine delle dichiarazioni nel sorgente e i rapporti reali in `checks/axioms-build.log`. Ogni dipendenza è un sottoinsieme di `propext`, `Classical.choice`, `Quot.sound`; tre dichiarazioni non richiedono assiomi e sono indicate con `—`. Nessun report contiene `sorryAx`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzContradictionClosure.acceleratedStep` | def | 19 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzContradictionClosure.acceleratedOrbit` | def | 23 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzContradictionClosure.parityBit` | def | 26 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzContradictionClosure.parityVector` | def | 29 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzContradictionClosure.parityWord` | def | 32 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzContradictionClosure.cycleOdds` | def | 36 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzContradictionClosure.cycleCorrection` | def | 41 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzContradictionClosure.acceleratedOrbit_zero` | theorem | 47 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzContradictionClosure.cycleOdds_zero` | theorem | 48 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzContradictionClosure.cycleCorrection_zero` | theorem | 49 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzContradictionClosure.parityWord_zero` | theorem | 51 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzContradictionClosure.parityWord_length` | theorem | 54 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzContradictionClosure.acceleratedOrbit_succ` | theorem | 57 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzContradictionClosure.parityWord_succ` | theorem | 62 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzContradictionClosure.parityBit_of_odd` | theorem | 67 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzContradictionClosure.parityBit_of_even` | theorem | 70 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzContradictionClosure.cycleOdds_eq_count_true` | theorem | 75 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzContradictionClosure.wordNext` | def | 88 | propext |
| 19 | `CollatzContradictionClosure.wordData` | def | 92 | propext |
| 20 | `CollatzContradictionClosure.wordOdds` | def | 95 | — |
| 21 | `CollatzContradictionClosure.wordCorrection` | def | 98 | propext |
| 22 | `CollatzContradictionClosure.wordData_nil` | theorem | 100 | propext |
| 23 | `CollatzContradictionClosure.wordOdds_nil` | theorem | 101 | — |
| 24 | `CollatzContradictionClosure.wordCorrection_nil` | theorem | 102 | propext |
| 25 | `CollatzContradictionClosure.wordData_snoc` | theorem | 104 | propext, Quot.sound |
| 26 | `CollatzContradictionClosure.foldl_wordNext_fst` | theorem | 109 | propext, Quot.sound |
| 27 | `CollatzContradictionClosure.wordData_time` | theorem | 118 | propext, Quot.sound |
| 28 | `CollatzContradictionClosure.wordOdds_snoc` | theorem | 123 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzContradictionClosure.wordCorrection_snoc` | theorem | 127 | propext, Quot.sound |
| 30 | `CollatzContradictionClosure.cycleCorrection_eq_wordCorrection` | theorem | 133 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzContradictionClosure.two_mul_acceleratedStep_of_even` | theorem | 151 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzContradictionClosure.two_mul_acceleratedStep_of_odd` | theorem | 158 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzContradictionClosure.affine_identity` | theorem | 169 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzContradictionClosure.IsMinimalCounterexample` | abbrev | 199 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzContradictionClosure.two_le_size_of_three_le` | theorem | 205 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzContradictionClosure.size_bounds` | theorem | 211 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzContradictionClosure.size_lt_two_pow` | theorem | 217 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzContradictionClosure.gaussClass` | def | 226 | propext, Quot.sound |
| 39 | `CollatzContradictionClosure.gaussCanonicalResidue` | def | 231 | propext, Quot.sound |
| 40 | `CollatzContradictionClosure.three_pow_coprime_two_pow` | theorem | 234 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzContradictionClosure.three_pow_mul_gcdA` | theorem | 239 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzContradictionClosure.gaussCanonicalResidue_lt` | theorem | 248 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzContradictionClosure.gaussCanonicalResidue_eq_emod` | theorem | 255 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzContradictionClosure.gaussCanonicalResidue_modEq` | theorem | 265 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzContradictionClosure.gaussCanonicalResidue_nil` | theorem | 282 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzContradictionClosure.eq_gaussCanonicalResidue_of_modEq` | theorem | 288 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzContradictionClosure.eq_gaussCanonicalResidue_of_affine` | theorem | 304 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzContradictionClosure.gaussCanonicalResidue_parityWord` | theorem | 314 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzContradictionClosure.gaussCanonicalResidue_mem_size_shell` | theorem | 324 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzContradictionClosure.gaussCanonicalResidue_high_bits` | theorem | 333 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzContradictionClosure.minimalCounterexample_gauss_shell_and_high_bits` | theorem | 342 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzContradictionClosure.cycleOdds_le` | theorem | 367 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzContradictionClosure.cycleOdds_monotone` | theorem | 375 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzContradictionClosure.two_mul_acceleratedStep` | theorem | 380 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzContradictionClosure.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 392 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzContradictionClosure.correctionCap_odd` | theorem | 398 | propext, Quot.sound |
| 57 | `CollatzContradictionClosure.cycleCorrection_le` | theorem | 410 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzContradictionClosure.cycleCorrection_bound` | theorem | 427 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzContradictionClosure.affine_tsub_mul_le` | theorem | 434 | propext |
| 60 | `CollatzContradictionClosure.affine_endpoint_lt_iff_add` | theorem | 441 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzContradictionClosure.orbit_lt_iff_correction_add_three_pow_mul_lt` | theorem | 456 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzContradictionClosure.affine_endpoint_lt_iff_tsub` | theorem | 463 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzContradictionClosure.orbit_lt_iff_correction_lt_of_three_pow_lt` | theorem | 480 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzContradictionClosure.orbit_lt_iff_correction_lt` | theorem | 487 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzContradictionClosure.minimal_counterexample_correction_lower_bound` | theorem | 495 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzContradictionClosure.size_eq_lower_bound` | theorem | 508 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzContradictionClosure.minimal_counterexample_shell_gap_le_cap` | theorem | 513 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzContradictionClosure.minimal_counterexample_not_cap_lt_shell_gap` | theorem | 527 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzContradictionClosure.minimal_counterexample_not_cap_lt_own_shell_gap` | theorem | 535 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzContradictionClosure.cycleOdds_eventually_constant_of_bounded` | theorem | 561 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzContradictionClosure.cycleCorrection_eventually_constant_of_bounded` | theorem | 568 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzContradictionClosure.affine_numerator_eventually_constant_of_bounded` | theorem | 593 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzContradictionClosure.bounded_odds_forces_descent` | theorem | 606 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzContradictionClosure.minimal_counterexample_no_bounded_odds_descent` | theorem | 613 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzContradictionClosure.minimal_counterexample_not_exists_bounded_odds_descent` | theorem | 621 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzContradictionClosure.exists_descent_of_bounded_cycleOdds` | theorem | 631 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzContradictionClosure.tendsto_cycleOdds_of_no_descent` | theorem | 656 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzContradictionClosure.tendsto_cycleOdds_minimalCounterexample` | theorem | 671 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzContradictionClosure.IsRebelWord` | abbrev | 696 | propext |
| 80 | `CollatzContradictionClosure.realizedParityWords` | def | 703 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzContradictionClosure.gaussRebelWordSet` | def | 707 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzContradictionClosure.gaussRebelWordCount` | def | 715 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzContradictionClosure.rebelShellResidues` | def | 719 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzContradictionClosure.gaussRebelWordNatCount` | def | 724 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzContradictionClosure.mem_rebelShellResidues` | theorem | 728 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzContradictionClosure.rebelShellResidues_card_eq_natCount` | theorem | 735 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzContradictionClosure.two_pow_shell_eq` | theorem | 742 | propext, Quot.sound |
| 88 | `CollatzContradictionClosure.mem_rebelShellResidues_lt_two_pow` | theorem | 750 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzContradictionClosure.gaussRebelWordSet_zero_left` | theorem | 758 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzContradictionClosure.gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss` | theorem | 771 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzContradictionClosure.gaussRebelWordCount_eq_natCount_of_gauss` | theorem | 818 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzContradictionClosure.gaussRebelWordCount_eq_natCount` | theorem | 828 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_1` | theorem | 843 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_2` | theorem | 847 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_2` | theorem | 849 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_3` | theorem | 853 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_3` | theorem | 855 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_3` | theorem | 857 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_4` | theorem | 861 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_4` | theorem | 863 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_4` | theorem | 865 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_4` | theorem | 867 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_5` | theorem | 871 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_5` | theorem | 873 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_5` | theorem | 875 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_5` | theorem | 877 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_5` | theorem | 879 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_6` | theorem | 883 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_6` | theorem | 885 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_6` | theorem | 887 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_6` | theorem | 889 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_6` | theorem | 891 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzContradictionClosure.gaussRebelWordNatCount_6_6` | theorem | 893 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_7` | theorem | 897 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_7` | theorem | 899 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_7` | theorem | 901 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_7` | theorem | 903 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_7` | theorem | 905 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzContradictionClosure.gaussRebelWordNatCount_6_7` | theorem | 907 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzContradictionClosure.gaussRebelWordNatCount_7_7` | theorem | 909 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_8` | theorem | 913 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_8` | theorem | 915 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_8` | theorem | 917 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_8` | theorem | 919 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_8` | theorem | 921 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzContradictionClosure.gaussRebelWordNatCount_6_8` | theorem | 923 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzContradictionClosure.gaussRebelWordNatCount_7_8` | theorem | 925 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzContradictionClosure.gaussRebelWordNatCount_8_8` | theorem | 927 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_9` | theorem | 931 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_9` | theorem | 933 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_9` | theorem | 935 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_9` | theorem | 937 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_9` | theorem | 939 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzContradictionClosure.gaussRebelWordNatCount_6_9` | theorem | 941 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzContradictionClosure.gaussRebelWordNatCount_7_9` | theorem | 943 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzContradictionClosure.gaussRebelWordNatCount_8_9` | theorem | 945 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzContradictionClosure.gaussRebelWordNatCount_9_9` | theorem | 947 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_10` | theorem | 951 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_10` | theorem | 953 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_10` | theorem | 955 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_10` | theorem | 957 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_10` | theorem | 959 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzContradictionClosure.gaussRebelWordNatCount_6_10` | theorem | 961 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzContradictionClosure.gaussRebelWordNatCount_7_10` | theorem | 963 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzContradictionClosure.gaussRebelWordNatCount_8_10` | theorem | 965 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzContradictionClosure.gaussRebelWordNatCount_9_10` | theorem | 967 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzContradictionClosure.gaussRebelWordNatCount_10_10` | theorem | 969 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_11` | theorem | 973 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_11` | theorem | 975 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_11` | theorem | 977 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_11` | theorem | 979 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_11` | theorem | 981 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzContradictionClosure.gaussRebelWordNatCount_6_11` | theorem | 983 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzContradictionClosure.gaussRebelWordNatCount_7_11` | theorem | 985 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzContradictionClosure.gaussRebelWordNatCount_8_11` | theorem | 987 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzContradictionClosure.gaussRebelWordNatCount_9_11` | theorem | 989 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzContradictionClosure.gaussRebelWordNatCount_10_11` | theorem | 991 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzContradictionClosure.gaussRebelWordNatCount_11_11` | theorem | 993 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzContradictionClosure.gaussRebelWordNatCount_1_12` | theorem | 997 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzContradictionClosure.gaussRebelWordNatCount_2_12` | theorem | 999 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzContradictionClosure.gaussRebelWordNatCount_3_12` | theorem | 1001 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzContradictionClosure.gaussRebelWordNatCount_4_12` | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzContradictionClosure.gaussRebelWordNatCount_5_12` | theorem | 1005 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzContradictionClosure.gaussRebelWordNatCount_6_12` | theorem | 1007 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzContradictionClosure.gaussRebelWordNatCount_7_12` | theorem | 1009 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzContradictionClosure.gaussRebelWordNatCount_8_12` | theorem | 1011 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzContradictionClosure.gaussRebelWordNatCount_9_12` | theorem | 1013 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzContradictionClosure.gaussRebelWordNatCount_10_12` | theorem | 1015 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzContradictionClosure.gaussRebelWordNatCount_11_12` | theorem | 1017 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzContradictionClosure.gaussRebelWordNatCount_12_12` | theorem | 1019 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzContradictionClosure.gaussRebelWordCount_1_1` | theorem | 1030 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzContradictionClosure.gaussRebelWordCount_1_2` | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzContradictionClosure.gaussRebelWordCount_2_2` | theorem | 1040 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzContradictionClosure.gaussRebelWordCount_1_3` | theorem | 1046 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzContradictionClosure.gaussRebelWordCount_2_3` | theorem | 1050 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzContradictionClosure.gaussRebelWordCount_3_3` | theorem | 1054 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzContradictionClosure.gaussRebelWordCount_1_4` | theorem | 1060 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzContradictionClosure.gaussRebelWordCount_2_4` | theorem | 1064 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzContradictionClosure.gaussRebelWordCount_3_4` | theorem | 1068 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzContradictionClosure.gaussRebelWordCount_4_4` | theorem | 1072 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzContradictionClosure.gaussRebelWordCount_1_5` | theorem | 1078 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzContradictionClosure.gaussRebelWordCount_2_5` | theorem | 1082 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzContradictionClosure.gaussRebelWordCount_3_5` | theorem | 1086 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzContradictionClosure.gaussRebelWordCount_4_5` | theorem | 1090 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzContradictionClosure.gaussRebelWordCount_5_5` | theorem | 1094 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzContradictionClosure.gaussRebelWordCount_1_6` | theorem | 1100 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzContradictionClosure.gaussRebelWordCount_2_6` | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzContradictionClosure.gaussRebelWordCount_3_6` | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzContradictionClosure.gaussRebelWordCount_4_6` | theorem | 1112 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzContradictionClosure.gaussRebelWordCount_5_6` | theorem | 1116 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzContradictionClosure.gaussRebelWordCount_6_6` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzContradictionClosure.gaussRebelWordCount_1_7` | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzContradictionClosure.gaussRebelWordCount_2_7` | theorem | 1130 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzContradictionClosure.gaussRebelWordCount_3_7` | theorem | 1134 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzContradictionClosure.gaussRebelWordCount_4_7` | theorem | 1138 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzContradictionClosure.gaussRebelWordCount_5_7` | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzContradictionClosure.gaussRebelWordCount_6_7` | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzContradictionClosure.gaussRebelWordCount_7_7` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzContradictionClosure.gaussRebelWordCount_1_8` | theorem | 1156 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzContradictionClosure.gaussRebelWordCount_2_8` | theorem | 1160 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzContradictionClosure.gaussRebelWordCount_3_8` | theorem | 1164 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzContradictionClosure.gaussRebelWordCount_4_8` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzContradictionClosure.gaussRebelWordCount_5_8` | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzContradictionClosure.gaussRebelWordCount_6_8` | theorem | 1176 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzContradictionClosure.gaussRebelWordCount_7_8` | theorem | 1180 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzContradictionClosure.gaussRebelWordCount_8_8` | theorem | 1184 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzContradictionClosure.gaussRebelWordCount_1_9` | theorem | 1190 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzContradictionClosure.gaussRebelWordCount_2_9` | theorem | 1194 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzContradictionClosure.gaussRebelWordCount_3_9` | theorem | 1198 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzContradictionClosure.gaussRebelWordCount_4_9` | theorem | 1202 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzContradictionClosure.gaussRebelWordCount_5_9` | theorem | 1206 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzContradictionClosure.gaussRebelWordCount_6_9` | theorem | 1210 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzContradictionClosure.gaussRebelWordCount_7_9` | theorem | 1214 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzContradictionClosure.gaussRebelWordCount_8_9` | theorem | 1218 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzContradictionClosure.gaussRebelWordCount_9_9` | theorem | 1222 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzContradictionClosure.gaussRebelWordCount_1_10` | theorem | 1228 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzContradictionClosure.gaussRebelWordCount_2_10` | theorem | 1232 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzContradictionClosure.gaussRebelWordCount_3_10` | theorem | 1236 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzContradictionClosure.gaussRebelWordCount_4_10` | theorem | 1240 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzContradictionClosure.gaussRebelWordCount_5_10` | theorem | 1244 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzContradictionClosure.gaussRebelWordCount_6_10` | theorem | 1248 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzContradictionClosure.gaussRebelWordCount_7_10` | theorem | 1252 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzContradictionClosure.gaussRebelWordCount_8_10` | theorem | 1256 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzContradictionClosure.gaussRebelWordCount_9_10` | theorem | 1260 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzContradictionClosure.gaussRebelWordCount_10_10` | theorem | 1264 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzContradictionClosure.gaussRebelWordCount_1_11` | theorem | 1270 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzContradictionClosure.gaussRebelWordCount_2_11` | theorem | 1274 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzContradictionClosure.gaussRebelWordCount_3_11` | theorem | 1278 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzContradictionClosure.gaussRebelWordCount_4_11` | theorem | 1282 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzContradictionClosure.gaussRebelWordCount_5_11` | theorem | 1286 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzContradictionClosure.gaussRebelWordCount_6_11` | theorem | 1290 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzContradictionClosure.gaussRebelWordCount_7_11` | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzContradictionClosure.gaussRebelWordCount_8_11` | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzContradictionClosure.gaussRebelWordCount_9_11` | theorem | 1302 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzContradictionClosure.gaussRebelWordCount_10_11` | theorem | 1306 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzContradictionClosure.gaussRebelWordCount_11_11` | theorem | 1310 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzContradictionClosure.gaussRebelWordCount_1_12` | theorem | 1316 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzContradictionClosure.gaussRebelWordCount_2_12` | theorem | 1320 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzContradictionClosure.gaussRebelWordCount_3_12` | theorem | 1324 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzContradictionClosure.gaussRebelWordCount_4_12` | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzContradictionClosure.gaussRebelWordCount_5_12` | theorem | 1332 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzContradictionClosure.gaussRebelWordCount_6_12` | theorem | 1336 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzContradictionClosure.gaussRebelWordCount_7_12` | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzContradictionClosure.gaussRebelWordCount_8_12` | theorem | 1344 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzContradictionClosure.gaussRebelWordCount_9_12` | theorem | 1348 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzContradictionClosure.gaussRebelWordCount_10_12` | theorem | 1352 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzContradictionClosure.gaussRebelWordCount_11_12` | theorem | 1356 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzContradictionClosure.gaussRebelWordCount_12_12` | theorem | 1360 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzContradictionClosure.gaussRebelWordCount_edge_L0_k0` | theorem | 1366 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzContradictionClosure.gaussRebelWordSet_one_zero` | theorem | 1371 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzContradictionClosure.gaussRebelWordCount_edge_L1_k0` | theorem | 1382 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzContradictionClosure.parityVectorResidue` | def | 1394 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzContradictionClosure.parityVectorResidue_injective` | theorem | 1398 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzContradictionClosure.parityVectorResidue_surjective` | theorem | 1414 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzContradictionClosure.exists_parityWord_eq_of_length` | theorem | 1422 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzContradictionClosure.parityWord_gaussCanonicalResidue` | theorem | 1434 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzContradictionClosure.mem_realizedParityWords_iff` | theorem | 1447 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzContradictionClosure.mem_gaussRebelWordSet_iff` | theorem | 1463 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_2` | theorem | 1477 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_4` | theorem | 1481 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_4` | theorem | 1485 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_5` | theorem | 1489 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_5` | theorem | 1493 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_6` | theorem | 1497 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_6` | theorem | 1501 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_7` | theorem | 1505 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_7` | theorem | 1509 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzContradictionClosure.gaussRebelWordSet_empty_3_7` | theorem | 1513 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_8` | theorem | 1517 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_8` | theorem | 1521 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzContradictionClosure.gaussRebelWordSet_empty_3_8` | theorem | 1525 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzContradictionClosure.gaussRebelWordSet_empty_4_8` | theorem | 1529 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_9` | theorem | 1533 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_9` | theorem | 1537 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzContradictionClosure.gaussRebelWordSet_empty_3_9` | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzContradictionClosure.gaussRebelWordSet_empty_4_9` | theorem | 1545 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_10` | theorem | 1549 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_10` | theorem | 1553 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzContradictionClosure.gaussRebelWordSet_empty_3_10` | theorem | 1557 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzContradictionClosure.gaussRebelWordSet_empty_4_10` | theorem | 1561 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_11` | theorem | 1565 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_11` | theorem | 1569 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzContradictionClosure.gaussRebelWordSet_empty_3_11` | theorem | 1573 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzContradictionClosure.gaussRebelWordSet_empty_4_11` | theorem | 1577 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzContradictionClosure.gaussRebelWordSet_empty_1_12` | theorem | 1581 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzContradictionClosure.gaussRebelWordSet_empty_2_12` | theorem | 1585 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzContradictionClosure.gaussRebelWordSet_empty_3_12` | theorem | 1589 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzContradictionClosure.gaussRebelWordSet_empty_4_12` | theorem | 1593 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzContradictionClosure.FiniteSupportNonTrapping` | abbrev | 1614 | propext, Quot.sound |
| 290 | `CollatzContradictionClosure.not_isRebelWord_parityWord_iff` | theorem | 1623 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzContradictionClosure.eventually_not_isRebelWord_parityWord` | theorem | 1629 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzContradictionClosure.eventually_nonrebel_growth_of_nonTrapping` | theorem | 1650 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzContradictionClosure.correction_lower_bound_of_le_orbit` | theorem | 1663 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzContradictionClosure.minimalCounterexample_eventually_nonrebel_correction` | theorem | 1676 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzContradictionClosure.minimalCounterexample_rebelSteps_finite` | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzContradictionClosure.minimalCounterexample_rebelSteps_not_infinite` | theorem | 1705 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzContradictionClosure.minimalCounterexample_correctedNonrebelSteps_infinite` | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzContradictionClosure.minimalCounterexample_nonrebelSteps_infinite` | theorem | 1731 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzContradictionClosure.acceleratedOrbit_succ_apply` | theorem | 1747 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzContradictionClosure.acceleratedOrbit_one` | theorem | 1751 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzContradictionClosure.acceleratedOrbit_add` | theorem | 1755 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzContradictionClosure.acceleratedStep_of_even` | theorem | 1760 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzContradictionClosure.acceleratedStep_of_odd` | theorem | 1764 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzContradictionClosure.acceleratedStep_pos` | theorem | 1769 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzContradictionClosure.acceleratedOrbit_pos` | theorem | 1779 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzContradictionClosure.acceleratedStep_zero` | theorem | 1787 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzContradictionClosure.acceleratedStep_one` | theorem | 1790 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzContradictionClosure.acceleratedStep_two` | theorem | 1793 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzContradictionClosure.acceleratedOrbit_zero_start` | theorem | 1796 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzContradictionClosure.acceleratedOrbit_two_one` | theorem | 1802 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzContradictionClosure.ReachesOne` | abbrev | 1812 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzContradictionClosure.NeverReachesOne` | abbrev | 1815 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzContradictionClosure.reachesOneFuel` | def | 1818 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzContradictionClosure.reachesOne_of_reachesOneFuel` | theorem | 1822 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzContradictionClosure.reachesOneFuel_all_1_256` | theorem | 1840 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzContradictionClosure.reachesOneFuel_all_257_256` | theorem | 1845 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzContradictionClosure.reachesOneFuel_all_513_256` | theorem | 1850 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzContradictionClosure.reachesOneFuel_all_769_256` | theorem | 1855 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzContradictionClosure.reachesOneFuel_all_1025_256` | theorem | 1860 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzContradictionClosure.reachesOneFuel_all_1281_256` | theorem | 1865 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzContradictionClosure.reachesOneFuel_all_1537_256` | theorem | 1870 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzContradictionClosure.reachesOneFuel_all_1793_256` | theorem | 1875 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzContradictionClosure.reachesOneFuel_all_2049_256` | theorem | 1880 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzContradictionClosure.reachesOneFuel_all_2305_256` | theorem | 1885 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzContradictionClosure.reachesOneFuel_all_2561_256` | theorem | 1890 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzContradictionClosure.reachesOneFuel_all_2817_256` | theorem | 1895 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzContradictionClosure.reachesOneFuel_all_3073_256` | theorem | 1900 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzContradictionClosure.reachesOneFuel_all_3329_256` | theorem | 1905 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzContradictionClosure.reachesOneFuel_all_3585_256` | theorem | 1910 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzContradictionClosure.reachesOneFuel_all_3841_256` | theorem | 1915 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzContradictionClosure.reachesOne_of_mem_fuel_chunk` | theorem | 1920 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzContradictionClosure.reachesOne_of_pos_of_le_4096` | theorem | 1928 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzContradictionClosure.reachesOne_iff_exists` | theorem | 1984 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzContradictionClosure.neverReachesOne_iff_forall_orbit_ne_one` | theorem | 1987 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzContradictionClosure.neverReachesOne_zero` | theorem | 1996 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzContradictionClosure.reachesOne_of_orbit_eq_one` | theorem | 2002 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzContradictionClosure.reachesOne_of_tail` | theorem | 2006 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzContradictionClosure.neverReachesOne_tail` | theorem | 2012 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzContradictionClosure.neverReachesOne_of_orbit_eq` | theorem | 2017 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzContradictionClosure.reachesOne_one` | theorem | 2023 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzContradictionClosure.reachesOne_two` | theorem | 2025 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzContradictionClosure.reachesOne_step` | theorem | 2029 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzContradictionClosure.reachesOne_orbit` | theorem | 2043 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzContradictionClosure.reachesOne_tail_iff` | theorem | 2052 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzContradictionClosure.neverReachesOne_tail_iff` | theorem | 2060 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzContradictionClosure.reachesOne_of_orbit_eq_two` | theorem | 2065 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzContradictionClosure.reachesOne_of_orbit_eq_one_or_two` | theorem | 2070 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzContradictionClosure.reachesOne_of_orbit_lt_three` | theorem | 2077 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzContradictionClosure.exists_pos_orbit_lt_of_reachesOne` | theorem | 2085 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzContradictionClosure.neverReachesOne_of_forall_le_orbit` | theorem | 2099 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzContradictionClosure.minimalCounterexample_4097_le` | theorem | 2112 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzContradictionClosure.minimalCounterexample_thirteen_le_size` | theorem | 2130 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzContradictionClosure.DefinitiveRebelBranch` | abbrev | 2145 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzContradictionClosure.CompensatedOscillatingBranch` | abbrev | 2151 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzContradictionClosure.minimal_counterexample_dichotomy` | theorem | 2158 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzContradictionClosure.no_definitive_rebel_branch_of_nonTrapping` | theorem | 2190 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzContradictionClosure.NonreachingFromThree` | abbrev | 2222 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzContradictionClosure.minimalNonreaching` | def | 2228 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzContradictionClosure.minimalNonreaching_spec` | theorem | 2232 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzContradictionClosure.minimalNonreaching_three_le` | theorem | 2237 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzContradictionClosure.minimalNonreaching_neverReachesOne` | theorem | 2241 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzContradictionClosure.not_nonreachingFromThree_of_lt_minimal` | theorem | 2245 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzContradictionClosure.minimalNonreaching_le_of_nonreaching` | theorem | 2250 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzContradictionClosure.minimalNonreaching_le_orbit` | theorem | 2259 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzContradictionClosure.reachesOne_of_lt_minimalNonreaching` | theorem | 2274 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzContradictionClosure.minimalNonreaching_isMinimalCounterexample` | theorem | 2282 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzContradictionClosure.exists_minimalCounterexample_of_nonreaching` | theorem | 2294 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzContradictionClosure.OscillatingNonCompensation` | abbrev | 2303 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzContradictionClosure.no_minimal_counterexample_of_bridge` | theorem | 2310 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzContradictionClosure.collatz_reaches_one_of_bridge` | theorem | 2323 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzContradictionClosure.GaussInShell` | abbrev | 2347 | propext, Quot.sound |
| 372 | `CollatzContradictionClosure.not_gaussInShell_of_set_empty` | theorem | 2352 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzContradictionClosure.gaussRebelWordSet_two_empty_of_bounds` | theorem | 2362 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzContradictionClosure.gaussRebelWordSet_three_empty_of_bounds` | theorem | 2376 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzContradictionClosure.gaussRebelWordSet_four_empty_of_bounds` | theorem | 2387 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzContradictionClosure.finiteSupportCutoff` | def | 2398 | — |
| 377 | `CollatzContradictionClosure.no_rebel_shell_of_finiteSupportCutoff` | theorem | 2403 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzContradictionClosure.gaussRebelWordSet_nonempty_at_twelve_of_five_le` | theorem | 2420 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzContradictionClosure.FiniteSupportCompatibilityThrough12` | abbrev | 2447 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzContradictionClosure.finiteSupportCompatibilityThrough12` | theorem | 2453 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzContradictionClosure.reachesOneFuel_bounded_sound` | theorem | 2473 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzContradictionClosure.reachesOneFuel_bounded_of_mem_fuel_chunk` | theorem | 2489 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzContradictionClosure.reachesOneFuel_sharp_3711` | theorem | 2504 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
