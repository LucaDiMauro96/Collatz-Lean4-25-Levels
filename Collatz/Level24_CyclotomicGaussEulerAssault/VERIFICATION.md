# Verification — Level 24 Cyclotomic Gauss–Euler Assault

## Esito: `PROVED #11`; FSNT e NoCompWindow OPEN

Il modulo installato dimostra la formula critica per $k\ge4$, l'ordine massimo e l'iniettività per $k\ge3$, le leggi Gauss snoc, la fuga all-true, il criterio di Eulero e la fascia uniforme. La chiusura di Collatz resta condizionata alle due premesse esplicite; non viene affermata una dimostrazione incondizionata.

## Identità del sorgente

- File: `Collatz/Level24_CyclotomicGaussEulerAssault/CollatzGaussEulerAssault.lean`.
- Lunghezza: 3828 linee; 164006 byte.
- SHA-256: `63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- Tutti i predicati `Prop` sono `abbrev`; nessun `def` proposizionale o commento doc isolato.
- Zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `axiom`, `λ`, `Fin.univ`, `Finset.univ` nel codice, esclusi commenti e stringhe.
- `work/assemble.py --check CollatzGaussEulerAssault.lean` conferma rigenerazione byte-identica e hash sigillato del sorgente Level 23.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:03.76 | 6.908.813.312 |
| Build diretta installata | PASS, zero errori/warning | 1:11.21 | 10.875.764.736 |
| Build diretta di `work/IntegrationFull.lean` (byte-identico) | PASS, zero errori/warning | 1:09.67 | **11.357.663.232** |
| `lake env lean` sul file Level 24 | PASS, zero errori/warning | 1:12.27 | 11.077.050.368 |
| `lake build Collatz` | PASS, 8731 job, zero errori/warning | 1:21.93 | 10.984.914.944 |
| Sorgente esatto + 503 `#print axioms` | PASS, zero errori/warning | 1:12.59 | 11.013.644.288 |
| 55 `#check` sul modulo importato | PASS | 0:02.74 | 6.920.634.368 |

- Baseline: 6.908.813.312 byte.
- Massimo picco finale: 11.357.663.232 byte, registrato sulla build diretta di `work/IntegrationFull.lean` (byte-identico al modulo installato), sotto 13 GB decimali.
- Massimo scarto dalla baseline: 4.448.849.920 byte.
- Tutte le build finali sono state eseguite in serie; quelle dirette hanno un monitor con soglia 13 GB.

Comandi principali:

```bash
lake env lean Collatz/Level24_CyclotomicGaussEulerAssault/CollatzGaussEulerAssault.lean
lake build Collatz
lake env lean Collatz/Level24_CyclotomicGaussEulerAssault/checks/KeyStatements.lean
python3 Collatz/Level24_CyclotomicGaussEulerAssault/checks/verify_release.py
```

## Copertura matematica

### Ordine critico e iniettività [P]

Il lifting critico usa la fattorizzazione $(b-x)(b+x)-t^2=1+2^k-x^2$ con $b=1+2^{k-1}$, $t=2^{k-1}$. La base è $9\pmod{16}$. Il caso $k=3$ è un controesempio separato: $3\not\equiv5\pmod8$, quindi non viene nascosto sotto l'ipotesi $k\ge4$.

Per l'iniettività, $k=3$ si calcola; per $k\ge4$, i casi low/low e high/high usano restrizione/cancellazione coprima, mentre high/low produce $2^k3^r\equiv0\pmod{2^{k+1}}$, impossibile. La congruenza completa del Level 23 e l'assenza di periodi inferiori danno ordine esattamente $2^{k-2}$. Il percorso alternativo `orderOf` è compilato separatamente e conferma la stessa conclusione tramite `pow_injOn_Iio_orderOf`.

### Gauss snoc [P]

I bound canonici lasciano solo due lift, $r$ o $r+2^k$. La selezione avviene per `parityVector` e `parityWord_gaussCanonicalResidue`. Di conseguenza `snoc_false` ha il termine condizionale richiesto, `snoc_true_congr` ha la forma affine, e `snoc_true` è stazionario esattamente su input dispari. Non si usano affermazioni sui bit non dimostrate.

### All-true [P]

L'identità $T^j(2^{j+r}-1)=3^j2^r-1$ prova ogni input dispari. Quindi la parola è `replicate k true` e Gauss ricostruisce $2^k-1$. Per `Nat.size n = L` con $k\ge L+1$, si avrebbe $n<2^L$ ma anche $2^L\le2^k-1$, contraddizione. Il caso $k=L$ non viene indebolito: $n=3$ ha parola `[true,true]`.

### Euler drop e fascia [P]

Il criterio usa solo $C<gap\,2^{L-1}\le gap\,n$ e l'equivalenza esatta di discesa. La contraddizione del minimale è separata. La fascia segue da $gap\,n\le C$, size lower bound e $C2^S\le(3^S-2^S)2^k$, moltiplicando per $2^S$. Su coda pari, non-discesa a $k+m$ e `affine_identity_even_tail` conservano il cap a $k$ e cambiano soltanto il fattore sinistro in $2^{k+m}-3^S$.

### Certificato e master [P/C]

I 16 certificati fuel danno un tempo $\le150$ per ogni $1\le n\le4096$, quindi $n^*\ge4097$ e $Nat.size(n^*)\ge13$. Il master riutilizza la chiusura Level 23 sotto FSNT e NoCompWindow. Le frontiere restano aperte e non vengono eliminate.

## Audit esterni e limiti

- `audit_critical.py`: formula critica e non-one fino a $k=64$, ordine/iniettività fino a $k=18$, split successivi e 480 fattorizzazioni.
- `audit_order_route.py`: 65.534 controlli addizionali su residui e indici.
- `audit_gauss_snoc.py`: 8191 parole, 16.382 casi snoc e 4160 due-lift.
- `audit_all_true.py`: 231 orbite, 21 valutazioni Gauss e 3066 controlli size/parola.
- `audit_d.py`: 896 identità/cap, 2006 criteri Euler e 1113 congelamenti; il caso 4097 mostra la necessità della non-discesa.
- `audit_master_api.py`: tutti i 4096 input, 16 blocchi, massimo 150 unico a 3711, boundary size 4096/4097=13.
- `audit_level24.py`: controllo avversario completo, inclusi il falso $k=3$, la fuga indebolita e le due fasce.
- Revisione indipendente m5 (`audit_installed.py`): 26/26 enunciati, assemblea deterministica, 503 rapporti sugli assiomi, 55 controlli e witness aritmetici. La discrepanza iniziale nei metadati RSS è stata corretta; il rerun coordinatoriale, byte-identico al rapporto di m5, ha esito `PASS_PINNED_NO_GAP` (`checks/12-model.md`, `checks/independent-installed-release.json`).
- I controlli Python non sostituiscono il kernel. Non sono state usate fonti bibliografiche esterne e non è stata effettuata una revisione umana indipendente.
- `level23-sealed-sources-verify.log`: 86/86 voci non-Lake del manifest Level 23 coincidono. `lakefile.toml` differisce intenzionalmente per il nuovo root.

La prima formula richiesta per $k=3$ è stata corretta, non nascosta. Le conversioni `pow_succ` su `Int` e i rewrite high/low sono stati verificati esplicitamente. Non viene usato `native_decide`.

## Tabella completa degli assiomi

Le 503 righe seguono l'ordine delle dichiarazioni nel sorgente e i rapporti reali in `checks/axioms-build.log`. Ogni dipendenza è un sottoinsieme di `propext`, `Classical.choice`, `Quot.sound`; sei dichiarazioni non richiedono assiomi e sono indicate con `—`. Nessun report contiene `sorryAx`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzGaussEulerAssault.acceleratedStep` | def | 19 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzGaussEulerAssault.acceleratedOrbit` | def | 23 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzGaussEulerAssault.parityBit` | def | 26 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzGaussEulerAssault.parityVector` | def | 29 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzGaussEulerAssault.parityWord` | def | 32 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzGaussEulerAssault.cycleOdds` | def | 36 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzGaussEulerAssault.cycleCorrection` | def | 41 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzGaussEulerAssault.acceleratedOrbit_zero` | theorem | 47 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzGaussEulerAssault.cycleOdds_zero` | theorem | 48 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzGaussEulerAssault.cycleCorrection_zero` | theorem | 49 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzGaussEulerAssault.parityWord_zero` | theorem | 51 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzGaussEulerAssault.parityWord_length` | theorem | 54 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzGaussEulerAssault.acceleratedOrbit_succ` | theorem | 57 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzGaussEulerAssault.parityWord_succ` | theorem | 62 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzGaussEulerAssault.parityBit_of_odd` | theorem | 67 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzGaussEulerAssault.parityBit_of_even` | theorem | 70 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzGaussEulerAssault.cycleOdds_eq_count_true` | theorem | 75 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzGaussEulerAssault.wordNext` | def | 88 | propext |
| 19 | `CollatzGaussEulerAssault.wordData` | def | 92 | propext |
| 20 | `CollatzGaussEulerAssault.wordOdds` | def | 95 | — |
| 21 | `CollatzGaussEulerAssault.wordCorrection` | def | 98 | propext |
| 22 | `CollatzGaussEulerAssault.wordData_nil` | theorem | 100 | propext |
| 23 | `CollatzGaussEulerAssault.wordOdds_nil` | theorem | 101 | — |
| 24 | `CollatzGaussEulerAssault.wordCorrection_nil` | theorem | 102 | propext |
| 25 | `CollatzGaussEulerAssault.wordData_snoc` | theorem | 104 | propext, Quot.sound |
| 26 | `CollatzGaussEulerAssault.foldl_wordNext_fst` | theorem | 109 | propext, Quot.sound |
| 27 | `CollatzGaussEulerAssault.wordData_time` | theorem | 118 | propext, Quot.sound |
| 28 | `CollatzGaussEulerAssault.wordOdds_snoc` | theorem | 123 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzGaussEulerAssault.wordCorrection_snoc` | theorem | 127 | propext, Quot.sound |
| 30 | `CollatzGaussEulerAssault.cycleCorrection_eq_wordCorrection` | theorem | 133 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzGaussEulerAssault.two_mul_acceleratedStep_of_even` | theorem | 151 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzGaussEulerAssault.two_mul_acceleratedStep_of_odd` | theorem | 158 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzGaussEulerAssault.affine_identity` | theorem | 169 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzGaussEulerAssault.IsMinimalCounterexample` | abbrev | 199 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzGaussEulerAssault.two_le_size_of_three_le` | theorem | 205 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzGaussEulerAssault.size_bounds` | theorem | 211 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzGaussEulerAssault.size_lt_two_pow` | theorem | 217 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzGaussEulerAssault.gaussClass` | def | 226 | propext, Quot.sound |
| 39 | `CollatzGaussEulerAssault.gaussCanonicalResidue` | def | 231 | propext, Quot.sound |
| 40 | `CollatzGaussEulerAssault.three_pow_coprime_two_pow` | theorem | 234 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzGaussEulerAssault.three_pow_mul_gcdA` | theorem | 239 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzGaussEulerAssault.gaussCanonicalResidue_lt` | theorem | 248 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzGaussEulerAssault.gaussCanonicalResidue_eq_emod` | theorem | 255 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzGaussEulerAssault.gaussCanonicalResidue_modEq` | theorem | 265 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzGaussEulerAssault.gaussCanonicalResidue_nil` | theorem | 282 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzGaussEulerAssault.eq_gaussCanonicalResidue_of_modEq` | theorem | 288 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzGaussEulerAssault.eq_gaussCanonicalResidue_of_affine` | theorem | 304 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzGaussEulerAssault.gaussCanonicalResidue_parityWord` | theorem | 314 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzGaussEulerAssault.gaussCanonicalResidue_mem_size_shell` | theorem | 324 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzGaussEulerAssault.gaussCanonicalResidue_high_bits` | theorem | 333 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzGaussEulerAssault.minimalCounterexample_gauss_shell_and_high_bits` | theorem | 342 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzGaussEulerAssault.cycleOdds_le` | theorem | 367 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzGaussEulerAssault.cycleOdds_monotone` | theorem | 375 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzGaussEulerAssault.two_mul_acceleratedStep` | theorem | 380 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzGaussEulerAssault.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 392 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzGaussEulerAssault.correctionCap_odd` | theorem | 398 | propext, Quot.sound |
| 57 | `CollatzGaussEulerAssault.cycleCorrection_le` | theorem | 410 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzGaussEulerAssault.cycleCorrection_bound` | theorem | 427 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzGaussEulerAssault.affine_tsub_mul_le` | theorem | 434 | propext |
| 60 | `CollatzGaussEulerAssault.affine_endpoint_lt_iff_add` | theorem | 441 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzGaussEulerAssault.orbit_lt_iff_correction_add_three_pow_mul_lt` | theorem | 456 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzGaussEulerAssault.affine_endpoint_lt_iff_tsub` | theorem | 463 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzGaussEulerAssault.orbit_lt_iff_correction_lt_of_three_pow_lt` | theorem | 480 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzGaussEulerAssault.orbit_lt_iff_correction_lt` | theorem | 487 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzGaussEulerAssault.minimal_counterexample_correction_lower_bound` | theorem | 495 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzGaussEulerAssault.size_eq_lower_bound` | theorem | 508 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzGaussEulerAssault.minimal_counterexample_shell_gap_le_cap` | theorem | 513 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzGaussEulerAssault.minimal_counterexample_not_cap_lt_shell_gap` | theorem | 527 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzGaussEulerAssault.minimal_counterexample_not_cap_lt_own_shell_gap` | theorem | 535 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzGaussEulerAssault.cycleOdds_eventually_constant_of_bounded` | theorem | 561 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzGaussEulerAssault.cycleCorrection_eventually_constant_of_bounded` | theorem | 568 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzGaussEulerAssault.affine_numerator_eventually_constant_of_bounded` | theorem | 593 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzGaussEulerAssault.bounded_odds_forces_descent` | theorem | 606 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzGaussEulerAssault.minimal_counterexample_no_bounded_odds_descent` | theorem | 613 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzGaussEulerAssault.minimal_counterexample_not_exists_bounded_odds_descent` | theorem | 621 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzGaussEulerAssault.exists_descent_of_bounded_cycleOdds` | theorem | 631 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzGaussEulerAssault.tendsto_cycleOdds_of_no_descent` | theorem | 656 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzGaussEulerAssault.tendsto_cycleOdds_minimalCounterexample` | theorem | 671 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzGaussEulerAssault.IsRebelWord` | abbrev | 696 | propext |
| 80 | `CollatzGaussEulerAssault.realizedParityWords` | def | 703 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzGaussEulerAssault.gaussRebelWordSet` | def | 707 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzGaussEulerAssault.gaussRebelWordCount` | def | 715 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzGaussEulerAssault.rebelShellResidues` | def | 719 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzGaussEulerAssault.gaussRebelWordNatCount` | def | 724 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzGaussEulerAssault.mem_rebelShellResidues` | theorem | 728 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzGaussEulerAssault.rebelShellResidues_card_eq_natCount` | theorem | 735 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzGaussEulerAssault.two_pow_shell_eq` | theorem | 742 | propext, Quot.sound |
| 88 | `CollatzGaussEulerAssault.mem_rebelShellResidues_lt_two_pow` | theorem | 750 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzGaussEulerAssault.gaussRebelWordSet_zero_left` | theorem | 758 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzGaussEulerAssault.gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss` | theorem | 771 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzGaussEulerAssault.gaussRebelWordCount_eq_natCount_of_gauss` | theorem | 818 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzGaussEulerAssault.gaussRebelWordCount_eq_natCount` | theorem | 828 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_1` | theorem | 843 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_2` | theorem | 847 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_2` | theorem | 849 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_3` | theorem | 853 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_3` | theorem | 855 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_3` | theorem | 857 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_4` | theorem | 861 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_4` | theorem | 863 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_4` | theorem | 865 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_4` | theorem | 867 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_5` | theorem | 871 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_5` | theorem | 873 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_5` | theorem | 875 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_5` | theorem | 877 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_5` | theorem | 879 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_6` | theorem | 883 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_6` | theorem | 885 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_6` | theorem | 887 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_6` | theorem | 889 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_6` | theorem | 891 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_6_6` | theorem | 893 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_7` | theorem | 897 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_7` | theorem | 899 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_7` | theorem | 901 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_7` | theorem | 903 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_7` | theorem | 905 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_6_7` | theorem | 907 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_7_7` | theorem | 909 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_8` | theorem | 913 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_8` | theorem | 915 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_8` | theorem | 917 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_8` | theorem | 919 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_8` | theorem | 921 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_6_8` | theorem | 923 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_7_8` | theorem | 925 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_8_8` | theorem | 927 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_9` | theorem | 931 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_9` | theorem | 933 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_9` | theorem | 935 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_9` | theorem | 937 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_9` | theorem | 939 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_6_9` | theorem | 941 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_7_9` | theorem | 943 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_8_9` | theorem | 945 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_9_9` | theorem | 947 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_10` | theorem | 951 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_10` | theorem | 953 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_10` | theorem | 955 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_10` | theorem | 957 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_10` | theorem | 959 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_6_10` | theorem | 961 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_7_10` | theorem | 963 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_8_10` | theorem | 965 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_9_10` | theorem | 967 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_10_10` | theorem | 969 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_11` | theorem | 973 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_11` | theorem | 975 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_11` | theorem | 977 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_11` | theorem | 979 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_11` | theorem | 981 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_6_11` | theorem | 983 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_7_11` | theorem | 985 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_8_11` | theorem | 987 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_9_11` | theorem | 989 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_10_11` | theorem | 991 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_11_11` | theorem | 993 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_1_12` | theorem | 997 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_2_12` | theorem | 999 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_3_12` | theorem | 1001 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_4_12` | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_5_12` | theorem | 1005 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_6_12` | theorem | 1007 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_7_12` | theorem | 1009 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_8_12` | theorem | 1011 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_9_12` | theorem | 1013 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_10_12` | theorem | 1015 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_11_12` | theorem | 1017 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzGaussEulerAssault.gaussRebelWordNatCount_12_12` | theorem | 1019 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_1` | theorem | 1030 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_2` | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_2` | theorem | 1040 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_3` | theorem | 1046 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_3` | theorem | 1050 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_3` | theorem | 1054 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_4` | theorem | 1060 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_4` | theorem | 1064 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_4` | theorem | 1068 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_4` | theorem | 1072 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_5` | theorem | 1078 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_5` | theorem | 1082 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_5` | theorem | 1086 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_5` | theorem | 1090 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_5` | theorem | 1094 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_6` | theorem | 1100 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_6` | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_6` | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_6` | theorem | 1112 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_6` | theorem | 1116 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzGaussEulerAssault.gaussRebelWordCount_6_6` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_7` | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_7` | theorem | 1130 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_7` | theorem | 1134 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_7` | theorem | 1138 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_7` | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzGaussEulerAssault.gaussRebelWordCount_6_7` | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzGaussEulerAssault.gaussRebelWordCount_7_7` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_8` | theorem | 1156 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_8` | theorem | 1160 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_8` | theorem | 1164 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_8` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_8` | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzGaussEulerAssault.gaussRebelWordCount_6_8` | theorem | 1176 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzGaussEulerAssault.gaussRebelWordCount_7_8` | theorem | 1180 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzGaussEulerAssault.gaussRebelWordCount_8_8` | theorem | 1184 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_9` | theorem | 1190 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_9` | theorem | 1194 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_9` | theorem | 1198 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_9` | theorem | 1202 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_9` | theorem | 1206 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzGaussEulerAssault.gaussRebelWordCount_6_9` | theorem | 1210 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzGaussEulerAssault.gaussRebelWordCount_7_9` | theorem | 1214 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzGaussEulerAssault.gaussRebelWordCount_8_9` | theorem | 1218 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzGaussEulerAssault.gaussRebelWordCount_9_9` | theorem | 1222 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_10` | theorem | 1228 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_10` | theorem | 1232 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_10` | theorem | 1236 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_10` | theorem | 1240 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_10` | theorem | 1244 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzGaussEulerAssault.gaussRebelWordCount_6_10` | theorem | 1248 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzGaussEulerAssault.gaussRebelWordCount_7_10` | theorem | 1252 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzGaussEulerAssault.gaussRebelWordCount_8_10` | theorem | 1256 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzGaussEulerAssault.gaussRebelWordCount_9_10` | theorem | 1260 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzGaussEulerAssault.gaussRebelWordCount_10_10` | theorem | 1264 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_11` | theorem | 1270 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_11` | theorem | 1274 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_11` | theorem | 1278 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_11` | theorem | 1282 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_11` | theorem | 1286 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzGaussEulerAssault.gaussRebelWordCount_6_11` | theorem | 1290 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzGaussEulerAssault.gaussRebelWordCount_7_11` | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzGaussEulerAssault.gaussRebelWordCount_8_11` | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzGaussEulerAssault.gaussRebelWordCount_9_11` | theorem | 1302 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzGaussEulerAssault.gaussRebelWordCount_10_11` | theorem | 1306 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzGaussEulerAssault.gaussRebelWordCount_11_11` | theorem | 1310 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzGaussEulerAssault.gaussRebelWordCount_1_12` | theorem | 1316 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzGaussEulerAssault.gaussRebelWordCount_2_12` | theorem | 1320 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzGaussEulerAssault.gaussRebelWordCount_3_12` | theorem | 1324 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzGaussEulerAssault.gaussRebelWordCount_4_12` | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzGaussEulerAssault.gaussRebelWordCount_5_12` | theorem | 1332 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzGaussEulerAssault.gaussRebelWordCount_6_12` | theorem | 1336 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzGaussEulerAssault.gaussRebelWordCount_7_12` | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzGaussEulerAssault.gaussRebelWordCount_8_12` | theorem | 1344 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzGaussEulerAssault.gaussRebelWordCount_9_12` | theorem | 1348 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzGaussEulerAssault.gaussRebelWordCount_10_12` | theorem | 1352 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzGaussEulerAssault.gaussRebelWordCount_11_12` | theorem | 1356 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzGaussEulerAssault.gaussRebelWordCount_12_12` | theorem | 1360 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzGaussEulerAssault.gaussRebelWordCount_edge_L0_k0` | theorem | 1366 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzGaussEulerAssault.gaussRebelWordSet_one_zero` | theorem | 1371 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzGaussEulerAssault.gaussRebelWordCount_edge_L1_k0` | theorem | 1382 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzGaussEulerAssault.parityVectorResidue` | def | 1394 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzGaussEulerAssault.parityVectorResidue_injective` | theorem | 1398 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzGaussEulerAssault.parityVectorResidue_surjective` | theorem | 1414 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzGaussEulerAssault.exists_parityWord_eq_of_length` | theorem | 1422 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzGaussEulerAssault.parityWord_gaussCanonicalResidue` | theorem | 1434 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzGaussEulerAssault.mem_realizedParityWords_iff` | theorem | 1447 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzGaussEulerAssault.mem_gaussRebelWordSet_iff` | theorem | 1463 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_2` | theorem | 1477 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_4` | theorem | 1481 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_4` | theorem | 1485 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_5` | theorem | 1489 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_5` | theorem | 1493 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_6` | theorem | 1497 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_6` | theorem | 1501 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_7` | theorem | 1505 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_7` | theorem | 1509 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_3_7` | theorem | 1513 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_8` | theorem | 1517 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_8` | theorem | 1521 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_3_8` | theorem | 1525 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_4_8` | theorem | 1529 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_9` | theorem | 1533 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_9` | theorem | 1537 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_3_9` | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_4_9` | theorem | 1545 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_10` | theorem | 1549 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_10` | theorem | 1553 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_3_10` | theorem | 1557 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_4_10` | theorem | 1561 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_11` | theorem | 1565 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_11` | theorem | 1569 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_3_11` | theorem | 1573 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_4_11` | theorem | 1577 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_1_12` | theorem | 1581 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_2_12` | theorem | 1585 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_3_12` | theorem | 1589 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzGaussEulerAssault.gaussRebelWordSet_empty_4_12` | theorem | 1593 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzGaussEulerAssault.FiniteSupportNonTrapping` | abbrev | 1614 | propext, Quot.sound |
| 290 | `CollatzGaussEulerAssault.not_isRebelWord_parityWord_iff` | theorem | 1623 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzGaussEulerAssault.eventually_not_isRebelWord_parityWord` | theorem | 1629 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzGaussEulerAssault.eventually_nonrebel_growth_of_nonTrapping` | theorem | 1650 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzGaussEulerAssault.correction_lower_bound_of_le_orbit` | theorem | 1663 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzGaussEulerAssault.minimalCounterexample_eventually_nonrebel_correction` | theorem | 1676 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzGaussEulerAssault.minimalCounterexample_rebelSteps_finite` | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzGaussEulerAssault.minimalCounterexample_rebelSteps_not_infinite` | theorem | 1705 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzGaussEulerAssault.minimalCounterexample_correctedNonrebelSteps_infinite` | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzGaussEulerAssault.minimalCounterexample_nonrebelSteps_infinite` | theorem | 1731 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzGaussEulerAssault.acceleratedOrbit_succ_apply` | theorem | 1747 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzGaussEulerAssault.acceleratedOrbit_one` | theorem | 1751 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzGaussEulerAssault.acceleratedOrbit_add` | theorem | 1755 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzGaussEulerAssault.acceleratedStep_of_even` | theorem | 1760 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzGaussEulerAssault.acceleratedStep_of_odd` | theorem | 1764 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzGaussEulerAssault.acceleratedStep_pos` | theorem | 1769 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzGaussEulerAssault.acceleratedOrbit_pos` | theorem | 1779 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzGaussEulerAssault.acceleratedStep_zero` | theorem | 1787 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzGaussEulerAssault.acceleratedStep_one` | theorem | 1790 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzGaussEulerAssault.acceleratedStep_two` | theorem | 1793 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzGaussEulerAssault.acceleratedOrbit_zero_start` | theorem | 1796 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzGaussEulerAssault.acceleratedOrbit_two_one` | theorem | 1802 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzGaussEulerAssault.ReachesOne` | abbrev | 1812 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzGaussEulerAssault.NeverReachesOne` | abbrev | 1815 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzGaussEulerAssault.reachesOneFuel` | def | 1818 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzGaussEulerAssault.reachesOne_of_reachesOneFuel` | theorem | 1822 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzGaussEulerAssault.reachesOneFuel_all_1_256` | theorem | 1840 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzGaussEulerAssault.reachesOneFuel_all_257_256` | theorem | 1845 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzGaussEulerAssault.reachesOneFuel_all_513_256` | theorem | 1850 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzGaussEulerAssault.reachesOneFuel_all_769_256` | theorem | 1855 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzGaussEulerAssault.reachesOneFuel_all_1025_256` | theorem | 1860 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzGaussEulerAssault.reachesOneFuel_all_1281_256` | theorem | 1865 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzGaussEulerAssault.reachesOneFuel_all_1537_256` | theorem | 1870 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzGaussEulerAssault.reachesOneFuel_all_1793_256` | theorem | 1875 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzGaussEulerAssault.reachesOneFuel_all_2049_256` | theorem | 1880 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzGaussEulerAssault.reachesOneFuel_all_2305_256` | theorem | 1885 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzGaussEulerAssault.reachesOneFuel_all_2561_256` | theorem | 1890 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzGaussEulerAssault.reachesOneFuel_all_2817_256` | theorem | 1895 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzGaussEulerAssault.reachesOneFuel_all_3073_256` | theorem | 1900 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzGaussEulerAssault.reachesOneFuel_all_3329_256` | theorem | 1905 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzGaussEulerAssault.reachesOneFuel_all_3585_256` | theorem | 1910 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzGaussEulerAssault.reachesOneFuel_all_3841_256` | theorem | 1915 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzGaussEulerAssault.reachesOne_of_mem_fuel_chunk` | theorem | 1920 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzGaussEulerAssault.reachesOne_of_pos_of_le_4096` | theorem | 1928 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzGaussEulerAssault.reachesOne_iff_exists` | theorem | 1984 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzGaussEulerAssault.neverReachesOne_iff_forall_orbit_ne_one` | theorem | 1987 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzGaussEulerAssault.neverReachesOne_zero` | theorem | 1996 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzGaussEulerAssault.reachesOne_of_orbit_eq_one` | theorem | 2002 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzGaussEulerAssault.reachesOne_of_tail` | theorem | 2006 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzGaussEulerAssault.neverReachesOne_tail` | theorem | 2012 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzGaussEulerAssault.neverReachesOne_of_orbit_eq` | theorem | 2017 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzGaussEulerAssault.reachesOne_one` | theorem | 2023 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzGaussEulerAssault.reachesOne_two` | theorem | 2025 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzGaussEulerAssault.reachesOne_step` | theorem | 2029 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzGaussEulerAssault.reachesOne_orbit` | theorem | 2043 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzGaussEulerAssault.reachesOne_tail_iff` | theorem | 2052 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzGaussEulerAssault.neverReachesOne_tail_iff` | theorem | 2060 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzGaussEulerAssault.reachesOne_of_orbit_eq_two` | theorem | 2065 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzGaussEulerAssault.reachesOne_of_orbit_eq_one_or_two` | theorem | 2070 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzGaussEulerAssault.reachesOne_of_orbit_lt_three` | theorem | 2077 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzGaussEulerAssault.exists_pos_orbit_lt_of_reachesOne` | theorem | 2085 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzGaussEulerAssault.neverReachesOne_of_forall_le_orbit` | theorem | 2099 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzGaussEulerAssault.minimalCounterexample_4097_le` | theorem | 2112 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzGaussEulerAssault.minimalCounterexample_thirteen_le_size` | theorem | 2130 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzGaussEulerAssault.DefinitiveRebelBranch` | abbrev | 2145 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzGaussEulerAssault.CompensatedOscillatingBranch` | abbrev | 2151 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzGaussEulerAssault.minimal_counterexample_dichotomy` | theorem | 2158 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzGaussEulerAssault.no_definitive_rebel_branch_of_nonTrapping` | theorem | 2190 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzGaussEulerAssault.NonreachingFromThree` | abbrev | 2222 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzGaussEulerAssault.minimalNonreaching` | def | 2228 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzGaussEulerAssault.minimalNonreaching_spec` | theorem | 2232 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzGaussEulerAssault.minimalNonreaching_three_le` | theorem | 2237 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzGaussEulerAssault.minimalNonreaching_neverReachesOne` | theorem | 2241 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzGaussEulerAssault.not_nonreachingFromThree_of_lt_minimal` | theorem | 2245 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzGaussEulerAssault.minimalNonreaching_le_of_nonreaching` | theorem | 2250 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzGaussEulerAssault.minimalNonreaching_le_orbit` | theorem | 2259 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzGaussEulerAssault.reachesOne_of_lt_minimalNonreaching` | theorem | 2274 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzGaussEulerAssault.minimalNonreaching_isMinimalCounterexample` | theorem | 2282 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzGaussEulerAssault.exists_minimalCounterexample_of_nonreaching` | theorem | 2294 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzGaussEulerAssault.OscillatingNonCompensation` | abbrev | 2303 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzGaussEulerAssault.no_minimal_counterexample_of_bridge` | theorem | 2310 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzGaussEulerAssault.collatz_reaches_one_of_bridge` | theorem | 2323 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzGaussEulerAssault.GaussInShell` | abbrev | 2347 | propext, Quot.sound |
| 372 | `CollatzGaussEulerAssault.not_gaussInShell_of_set_empty` | theorem | 2352 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzGaussEulerAssault.gaussRebelWordSet_two_empty_of_bounds` | theorem | 2362 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzGaussEulerAssault.gaussRebelWordSet_three_empty_of_bounds` | theorem | 2376 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzGaussEulerAssault.gaussRebelWordSet_four_empty_of_bounds` | theorem | 2387 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzGaussEulerAssault.finiteSupportCutoff` | def | 2398 | — |
| 377 | `CollatzGaussEulerAssault.no_rebel_shell_of_finiteSupportCutoff` | theorem | 2403 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzGaussEulerAssault.gaussRebelWordSet_nonempty_at_twelve_of_five_le` | theorem | 2420 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzGaussEulerAssault.FiniteSupportCompatibilityThrough12` | abbrev | 2447 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzGaussEulerAssault.finiteSupportCompatibilityThrough12` | theorem | 2453 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzGaussEulerAssault.reachesOneFuel_bounded_sound` | theorem | 2473 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzGaussEulerAssault.reachesOneFuel_bounded_of_mem_fuel_chunk` | theorem | 2489 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzGaussEulerAssault.reachesOneFuel_sharp_3711` | theorem | 2504 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzGaussEulerAssault.exists_hit_time_le_150_of_pos_of_le_4096` | theorem | 2516 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzGaussEulerAssault.NoCompensatedDropWindow` | abbrev | 2575 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzGaussEulerAssault.noCompensatedDropWindow_implies_oscillatingNonCompensation` | theorem | 2581 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzGaussEulerAssault.oscillatingNonCompensation_of_noCompensatedDropWindow` | theorem | 2590 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzGaussEulerAssault.collatz_of_single_nonTrapping_and_noCompWindow` | theorem | 2596 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzGaussEulerAssault.exists_nonCompensatedDropWindow_of_three_le_le_4096` | theorem | 2605 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzGaussEulerAssault.weightedOddTerm` | def | 2642 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzGaussEulerAssault.weightedOddSum` | def | 2648 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzGaussEulerAssault.cycleOdds_lt_of_odd_of_lt` | theorem | 2652 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzGaussEulerAssault.weightedOddTerm_succ_of_even` | theorem | 2662 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzGaussEulerAssault.weightedOddTerm_succ_of_odd` | theorem | 2668 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzGaussEulerAssault.weightedOddTerm_succ_self_of_odd` | theorem | 2683 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzGaussEulerAssault.weightedOddTerm_succ_self_of_even` | theorem | 2692 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzGaussEulerAssault.weightedOddSum_succ_of_even` | theorem | 2698 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzGaussEulerAssault.weightedOddSum_succ_of_odd` | theorem | 2712 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzGaussEulerAssault.cycleCorrection_eq_weighted_odd_sum` | theorem | 2731 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzGaussEulerAssault.cycleCorrection_mul_two_pow_le_geometric` | theorem | 2744 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzGaussEulerAssault.cycleCorrection_le_truncated_geometric` | theorem | 2759 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzGaussEulerAssault.two_pow_le_cycleCorrection_succ_of_odd` | theorem | 2765 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzGaussEulerAssault.two_pow_pred_le_cycleCorrection_of_odd_last` | theorem | 2772 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzGaussEulerAssault.cycleOdds_add_of_even_tail` | theorem | 2779 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzGaussEulerAssault.cycleCorrection_add_of_even_tail` | theorem | 2791 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzGaussEulerAssault.cycleCorrection_add_of_range_even_tail` | theorem | 2803 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzGaussEulerAssault.cycleCorrection_le_geometric_window` | theorem | 2809 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzGaussEulerAssault.cycleCorrection_odd_last_step` | theorem | 2815 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzGaussEulerAssault.cycleCorrection_freeze_on_even_tail` | theorem | 2821 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzGaussEulerAssault.affine_identity_even_tail` | theorem | 2832 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzGaussEulerAssault.minimalCounterexample_no_even_tail_drop_window` | theorem | 2841 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzGaussEulerAssault.odd_pow_modEq_two_pow_succ` | theorem | 2863 | propext, Quot.sound |
| 413 | `CollatzGaussEulerAssault.three_sq_modEq_eight` | theorem | 2881 | propext |
| 414 | `CollatzGaussEulerAssault.three_pow_two_pow_sub_two_modEq` | theorem | 2885 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzGaussEulerAssault.three_pow_two_pow_sub_two_not_modEq_two` | theorem | 2897 | propext |
| 416 | `CollatzGaussEulerAssault.nonCompensationCritical` | def | 2913 | propext |
| 417 | `CollatzGaussEulerAssault.gap_pos_of_not_isRebelWord` | theorem | 2917 | propext |
| 418 | `CollatzGaussEulerAssault.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le` | theorem | 2923 | propext |
| 419 | `CollatzGaussEulerAssault.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le_of_not_rebel` | theorem | 2932 | propext |
| 420 | `CollatzGaussEulerAssault.boolWords` | def | 2940 | — |
| 421 | `CollatzGaussEulerAssault.mem_boolWords_iff` | theorem | 2945 | propext, Classical.choice, Quot.sound |
| 422 | `CollatzGaussEulerAssault.natListMax` | def | 2968 | — |
| 423 | `CollatzGaussEulerAssault.le_natListMax` | theorem | 2971 | propext |
| 424 | `CollatzGaussEulerAssault.natListMax_le` | theorem | 2976 | propext |
| 425 | `CollatzGaussEulerAssault.nonRebelCorrection` | def | 2986 | propext |
| 426 | `CollatzGaussEulerAssault.nonRebelCritical` | def | 2990 | propext |
| 427 | `CollatzGaussEulerAssault.wordMetrics` | def | 2994 | propext |
| 428 | `CollatzGaussEulerAssault.pairMax` | def | 2998 | — |
| 429 | `CollatzGaussEulerAssault.maxWordMetrics` | def | 3002 | propext |
| 430 | `CollatzGaussEulerAssault.maxWordCorrection` | def | 3006 | propext |
| 431 | `CollatzGaussEulerAssault.maxNonCompensationCritical` | def | 3010 | propext |
| 432 | `CollatzGaussEulerAssault.le_pairFoldMax_left` | theorem | 3014 | propext |
| 433 | `CollatzGaussEulerAssault.le_pairFoldMax_right` | theorem | 3026 | propext |
| 434 | `CollatzGaussEulerAssault.nonRebelCorrection_le_maxWordCorrection` | theorem | 3038 | propext, Quot.sound |
| 435 | `CollatzGaussEulerAssault.wordCorrection_le_maxWordCorrection_of_not_rebel` | theorem | 3043 | propext, Quot.sound |
| 436 | `CollatzGaussEulerAssault.nonRebelCritical_le_maxNonCompensationCritical` | theorem | 3050 | propext, Quot.sound |
| 437 | `CollatzGaussEulerAssault.nonCompensationCritical_le_maxNonCompensationCritical` | theorem | 3055 | propext, Quot.sound |
| 438 | `CollatzGaussEulerAssault.maxWordMetrics_0` | theorem | 3070 | propext |
| 439 | `CollatzGaussEulerAssault.maxWordMetrics_1` | theorem | 3073 | propext |
| 440 | `CollatzGaussEulerAssault.maxWordMetrics_2` | theorem | 3076 | propext |
| 441 | `CollatzGaussEulerAssault.maxWordMetrics_3` | theorem | 3079 | propext |
| 442 | `CollatzGaussEulerAssault.maxWordMetrics_4` | theorem | 3082 | propext |
| 443 | `CollatzGaussEulerAssault.maxWordMetrics_5` | theorem | 3085 | propext |
| 444 | `CollatzGaussEulerAssault.maxWordMetrics_6` | theorem | 3088 | propext |
| 445 | `CollatzGaussEulerAssault.maxWordMetrics_7` | theorem | 3091 | propext |
| 446 | `CollatzGaussEulerAssault.maxWordMetrics_8` | theorem | 3094 | propext |
| 447 | `CollatzGaussEulerAssault.maxWordMetrics_9` | theorem | 3097 | propext |
| 448 | `CollatzGaussEulerAssault.maxWordMetrics_10` | theorem | 3100 | propext |
| 449 | `CollatzGaussEulerAssault.maxWordMetrics_11` | theorem | 3103 | propext |
| 450 | `CollatzGaussEulerAssault.maxWordMetrics_12` | theorem | 3106 | propext |
| 451 | `CollatzGaussEulerAssault.uniform_euler_drop_criterion` | theorem | 3114 | propext, Classical.choice, Quot.sound |
| 452 | `CollatzGaussEulerAssault.minimalCounterexample_euler_contradiction` | theorem | 3127 | propext, Classical.choice, Quot.sound |
| 453 | `CollatzGaussEulerAssault.uniform_large_n_compensation_band` | theorem | 3137 | propext, Classical.choice, Quot.sound |
| 454 | `CollatzGaussEulerAssault.uniform_large_n_compensation_band_even_tail` | theorem | 3164 | propext, Classical.choice, Quot.sound |
| 455 | `CollatzGaussEulerAssault.ReachesOneWithin24` | abbrev | 3203 | propext, Classical.choice, Quot.sound |
| 456 | `CollatzGaussEulerAssault.reachesOneWithin24_of_reachesOneFuel` | theorem | 3207 | propext, Classical.choice, Quot.sound |
| 457 | `CollatzGaussEulerAssault.reachesOne_of_reachesOneWithin24` | theorem | 3212 | propext, Classical.choice, Quot.sound |
| 458 | `CollatzGaussEulerAssault.reachesOneWithin24_mono` | theorem | 3218 | propext, Classical.choice, Quot.sound |
| 459 | `CollatzGaussEulerAssault.reachesOneWithin24_of_mem_fuel_chunk` | theorem | 3225 | propext, Classical.choice, Quot.sound |
| 460 | `CollatzGaussEulerAssault.reachesOne_of_mem_fuel_chunk_24` | theorem | 3233 | propext, Classical.choice, Quot.sound |
| 461 | `CollatzGaussEulerAssault.reachesOneWithin24_150_of_pos_of_le_4096` | theorem | 3241 | propext, Classical.choice, Quot.sound |
| 462 | `CollatzGaussEulerAssault.tower24_reachesOne_of_pos_of_le_4096` | theorem | 3246 | propext, Classical.choice, Quot.sound |
| 463 | `CollatzGaussEulerAssault.tower24_minimalCounterexample_4097_le` | theorem | 3251 | propext, Classical.choice, Quot.sound |
| 464 | `CollatzGaussEulerAssault.tower24_minimalCounterexample_thirteen_le_size` | theorem | 3256 | propext, Classical.choice, Quot.sound |
| 465 | `CollatzGaussEulerAssault.tower24_minimalCounterexample_range_and_size` | theorem | 3261 | propext, Classical.choice, Quot.sound |
| 466 | `CollatzGaussEulerAssault.collatz_master_theorem_24` | theorem | 3267 | propext, Classical.choice, Quot.sound |
| 467 | `CollatzGaussEulerAssault.no_minimalCounterexample_24` | theorem | 3274 | propext, Classical.choice, Quot.sound |
| 468 | `CollatzGaussEulerAssault.odd_three_pow_mul_two_pow_succ_sub_one` | theorem | 3287 | propext, Classical.choice, Quot.sound |
| 469 | `CollatzGaussEulerAssault.acceleratedOrbit_two_pow_add_sub_one` | theorem | 3299 | propext, Classical.choice, Quot.sound |
| 470 | `CollatzGaussEulerAssault.uniform_acceleratedOrbit_two_pow_sub_one` | theorem | 3319 | propext, Classical.choice, Quot.sound |
| 471 | `CollatzGaussEulerAssault.parityWord_two_pow_sub_one` | theorem | 3326 | propext, Classical.choice, Quot.sound |
| 472 | `CollatzGaussEulerAssault.gaussCanonicalResidue_replicate_true` | theorem | 3342 | propext, Classical.choice, Quot.sound |
| 473 | `CollatzGaussEulerAssault.uniform_all_true_escape_for_any_L` | theorem | 3353 | propext, Classical.choice, Quot.sound |
| 474 | `CollatzGaussEulerAssault.gaussCanonicalResidue_replicate_true_ge_two_pow` | theorem | 3375 | propext, Classical.choice, Quot.sound |
| 475 | `CollatzGaussEulerAssault.odd_pow_critical_modEq_two_pow_succ` | theorem | 3392 | propext, Classical.choice, Quot.sound |
| 476 | `CollatzGaussEulerAssault.three_pow_critical_modEq` | theorem | 3430 | propext, Classical.choice, Quot.sound |
| 477 | `CollatzGaussEulerAssault.three_pow_two_pow_sub_three_modEq` | theorem | 3445 | propext, Classical.choice, Quot.sound |
| 478 | `CollatzGaussEulerAssault.three_pow_critical_not_modEq_three` | theorem | 3450 | propext |
| 479 | `CollatzGaussEulerAssault.three_pow_inj_mod_pow2_modEq` | theorem | 3455 | propext, Classical.choice, Quot.sound |
| 480 | `CollatzGaussEulerAssault.three_pow_inj_mod_pow2` | theorem | 3546 | propext, Classical.choice, Quot.sound |
| 481 | `CollatzGaussEulerAssault.three_pow_inj_mod_pow2_mod` | theorem | 3552 | propext, Classical.choice, Quot.sound |
| 482 | `CollatzGaussEulerAssault.three_pow_not_modEq_one_of_pos_of_lt` | theorem | 3558 | propext, Classical.choice, Quot.sound |
| 483 | `CollatzGaussEulerAssault.three_pow_maximal_order_mod_pow2` | theorem | 3568 | propext, Classical.choice, Quot.sound |
| 484 | `CollatzGaussEulerAssault.three_pow_critical_not_modEq_one` | theorem | 3576 | propext, Classical.choice, Quot.sound |
| 485 | `CollatzGaussEulerAssault.gauss_eq_or_eq_add_of_modEq` | theorem | 3591 | propext, Classical.choice, Quot.sound |
| 486 | `CollatzGaussEulerAssault.gaussCanonicalResidue_snoc_modEq` | theorem | 3614 | propext, Classical.choice, Quot.sound |
| 487 | `CollatzGaussEulerAssault.gaussCanonicalResidue_snoc_eq_or_eq_add` | theorem | 3661 | propext, Classical.choice, Quot.sound |
| 488 | `CollatzGaussEulerAssault.gaussCanonicalResidue_snoc_eq_self_iff` | theorem | 3672 | propext, Classical.choice, Quot.sound |
| 489 | `CollatzGaussEulerAssault.gaussCanonicalResidue_snoc_update` | theorem | 3696 | propext, Classical.choice, Quot.sound |
| 490 | `CollatzGaussEulerAssault.gaussCanonicalResidue_snoc_false` | theorem | 3711 | propext, Classical.choice, Quot.sound |
| 491 | `CollatzGaussEulerAssault.gaussCanonicalResidue_snoc_true_congr` | theorem | 3724 | propext, Classical.choice, Quot.sound |
| 492 | `CollatzGaussEulerAssault.gaussCanonicalResidue_snoc_true_eq_self_iff` | theorem | 3732 | propext, Classical.choice, Quot.sound |
| 493 | `CollatzGaussEulerAssault.audit_critical_formula_k3_false` | theorem | 3749 | propext |
| 494 | `CollatzGaussEulerAssault.audit_full_order_factor_same_modulus_k4_false` | theorem | 3754 | propext |
| 495 | `CollatzGaussEulerAssault.audit_shifted_critical_factor_k3` | theorem | 3759 | propext |
| 496 | `CollatzGaussEulerAssault.audit_gauss_true_false_residue` | theorem | 3764 | propext, Classical.choice, Quot.sound |
| 497 | `CollatzGaussEulerAssault.audit_gauss_true_false_snoc_false` | theorem | 3772 | propext, Classical.choice, Quot.sound |
| 498 | `CollatzGaussEulerAssault.audit_gauss_true_false_snoc_true` | theorem | 3780 | propext, Classical.choice, Quot.sound |
| 499 | `CollatzGaussEulerAssault.audit_gauss_true_false_next_orbit` | theorem | 3788 | propext, Classical.choice, Quot.sound |
| 500 | `CollatzGaussEulerAssault.audit_all_true_residue_k3` | theorem | 3793 | propext, Classical.choice, Quot.sound |
| 501 | `CollatzGaussEulerAssault.audit_all_true_escape_weakening_k_eq_L` | theorem | 3801 | propext, Classical.choice, Quot.sound |
| 502 | `CollatzGaussEulerAssault.audit_euler_band_requires_nonDrop` | theorem | 3806 | propext, Classical.choice, Quot.sound |
| 503 | `CollatzGaussEulerAssault.audit_even_tail_band_requires_nonDrop` | theorem | 3817 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
