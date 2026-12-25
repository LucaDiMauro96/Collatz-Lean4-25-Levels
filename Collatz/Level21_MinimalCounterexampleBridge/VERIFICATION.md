# Verification — Level 21 Minimal Counterexample Bridge

## Esito: `PROVED #8`; NonTrapping OPEN

Il modulo installato compila senza errori o warning. Sono dimostrati l'aritmetica affine e la divergenza degli odd count, il residuo di Gauss e la ricostruzione delle parole, tutte le 78 cardinalità finite con i 30 insiemi vuoti e le implicazioni condizionate a `FiniteSupportNonTrapping`. Il predicato NonTrapping non è dimostrato né assunto; nessuna affermazione globale di Collatz è presente.

## Identità del sorgente

- File: `Collatz/Level21_MinimalCounterexampleBridge/CollatzMinimalBridge.lean`.
- Lunghezza: 1742 linee; 73310 byte.
- SHA-256: `675986d3e3faf5a6dcfb13c79b92f816b2d99b7143151b05a83d23b35f492885`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 1000000` e `maxHeartbeats 0` regolano elaborazione e riduzione ordinaria, senza saltare controlli del kernel.
- Audit lessicale sul codice, esclusi commenti e stringhe: zero occorrenze di `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `axiom`.
- `work/assemble.py --check CollatzMinimalBridge.lean` conferma che il file installato è byte-identico all'assemblaggio delle componenti locali revisionate.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:02.10 | 6.916.497.408 |
| Build diretta installata | PASS, zero errori/warning | 0:21.83 | 8.832.933.888 |
| Sorgente esatto + 298 `#print axioms` | PASS, zero errori/warning | 0:22.38 | 8.808.869.888 |
| `lake build Collatz` | PASS, 8728 job, zero errori/warning | 0:24.17 | 8.719.454.208 |
| 36 `#check` sul modulo importato | PASS | 0:02.39 | 6.922.682.368 |

- Baseline: 6.916.497.408 byte.
- Massimo picco osservato: 8.832.933.888 byte, sotto 12 GB decimali.
- Massimo scarto rispetto alla baseline: 1.916.436.480 byte.
- Le build finali sono state eseguite in serie; le build dirette hanno anche un monitor con soglia di sicurezza 11,5 GB.

Comandi principali:

```bash
lean Collatz/Level21_MinimalCounterexampleBridge/CollatzMinimalBridge.lean
lake build Collatz
lake env lean Collatz/Level21_MinimalCounterexampleBridge/checks/KeyStatements.lean
python3 Collatz/Level21_MinimalCounterexampleBridge/work/audit_bridge.py
python3 Collatz/Level21_MinimalCounterexampleBridge/checks/verify_release.py
```

## Copertura matematica

### Affine e bounded odds [P]

L'identità $2^kT^k(n)=3^{S_k}n+C_k$ fornisce l'equivalenza di discesa senza divisioni. Sotto $3^{S_k}\le2^k$, la forma sottrattiva è giustificata esplicitamente. Il lower bound del minimale non richiede un'ipotesi di gap, perché nel caso ribelle il fattore naturale troncato è zero. Cap e shell lower bound escludono il caso `cap < gap*2^(L-1)`.

Per bounded odds, una successione naturale monotona limitata stabilizza; la ricorrenza rende allora costanti anche correzione e numeratore affine. Per $n\ge1$, il tempo $N+Nat.size(A)+1$ soddisfa $A<2^k n$ e forza una discesa. Pertanto `cycleOdds` tende a infinito lungo ogni orbita positiva senza discesa. Non si usa alcuna decrescenza di $C/2^k$ e NonTrapping non è una premessa.

### Gauss [P]

L'identità di Bézout con l'orientamento `Nat.gcdA (3^S) (2^k)` dà l'inverso modulo $2^k$. Il segno negativo nella definizione del residuo è essenziale. `ZMod.val` fornisce il rappresentante canonico limitato; la congruenza e la cancellazione coprima identificano ogni seconda soluzione sotto il modulo. Per `Nat.size n≤k`, la parity word ricostruisce dunque $n$. Shell e bit alti sono conseguenze dei bound di `Nat.size`.

### Parole e certificati [P, soltanto $1\le L\le k\le12$]

La biiezione fra `Fin (2^k)` e `Fin k → Bool` data dai vettori di parità prova che ogni parola è realizzata. `parityWord_gaussCanonicalResidue`, `mem_realizedParityWords_iff` e `mem_gaussRebelWordSet_iff` rimuovono ogni restrizione semantica nascosta a un sottoinsieme di parole.

`List.range'` e `List.countP` calcolano soltanto gli anelli naturali. `List.Nodup.card_eq_countP` identifica il conteggio con il Finset naturale; `Finset.card_bij` con $n\mapsto parityWord(n,k)$ e inverso $R$ lo trasferisce alle parole. Tutti i valori sono certificati con `decide` ordinario e poi trasferiti. I 30 zeri hanno anche corollari `gaussRebelWordSet_empty_L_k`. I due edge $(0,0)$ e $(1,0)$ sono dimostrati semanticamente.

| $k$ | Valori per $L=1,\dots,k$ |
|---:|---|
| 1 | 1 |
| 2 | 0, 1 |
| 3 | 1, 1, 2 |
| 4 | 0, 0, 1, 4 |
| 5 | 0, 0, 1, 2, 3 |
| 6 | 0, 0, 1, 3, 5, 13 |
| 7 | 0, 0, 0, 1, 2, 7, 19 |
| 8 | 0, 0, 0, 0, 2, 6, 9, 20 |
| 9 | 0, 0, 0, 0, 2, 6, 19, 34, 69 |
| 10 | 0, 0, 0, 0, 2, 6, 15, 22, 45, 86 |
| 11 | 0, 0, 0, 0, 2, 7, 20, 46, 71, 139, 277 |
| 12 | 0, 0, 0, 0, 2, 6, 19, 32, 51, 98, 199, 387 |

Le coppie vuote sono 30: `(1,2)`; `(1,4),(2,4)`; `(1,5),(2,5)`; `(1,6),(2,6)`; `(1,7),(2,7),(3,7)`; e `(1,k),(2,k),(3,k),(4,k)` per $8\le k\le12$. I totali esterni per $k=0,\dots,12$ sono `1,1,1,4,5,6,22,29,37,130,176,562,794`; non vengono estrapolati.

### NonTrapping [C], predicato [OPEN]

Assumendo `FiniteSupportNonTrapping`, la ricostruzione $R(parityWord(n,k))=n$ esclude ogni parola ribelle del minimale dopo il cutoff della sua shell. La non-discesa dà contemporaneamente il lower bound. I tempi ribelli sono contenuti in un intervallo finito; i tempi corretti non ribelli sono infiniti perché se ne trova uno sopra ogni bound.

Il modulo non contiene un abitante del predicato. Le voci #6 e #7 del ledger distinguono rispettivamente l'implicazione dimostrata e la frontiera aritmetica aperta. I risultati non implicano Collatz, un ciclo banale globale o un drift generale.

## Audit esterni e limiti

- `work/audit_bridge.py`: 8191 parole, inversi e ri-realizzazioni, 78 liste complete dei residui, 30 zeri, 2688 campioni affini e controlli cap/bounded-odds.
- L'output è byte-identico all'audit indipendente dello swarm; il ricalcolo conferma l'hash sigillato di Level 20 `59deda1383fddccaec850203da67d2149d1f7c4f0ce95e8b60fd4c99938bb7a0`.
- `checks/level20-manifest-verify.log`: tutte le 94 voci del manifest sigillato di Level 20 passano `sha256sum -c`.
- `checks/8-model.md` e `checks/independent-installed-evidence.json`: audit avversario indipendente m8 sul sorgente esatto e sulla clean proof, nessun gap trovato; swarm `smy1hbslf` concluso solved con 8/8 direzioni accettate.
- La ricerca finita su $n\le1024$, $k\le192$ e parole periodiche corte non trova controesempi a NonTrapping, ma non ne dimostra la verità.
- `checks/static-audit.json`: controllo deterministico di sorgente, build, 298 rapporti, 36 controlli, 78+78 certificati, 30 vuoti e risorse.
- `checks/SHA256SUMS`: manifest deterministico generato due volte e verificato con `sha256sum -c`.
- I controlli Python non sostituiscono il kernel. Non sono state usate fonti bibliografiche esterne e non è stata effettuata una revisione umana indipendente.

La valutazione monolitica di `Fin 4096` non è usata. I tentativi diretti con `decide` sui due edge di Gauss e su `Nat.gcdA` non sono parte della release: gli edge usano prove su insiemi vuoti e gli esempi `gcdA`, quando necessari, l'espansione esplicita già verificata.

## Tabella completa degli assiomi

Le 298 righe seguono l'ordine delle dichiarazioni nel sorgente e i rapporti reali in `checks/axioms-build.log`. Ogni insieme di dipendenze è un sottoinsieme di `propext`, `Classical.choice`, `Quot.sound`; due dichiarazioni non dipendono da alcun assioma e sono indicate con `—`. Nessun report contiene `sorryAx`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzMinimalBridge.acceleratedStep` | def | 19 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzMinimalBridge.acceleratedOrbit` | def | 23 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzMinimalBridge.parityBit` | def | 26 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzMinimalBridge.parityVector` | def | 29 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzMinimalBridge.parityWord` | def | 32 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzMinimalBridge.cycleOdds` | def | 36 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzMinimalBridge.cycleCorrection` | def | 41 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzMinimalBridge.acceleratedOrbit_zero` | theorem | 47 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzMinimalBridge.cycleOdds_zero` | theorem | 48 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzMinimalBridge.cycleCorrection_zero` | theorem | 49 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzMinimalBridge.parityWord_zero` | theorem | 51 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzMinimalBridge.parityWord_length` | theorem | 54 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzMinimalBridge.acceleratedOrbit_succ` | theorem | 57 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzMinimalBridge.parityWord_succ` | theorem | 62 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzMinimalBridge.parityBit_of_odd` | theorem | 67 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzMinimalBridge.parityBit_of_even` | theorem | 70 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzMinimalBridge.cycleOdds_eq_count_true` | theorem | 75 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzMinimalBridge.wordNext` | def | 88 | propext |
| 19 | `CollatzMinimalBridge.wordData` | def | 92 | propext |
| 20 | `CollatzMinimalBridge.wordOdds` | def | 95 | — |
| 21 | `CollatzMinimalBridge.wordCorrection` | def | 98 | propext |
| 22 | `CollatzMinimalBridge.wordData_nil` | theorem | 100 | propext |
| 23 | `CollatzMinimalBridge.wordOdds_nil` | theorem | 101 | — |
| 24 | `CollatzMinimalBridge.wordCorrection_nil` | theorem | 102 | propext |
| 25 | `CollatzMinimalBridge.wordData_snoc` | theorem | 104 | propext, Quot.sound |
| 26 | `CollatzMinimalBridge.foldl_wordNext_fst` | theorem | 109 | propext, Quot.sound |
| 27 | `CollatzMinimalBridge.wordData_time` | theorem | 118 | propext, Quot.sound |
| 28 | `CollatzMinimalBridge.wordOdds_snoc` | theorem | 123 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzMinimalBridge.wordCorrection_snoc` | theorem | 127 | propext, Quot.sound |
| 30 | `CollatzMinimalBridge.cycleCorrection_eq_wordCorrection` | theorem | 133 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzMinimalBridge.two_mul_acceleratedStep_of_even` | theorem | 151 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzMinimalBridge.two_mul_acceleratedStep_of_odd` | theorem | 158 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzMinimalBridge.affine_identity` | theorem | 169 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzMinimalBridge.IsMinimalCounterexample` | def | 199 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzMinimalBridge.two_le_size_of_three_le` | theorem | 205 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzMinimalBridge.size_bounds` | theorem | 211 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzMinimalBridge.size_lt_two_pow` | theorem | 217 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzMinimalBridge.gaussClass` | def | 226 | propext, Quot.sound |
| 39 | `CollatzMinimalBridge.gaussCanonicalResidue` | def | 231 | propext, Quot.sound |
| 40 | `CollatzMinimalBridge.three_pow_coprime_two_pow` | theorem | 234 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzMinimalBridge.three_pow_mul_gcdA` | theorem | 239 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzMinimalBridge.gaussCanonicalResidue_lt` | theorem | 248 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzMinimalBridge.gaussCanonicalResidue_eq_emod` | theorem | 255 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzMinimalBridge.gaussCanonicalResidue_modEq` | theorem | 265 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzMinimalBridge.gaussCanonicalResidue_nil` | theorem | 282 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzMinimalBridge.eq_gaussCanonicalResidue_of_modEq` | theorem | 288 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzMinimalBridge.eq_gaussCanonicalResidue_of_affine` | theorem | 304 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzMinimalBridge.gaussCanonicalResidue_parityWord` | theorem | 314 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzMinimalBridge.gaussCanonicalResidue_mem_size_shell` | theorem | 324 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzMinimalBridge.gaussCanonicalResidue_high_bits` | theorem | 333 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzMinimalBridge.minimalCounterexample_gauss_shell_and_high_bits` | theorem | 342 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzMinimalBridge.cycleOdds_le` | theorem | 367 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzMinimalBridge.cycleOdds_monotone` | theorem | 375 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzMinimalBridge.two_mul_acceleratedStep` | theorem | 380 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzMinimalBridge.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 392 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzMinimalBridge.correctionCap_odd` | theorem | 398 | propext, Quot.sound |
| 57 | `CollatzMinimalBridge.cycleCorrection_le` | theorem | 410 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzMinimalBridge.cycleCorrection_bound` | theorem | 427 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzMinimalBridge.affine_tsub_mul_le` | theorem | 434 | propext |
| 60 | `CollatzMinimalBridge.affine_endpoint_lt_iff_add` | theorem | 441 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzMinimalBridge.orbit_lt_iff_correction_add_three_pow_mul_lt` | theorem | 456 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzMinimalBridge.affine_endpoint_lt_iff_tsub` | theorem | 463 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzMinimalBridge.orbit_lt_iff_correction_lt_of_three_pow_lt` | theorem | 480 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzMinimalBridge.orbit_lt_iff_correction_lt` | theorem | 487 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzMinimalBridge.minimal_counterexample_correction_lower_bound` | theorem | 495 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzMinimalBridge.size_eq_lower_bound` | theorem | 508 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzMinimalBridge.minimal_counterexample_shell_gap_le_cap` | theorem | 513 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzMinimalBridge.minimal_counterexample_not_cap_lt_shell_gap` | theorem | 527 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzMinimalBridge.minimal_counterexample_not_cap_lt_own_shell_gap` | theorem | 535 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzMinimalBridge.cycleOdds_eventually_constant_of_bounded` | theorem | 561 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzMinimalBridge.cycleCorrection_eventually_constant_of_bounded` | theorem | 568 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzMinimalBridge.affine_numerator_eventually_constant_of_bounded` | theorem | 593 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzMinimalBridge.bounded_odds_forces_descent` | theorem | 606 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzMinimalBridge.minimal_counterexample_no_bounded_odds_descent` | theorem | 613 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzMinimalBridge.minimal_counterexample_not_exists_bounded_odds_descent` | theorem | 621 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzMinimalBridge.exists_descent_of_bounded_cycleOdds` | theorem | 631 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzMinimalBridge.tendsto_cycleOdds_of_no_descent` | theorem | 656 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzMinimalBridge.tendsto_cycleOdds_minimalCounterexample` | theorem | 671 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzMinimalBridge.IsRebelWord` | def | 696 | propext |
| 80 | `CollatzMinimalBridge.realizedParityWords` | def | 703 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzMinimalBridge.gaussRebelWordSet` | def | 707 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzMinimalBridge.gaussRebelWordCount` | def | 715 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzMinimalBridge.rebelShellResidues` | def | 719 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzMinimalBridge.gaussRebelWordNatCount` | def | 724 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzMinimalBridge.mem_rebelShellResidues` | theorem | 728 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzMinimalBridge.rebelShellResidues_card_eq_natCount` | theorem | 735 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzMinimalBridge.two_pow_shell_eq` | theorem | 742 | propext, Quot.sound |
| 88 | `CollatzMinimalBridge.mem_rebelShellResidues_lt_two_pow` | theorem | 750 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzMinimalBridge.gaussRebelWordSet_zero_left` | theorem | 758 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzMinimalBridge.gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss` | theorem | 771 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzMinimalBridge.gaussRebelWordCount_eq_natCount_of_gauss` | theorem | 818 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzMinimalBridge.gaussRebelWordCount_eq_natCount` | theorem | 828 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_1` | theorem | 843 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_2` | theorem | 847 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_2` | theorem | 849 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_3` | theorem | 853 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_3` | theorem | 855 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_3` | theorem | 857 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_4` | theorem | 861 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_4` | theorem | 863 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_4` | theorem | 865 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_4` | theorem | 867 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_5` | theorem | 871 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_5` | theorem | 873 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_5` | theorem | 875 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_5` | theorem | 877 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_5` | theorem | 879 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_6` | theorem | 883 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_6` | theorem | 885 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_6` | theorem | 887 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_6` | theorem | 889 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_6` | theorem | 891 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzMinimalBridge.gaussRebelWordNatCount_6_6` | theorem | 893 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_7` | theorem | 897 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_7` | theorem | 899 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_7` | theorem | 901 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_7` | theorem | 903 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_7` | theorem | 905 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzMinimalBridge.gaussRebelWordNatCount_6_7` | theorem | 907 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzMinimalBridge.gaussRebelWordNatCount_7_7` | theorem | 909 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_8` | theorem | 913 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_8` | theorem | 915 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_8` | theorem | 917 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_8` | theorem | 919 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_8` | theorem | 921 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzMinimalBridge.gaussRebelWordNatCount_6_8` | theorem | 923 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzMinimalBridge.gaussRebelWordNatCount_7_8` | theorem | 925 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzMinimalBridge.gaussRebelWordNatCount_8_8` | theorem | 927 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_9` | theorem | 931 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_9` | theorem | 933 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_9` | theorem | 935 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_9` | theorem | 937 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_9` | theorem | 939 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzMinimalBridge.gaussRebelWordNatCount_6_9` | theorem | 941 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzMinimalBridge.gaussRebelWordNatCount_7_9` | theorem | 943 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzMinimalBridge.gaussRebelWordNatCount_8_9` | theorem | 945 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzMinimalBridge.gaussRebelWordNatCount_9_9` | theorem | 947 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_10` | theorem | 951 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_10` | theorem | 953 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_10` | theorem | 955 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_10` | theorem | 957 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_10` | theorem | 959 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzMinimalBridge.gaussRebelWordNatCount_6_10` | theorem | 961 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzMinimalBridge.gaussRebelWordNatCount_7_10` | theorem | 963 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzMinimalBridge.gaussRebelWordNatCount_8_10` | theorem | 965 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzMinimalBridge.gaussRebelWordNatCount_9_10` | theorem | 967 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzMinimalBridge.gaussRebelWordNatCount_10_10` | theorem | 969 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_11` | theorem | 973 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_11` | theorem | 975 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_11` | theorem | 977 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_11` | theorem | 979 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_11` | theorem | 981 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzMinimalBridge.gaussRebelWordNatCount_6_11` | theorem | 983 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzMinimalBridge.gaussRebelWordNatCount_7_11` | theorem | 985 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzMinimalBridge.gaussRebelWordNatCount_8_11` | theorem | 987 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzMinimalBridge.gaussRebelWordNatCount_9_11` | theorem | 989 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzMinimalBridge.gaussRebelWordNatCount_10_11` | theorem | 991 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzMinimalBridge.gaussRebelWordNatCount_11_11` | theorem | 993 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzMinimalBridge.gaussRebelWordNatCount_1_12` | theorem | 997 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzMinimalBridge.gaussRebelWordNatCount_2_12` | theorem | 999 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzMinimalBridge.gaussRebelWordNatCount_3_12` | theorem | 1001 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzMinimalBridge.gaussRebelWordNatCount_4_12` | theorem | 1003 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzMinimalBridge.gaussRebelWordNatCount_5_12` | theorem | 1005 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzMinimalBridge.gaussRebelWordNatCount_6_12` | theorem | 1007 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzMinimalBridge.gaussRebelWordNatCount_7_12` | theorem | 1009 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzMinimalBridge.gaussRebelWordNatCount_8_12` | theorem | 1011 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzMinimalBridge.gaussRebelWordNatCount_9_12` | theorem | 1013 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzMinimalBridge.gaussRebelWordNatCount_10_12` | theorem | 1015 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzMinimalBridge.gaussRebelWordNatCount_11_12` | theorem | 1017 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzMinimalBridge.gaussRebelWordNatCount_12_12` | theorem | 1019 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzMinimalBridge.gaussRebelWordCount_1_1` | theorem | 1030 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzMinimalBridge.gaussRebelWordCount_1_2` | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzMinimalBridge.gaussRebelWordCount_2_2` | theorem | 1040 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzMinimalBridge.gaussRebelWordCount_1_3` | theorem | 1046 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzMinimalBridge.gaussRebelWordCount_2_3` | theorem | 1050 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzMinimalBridge.gaussRebelWordCount_3_3` | theorem | 1054 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzMinimalBridge.gaussRebelWordCount_1_4` | theorem | 1060 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzMinimalBridge.gaussRebelWordCount_2_4` | theorem | 1064 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzMinimalBridge.gaussRebelWordCount_3_4` | theorem | 1068 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzMinimalBridge.gaussRebelWordCount_4_4` | theorem | 1072 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzMinimalBridge.gaussRebelWordCount_1_5` | theorem | 1078 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzMinimalBridge.gaussRebelWordCount_2_5` | theorem | 1082 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzMinimalBridge.gaussRebelWordCount_3_5` | theorem | 1086 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzMinimalBridge.gaussRebelWordCount_4_5` | theorem | 1090 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzMinimalBridge.gaussRebelWordCount_5_5` | theorem | 1094 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzMinimalBridge.gaussRebelWordCount_1_6` | theorem | 1100 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzMinimalBridge.gaussRebelWordCount_2_6` | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzMinimalBridge.gaussRebelWordCount_3_6` | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzMinimalBridge.gaussRebelWordCount_4_6` | theorem | 1112 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzMinimalBridge.gaussRebelWordCount_5_6` | theorem | 1116 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzMinimalBridge.gaussRebelWordCount_6_6` | theorem | 1120 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzMinimalBridge.gaussRebelWordCount_1_7` | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzMinimalBridge.gaussRebelWordCount_2_7` | theorem | 1130 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzMinimalBridge.gaussRebelWordCount_3_7` | theorem | 1134 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzMinimalBridge.gaussRebelWordCount_4_7` | theorem | 1138 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzMinimalBridge.gaussRebelWordCount_5_7` | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzMinimalBridge.gaussRebelWordCount_6_7` | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzMinimalBridge.gaussRebelWordCount_7_7` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzMinimalBridge.gaussRebelWordCount_1_8` | theorem | 1156 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzMinimalBridge.gaussRebelWordCount_2_8` | theorem | 1160 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzMinimalBridge.gaussRebelWordCount_3_8` | theorem | 1164 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzMinimalBridge.gaussRebelWordCount_4_8` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzMinimalBridge.gaussRebelWordCount_5_8` | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzMinimalBridge.gaussRebelWordCount_6_8` | theorem | 1176 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzMinimalBridge.gaussRebelWordCount_7_8` | theorem | 1180 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzMinimalBridge.gaussRebelWordCount_8_8` | theorem | 1184 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzMinimalBridge.gaussRebelWordCount_1_9` | theorem | 1190 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzMinimalBridge.gaussRebelWordCount_2_9` | theorem | 1194 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzMinimalBridge.gaussRebelWordCount_3_9` | theorem | 1198 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzMinimalBridge.gaussRebelWordCount_4_9` | theorem | 1202 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzMinimalBridge.gaussRebelWordCount_5_9` | theorem | 1206 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzMinimalBridge.gaussRebelWordCount_6_9` | theorem | 1210 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzMinimalBridge.gaussRebelWordCount_7_9` | theorem | 1214 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzMinimalBridge.gaussRebelWordCount_8_9` | theorem | 1218 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzMinimalBridge.gaussRebelWordCount_9_9` | theorem | 1222 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzMinimalBridge.gaussRebelWordCount_1_10` | theorem | 1228 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzMinimalBridge.gaussRebelWordCount_2_10` | theorem | 1232 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzMinimalBridge.gaussRebelWordCount_3_10` | theorem | 1236 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzMinimalBridge.gaussRebelWordCount_4_10` | theorem | 1240 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzMinimalBridge.gaussRebelWordCount_5_10` | theorem | 1244 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzMinimalBridge.gaussRebelWordCount_6_10` | theorem | 1248 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzMinimalBridge.gaussRebelWordCount_7_10` | theorem | 1252 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzMinimalBridge.gaussRebelWordCount_8_10` | theorem | 1256 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzMinimalBridge.gaussRebelWordCount_9_10` | theorem | 1260 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzMinimalBridge.gaussRebelWordCount_10_10` | theorem | 1264 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzMinimalBridge.gaussRebelWordCount_1_11` | theorem | 1270 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzMinimalBridge.gaussRebelWordCount_2_11` | theorem | 1274 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzMinimalBridge.gaussRebelWordCount_3_11` | theorem | 1278 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzMinimalBridge.gaussRebelWordCount_4_11` | theorem | 1282 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzMinimalBridge.gaussRebelWordCount_5_11` | theorem | 1286 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzMinimalBridge.gaussRebelWordCount_6_11` | theorem | 1290 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzMinimalBridge.gaussRebelWordCount_7_11` | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzMinimalBridge.gaussRebelWordCount_8_11` | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzMinimalBridge.gaussRebelWordCount_9_11` | theorem | 1302 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzMinimalBridge.gaussRebelWordCount_10_11` | theorem | 1306 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzMinimalBridge.gaussRebelWordCount_11_11` | theorem | 1310 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzMinimalBridge.gaussRebelWordCount_1_12` | theorem | 1316 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzMinimalBridge.gaussRebelWordCount_2_12` | theorem | 1320 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzMinimalBridge.gaussRebelWordCount_3_12` | theorem | 1324 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzMinimalBridge.gaussRebelWordCount_4_12` | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzMinimalBridge.gaussRebelWordCount_5_12` | theorem | 1332 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzMinimalBridge.gaussRebelWordCount_6_12` | theorem | 1336 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzMinimalBridge.gaussRebelWordCount_7_12` | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzMinimalBridge.gaussRebelWordCount_8_12` | theorem | 1344 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzMinimalBridge.gaussRebelWordCount_9_12` | theorem | 1348 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzMinimalBridge.gaussRebelWordCount_10_12` | theorem | 1352 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzMinimalBridge.gaussRebelWordCount_11_12` | theorem | 1356 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzMinimalBridge.gaussRebelWordCount_12_12` | theorem | 1360 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzMinimalBridge.gaussRebelWordCount_edge_L0_k0` | theorem | 1366 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzMinimalBridge.gaussRebelWordSet_one_zero` | theorem | 1371 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzMinimalBridge.gaussRebelWordCount_edge_L1_k0` | theorem | 1382 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzMinimalBridge.parityVectorResidue` | def | 1394 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzMinimalBridge.parityVectorResidue_injective` | theorem | 1398 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzMinimalBridge.parityVectorResidue_surjective` | theorem | 1414 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzMinimalBridge.exists_parityWord_eq_of_length` | theorem | 1422 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzMinimalBridge.parityWord_gaussCanonicalResidue` | theorem | 1434 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzMinimalBridge.mem_realizedParityWords_iff` | theorem | 1447 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzMinimalBridge.mem_gaussRebelWordSet_iff` | theorem | 1463 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_2` | theorem | 1477 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_4` | theorem | 1481 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_4` | theorem | 1485 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_5` | theorem | 1489 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_5` | theorem | 1493 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_6` | theorem | 1497 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_6` | theorem | 1501 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_7` | theorem | 1505 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_7` | theorem | 1509 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzMinimalBridge.gaussRebelWordSet_empty_3_7` | theorem | 1513 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_8` | theorem | 1517 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_8` | theorem | 1521 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzMinimalBridge.gaussRebelWordSet_empty_3_8` | theorem | 1525 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzMinimalBridge.gaussRebelWordSet_empty_4_8` | theorem | 1529 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_9` | theorem | 1533 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_9` | theorem | 1537 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzMinimalBridge.gaussRebelWordSet_empty_3_9` | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzMinimalBridge.gaussRebelWordSet_empty_4_9` | theorem | 1545 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_10` | theorem | 1549 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_10` | theorem | 1553 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzMinimalBridge.gaussRebelWordSet_empty_3_10` | theorem | 1557 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzMinimalBridge.gaussRebelWordSet_empty_4_10` | theorem | 1561 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_11` | theorem | 1565 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_11` | theorem | 1569 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzMinimalBridge.gaussRebelWordSet_empty_3_11` | theorem | 1573 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzMinimalBridge.gaussRebelWordSet_empty_4_11` | theorem | 1577 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzMinimalBridge.gaussRebelWordSet_empty_1_12` | theorem | 1581 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzMinimalBridge.gaussRebelWordSet_empty_2_12` | theorem | 1585 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzMinimalBridge.gaussRebelWordSet_empty_3_12` | theorem | 1589 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzMinimalBridge.gaussRebelWordSet_empty_4_12` | theorem | 1593 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzMinimalBridge.FiniteSupportNonTrapping` | def | 1614 | propext, Quot.sound |
| 290 | `CollatzMinimalBridge.not_isRebelWord_parityWord_iff` | theorem | 1623 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzMinimalBridge.eventually_not_isRebelWord_parityWord` | theorem | 1629 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzMinimalBridge.eventually_nonrebel_growth_of_nonTrapping` | theorem | 1650 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzMinimalBridge.correction_lower_bound_of_le_orbit` | theorem | 1663 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzMinimalBridge.minimalCounterexample_eventually_nonrebel_correction` | theorem | 1676 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzMinimalBridge.minimalCounterexample_rebelSteps_finite` | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzMinimalBridge.minimalCounterexample_rebelSteps_not_infinite` | theorem | 1705 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzMinimalBridge.minimalCounterexample_correctedNonrebelSteps_infinite` | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzMinimalBridge.minimalCounterexample_nonrebelSteps_infinite` | theorem | 1731 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
