# Verification — Level 18 Transfer Operator

## Esito

**Release verificata.** Il modulo è autonomo, compila senza errori o warning e usa soltanto gli assiomi standard ammessi. La precedente affermazione che `truncTransfer` fosse l'identità è refutata; il risultato dimostrato è il mixing finito esatto al tempo $K$ per $K=4,6$, con non-uniformità al tempo $K-1$.

## Identità del sorgente

- File: `Collatz/Level18_TransferOperator/CollatzTransferOperator.lean`.
- Lunghezza: 2043 linee; 88170 byte.
- SHA-256: `589165900e4e9b26a41745cca91726e3e2a248c8718f8907098b8ce7a6f00a2d`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 20000` e `maxHeartbeats 1000000` regolano soltanto elaborazione e riduzione ordinaria; nessun controllo del kernel viene saltato.
- Costrutti vietati trovati da `checks/verify_release.py`: zero per `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `axiom`.

## Build e risorse

| Verifica | Esito | Tempo | Picco RSS (byte) |
|---|---|---:|---:|
| Solo `import Mathlib` | PASS, exit 0 | 0:02.01 | 6.911.750.144 |
| Candidato integrato | PASS, zero errori/warning | 74.13 s | 7.722.258.432 |
| Build diretta installata | PASS, zero errori/warning | 1:18.93 | 7.738.613.760 |
| Sorgente esatto + 212 `#print axioms` | PASS, zero errori/warning | 1:17.81 | 7.727.595.520 |
| `lake build Collatz` | PASS, 8725 job, zero errori/warning | 1:19.92 | 7.770.009.600 |
| 31 `#check` sul modulo importato | PASS | 0:02.34 | 6.926.503.936 |

- Baseline: 6.911.750.144 byte.
- Massimo picco osservato: 7.770.009.600 byte, quindi sotto 8,5 GB decimali.
- Massimo scarto rispetto alla baseline: 858.259.456 byte, quindi sotto 1,5 GB decimali.
- Il monitor usato durante lo sviluppo ha arrestato i tentativi densi che superavano la soglia di sicurezza; quei tentativi non fanno parte del modulo finale. La release è stata misurata con `/usr/bin/time -v` senza limiti nascosti.

Comandi principali:

```bash
lean Collatz/Level18_TransferOperator/CollatzTransferOperator.lean
lake build Collatz
lake env lean Collatz/Level18_TransferOperator/checks/KeyStatements.lean
python3 Collatz/Level18_TransferOperator/checks/verify_release.py
```

## Corrispondenza matematica delle dichiarazioni

Siano $e_K(r)$ e $o_K(r)$ le due controimmagini in `Fin (2^(K+1))`. L'operatore concreto è

$$T_K\mu(r)=\frac12\left(\mu(e_K(r)\bmod 2^K)+\mu(o_K(r)\bmod 2^K)\right).$$

- **Preimmagini [P].** `preimage_iff`, `exists_unique_even_preimage` e `exists_unique_odd_preimage` dimostrano completezza e unicità separate per parità. `acceleratedStep_mod_of_modEq` dimostra la coerenza proiettiva.
- **Dualità [P].** `koopman_transfer_duality` ha il fattore esterno 2 richiesto. `transferOp_koopmanOp` è l'identità corretta e non viene confusa con l'estensione periodica.
- **Massa e positività [P].** `mass_periodicExtend`, `mass_transferOp`, `mass_truncTransfer`, `truncTransfer_nonneg` e `truncTransfer_pos` dimostrano rispettivamente raddoppio, dimezzamento, conservazione e positività. La densità costante 1 è stazionaria; quella normalizzata è `uniformProb`.
- **Identità periodica [R].** `truncTransfer_one_ne_id`, `truncTransfer4_ne_id` e `truncTransfer6_ne_id` refutano l'identità. Nessun adattatore concreto basato sulla falsa premessa $e_K(r)\bmod 2^K=r$ è presente.
- **Mixing [P].** `truncMatrix_pow_four` e `truncMatrix_pow_six` danno $T_K^K=2^{-K}J$. `truncMatrix_pow_three_ne_uniform_four` e `truncMatrix_pow_five_ne_uniform_six` escludono la stessa forma al tempo precedente. Ne seguono `truncTransfer_pow_uniform_four/six`, `stationary_uniform_four/six` e `meanZero_vanishes_four/six`.
- **Non-contrazione al primo passo [P].** `no_meanZero_one_step_contraction_4/6` usa un vettore non nullo a massa nulla la cui norma sup resta 1. Non contraddice il mixing successivo.
- **Primo momento [P].** `expected_cycleOdds_eq_half` dimostra che la media uniforme su `Fin (2^k)` è $k/2$ in $\mathbb Q$, incluso $k=0$.
- **Supporto [P].** `finiteSupport_exists_unique` e `finiteSupport_eq_residue` costruiscono il rappresentante canonico e dimostrano bit alti nulli e unicità.

### Metodo dei certificati

La matrice naturale $N_K$ conta le due controimmagini e soddisfa $T_K=\frac12 N_K$ dopo il cast a $\mathbb Q$. L'iterazione sparsa valuta soltanto due rami per stato. Un certificato sui vettori base per $K=4$ e 64 certificati separati per riga per $K=6$ dimostrano $N_K^K=J$. `Matrix.ext_of_mulVec_single`, `Matrix.map_pow` e `matrix_smul_pow` restituiscono

$$T_K^K=\left(\frac12\right)^K N_K^K=\frac1{2^K}J.$$

Il sorgente contiene 65 occorrenze di `decide` ordinario su questi piccoli problemi naturali chiusi, non tabelle di migliaia di interi e nessuna valutazione `native_decide`. I controlli sul tempo precedente sono valutazioni puntuali input=output=2.

## Limiti

- In Lean il mixing è certificato per $K=4,6$; l'audit Python indipendente copre anche $K=1,2,3,5$ ma non viene promosso a teorema Lean.
- Non è affermata una formula Lean per ogni $K$ né una contrazione uniforme al primo passo.
- Non è affermato alcun drift globale, nessuna esclusione generale dei cicli e nessuna dimostrazione della congettura di Collatz.

## Audit esterni e riproducibilità

- `checks/G-primary-replay.log` e `G-independent-replay.log`: due audit esatti PASS su preimmagini, dualità, mixing, momento e supporto.
- `checks/H-adversarial-replay.log`: audit avversario PASS sui controesempi e sulla non-contrazione.
- `checks/C-exact-replay.log`: audit C aggiornato PASS, con identità refutata e mixing esterno per $K\le6$.
- `work/matrix_audit.py`: ricalcolo razionale con la stessa convenzione matriciale del modulo; storia `False,...,True` per $K=1,\ldots,6$.
- `checks/static-audit.json`: PASS per sorgente, assiomi, log, 31 controlli chiave, 8725 job Lake e limiti RSS.
- `checks/SHA256SUMS`: manifest deterministico generato due volte e confrontato byte per byte.

## Tabella completa degli assiomi

Le 212 righe seguono l'ordine dei `#print axioms` in `checks/axioms-build.log`. «Nessuno» indica `does not depend on any axioms`; tutte le altre voci sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`. Le dichiarazioni private di D compaiono con il nome sorgente; il log conserva il loro nome interno completo.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzTransferOperator.acceleratedStep` | def | 9 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzTransferOperator.acceleratedOrbit` | def | 13 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzTransferOperator.cycleOdds` | def | 16 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzTransferOperator.Obs` | abbrev | 21 | propext |
| 5 | `CollatzTransferOperator.residue` | def | 24 | propext |
| 6 | `CollatzTransferOperator.stepResidue` | def | 28 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzTransferOperator.acceleratedOrbit_succ` | theorem | 32 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzTransferOperator.acceleratedStep_of_even` | lemma | 50 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzTransferOperator.acceleratedStep_of_odd` | lemma | 54 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzTransferOperator.coprime_three_two_pow_succ` | lemma | 61 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzTransferOperator.coprimeMulMod` | def | 68 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzTransferOperator.coprimeMulMod_spec` | lemma | 70 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzTransferOperator.coprimeMulMod_lt` | lemma | 85 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzTransferOperator.coprimeMulMod_unique` | lemma | 89 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzTransferOperator.evenPreimage` | def | 97 | propext, Quot.sound |
| 16 | `CollatzTransferOperator.oddPreimage` | def | 105 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzTransferOperator.evenPreimage_even` | lemma | 112 | propext, Quot.sound |
| 18 | `CollatzTransferOperator.acceleratedStep_evenPreimage` | lemma | 118 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzTransferOperator.evenPreimage_mod` | lemma | 124 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzTransferOperator.oddPreimage_numerator_modEq` | lemma | 131 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzTransferOperator.oddPreimage_unique_modEq` | lemma | 149 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzTransferOperator.oddPreimage_odd` | lemma | 155 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzTransferOperator.oddPreimage_mod` | lemma | 175 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzTransferOperator.evenPreimage_ne_oddPreimage` | lemma | 191 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzTransferOperator.acceleratedStep_modEq_of_modEq_two_mul` | lemma | 201 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzTransferOperator.modEq_two_pow_succ_of_acceleratedStep_modEq` | lemma | 225 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzTransferOperator.acceleratedStep_mod_of_modEq` | theorem | 256 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzTransferOperator.acceleratedStep_mod_reduce` | theorem | 261 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzTransferOperator.preimage_unique_of_even` | lemma | 268 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzTransferOperator.preimage_unique_of_odd` | lemma | 280 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzTransferOperator.exists_unique_even_preimage` | theorem | 293 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzTransferOperator.exists_unique_odd_preimage` | theorem | 301 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzTransferOperator.preimage_eq_even_or_odd` | theorem | 309 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzTransferOperator.preimage_iff` | theorem | 320 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzTransferOperator.twoPreimagePair` | def | 336 | Nessuno |
| 36 | `CollatzTransferOperator.koopmanOf` | def | 340 | Nessuno |
| 37 | `CollatzTransferOperator.transferOfPreimages` | def | 344 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzTransferOperator.twoPreimagePair_bijective` | theorem | 350 | propext |
| 39 | `CollatzTransferOperator.sum_duality_of_twoPreimages` | theorem | 374 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzTransferOperator.transferOfPreimages_koopmanOf` | theorem | 405 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzTransferOperator.transferOfPreimages_uniform_measure_invariant` | theorem | 413 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzTransferOperator.koopmanOp` | def | 424 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzTransferOperator.transferOp` | def | 428 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzTransferOperator.stepResidue_evenPreimage` | lemma | 430 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzTransferOperator.stepResidue_oddPreimage` | lemma | 435 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzTransferOperator.koopman_transfer_duality_of_preimages` | theorem | 442 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzTransferOperator.koopman_transfer_duality` | theorem | 463 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzTransferOperator.uniform_measure_invariant` | theorem | 477 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzTransferOperator.transferOp_koopmanOp` | theorem | 486 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzTransferOperator.periodicExtend` | def | 503 | propext |
| 51 | `CollatzTransferOperator.truncMatrix` | def | 507 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzTransferOperator.truncTransfer` | def | 513 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzTransferOperator.truncTransfer_eq_transfer_periodic` | theorem | 517 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzTransferOperator.truncTransfer_iterate` | theorem | 536 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzTransferOperator.uniformMatrix` | def | 548 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzTransferOperator.mass` | def | 552 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzTransferOperator.uniformProb` | def | 555 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzTransferOperator.uniformMatrix_mulVec` | theorem | 558 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzTransferOperator.iterate_stationary` | theorem | 565 | propext, Quot.sound |
| 60 | `CollatzTransferOperator.truncNatMatrix` | def | 572 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzTransferOperator.natOnesMatrix` | def | 578 | propext |
| 62 | `CollatzTransferOperator.natTruncTransfer` | def | 582 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzTransferOperator.natTruncTransfer_eq_mulVec` | theorem | 587 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzTransferOperator.natTruncTransfer_iterate` | theorem | 605 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzTransferOperator.natTruncTransfer_basis_four` | theorem | 616 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzTransferOperator.truncNatMatrix_pow_of_basis` | theorem | 628 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzTransferOperator.ratNatMatrix` | def | 639 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzTransferOperator.truncMatrix_eq_smul_ratNat` | theorem | 643 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzTransferOperator.matrix_smul_pow` | theorem | 651 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzTransferOperator.truncNatMatrix_pow_four` | theorem | 661 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzTransferOperator.truncMatrix_pow_four` | theorem | 665 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_0` | theorem | 673 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_1` | theorem | 682 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_2` | theorem | 691 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_3` | theorem | 700 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_4` | theorem | 709 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_5` | theorem | 718 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_6` | theorem | 727 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_7` | theorem | 736 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_8` | theorem | 745 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_9` | theorem | 754 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_10` | theorem | 763 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_11` | theorem | 772 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_12` | theorem | 781 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_13` | theorem | 790 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_14` | theorem | 799 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_15` | theorem | 808 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_16` | theorem | 817 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_17` | theorem | 826 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_18` | theorem | 835 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_19` | theorem | 844 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_20` | theorem | 853 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_21` | theorem | 862 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_22` | theorem | 871 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_23` | theorem | 880 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_24` | theorem | 889 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_25` | theorem | 898 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_26` | theorem | 907 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_27` | theorem | 916 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_28` | theorem | 925 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_29` | theorem | 934 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_30` | theorem | 943 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_31` | theorem | 952 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_32` | theorem | 961 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_33` | theorem | 970 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_34` | theorem | 979 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_35` | theorem | 988 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_36` | theorem | 997 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_37` | theorem | 1006 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_38` | theorem | 1015 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_39` | theorem | 1024 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_40` | theorem | 1033 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_41` | theorem | 1042 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_42` | theorem | 1051 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_43` | theorem | 1060 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_44` | theorem | 1069 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_45` | theorem | 1078 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_46` | theorem | 1087 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_47` | theorem | 1096 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_48` | theorem | 1105 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_49` | theorem | 1114 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_50` | theorem | 1123 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_51` | theorem | 1132 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_52` | theorem | 1141 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_53` | theorem | 1150 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_54` | theorem | 1159 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_55` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_56` | theorem | 1177 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_57` | theorem | 1186 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_58` | theorem | 1195 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_59` | theorem | 1204 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_60` | theorem | 1213 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_61` | theorem | 1222 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_62` | theorem | 1231 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzTransferOperator.natTruncTransfer_basis_six_row_63` | theorem | 1240 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzTransferOperator.natTruncTransfer_basis_six` | theorem | 1249 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzTransferOperator.truncNatMatrix_pow_six` | theorem | 1319 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzTransferOperator.truncMatrix_pow_six` | theorem | 1323 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzTransferOperator.truncTransfer_basis_three_at_two` | theorem | 1331 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzTransferOperator.truncMatrix_pow_three_ne_uniform_four` | theorem | 1339 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzTransferOperator.truncTransfer_basis_five_at_two` | theorem | 1348 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzTransferOperator.truncMatrix_pow_five_ne_uniform_six` | theorem | 1356 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzTransferOperator.truncTransfer_pow_uniform_four` | theorem | 1366 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzTransferOperator.truncTransfer_pow_uniform_six` | theorem | 1374 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzTransferOperator.stationary_uniform_four` | theorem | 1382 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzTransferOperator.stationary_uniform_six` | theorem | 1389 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzTransferOperator.meanZero_vanishes_four` | theorem | 1396 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzTransferOperator.meanZero_vanishes_six` | theorem | 1401 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzTransferOperator.uniform` | def | 1423 | propext, Quot.sound |
| 150 | `CollatzTransferOperator.extendedEquiv` | def | 1426 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzTransferOperator.mass_periodicExtend` | theorem | 1441 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzTransferOperator.mass_transferOp` | theorem | 1460 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzTransferOperator.mass_truncTransfer` | theorem | 1472 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzTransferOperator.truncTransfer_nonneg` | theorem | 1478 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzTransferOperator.truncTransfer_pos` | theorem | 1484 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzTransferOperator.uniform_stationary_truncTransfer` | theorem | 1491 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzTransferOperator.truncTransfer_norm_le` | theorem | 1502 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzTransferOperator.ne_id_of_not_stationary` | theorem | 1523 | propext |
| 159 | `CollatzTransferOperator.evenPreimage_one_zero` | lemma | 1530 | propext, Quot.sound |
| 160 | `CollatzTransferOperator.oddPreimage_one_zero` | lemma | 1536 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzTransferOperator.truncTransfer_one_delta_at_zero` | theorem | 1543 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzTransferOperator.truncTransfer_one_delta_not_stationary` | theorem | 1551 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzTransferOperator.truncTransfer_one_ne_id` | theorem | 1558 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzTransferOperator.fourSign` | def | 1563 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzTransferOperator.mass_fourSign` | theorem | 1565 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzTransferOperator.fourSign_norm_eq_one` | theorem | 1571 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzTransferOperator.contractionWitness4` | def | 1600 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzTransferOperator.contractionWitness6` | def | 1604 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzTransferOperator.mass_contractionWitness4` | theorem | 1606 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzTransferOperator.mass_contractionWitness6` | theorem | 1609 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzTransferOperator.contractionWitness4_norm` | theorem | 1612 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzTransferOperator.contractionWitness6_norm` | theorem | 1616 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzTransferOperator.contractionWitness4_ne_zero` | theorem | 1620 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzTransferOperator.contractionWitness6_ne_zero` | theorem | 1625 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzTransferOperator.evenPreimage_four_two` | lemma | 1638 | propext, Quot.sound |
| 176 | `CollatzTransferOperator.oddPreimage_four_two` | lemma | 1641 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzTransferOperator.evenPreimage_six_two` | lemma | 1647 | propext, Quot.sound |
| 178 | `CollatzTransferOperator.oddPreimage_six_two` | lemma | 1651 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzTransferOperator.truncTransfer_contractionWitness4_at_two` | theorem | 1660 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzTransferOperator.truncTransfer_contractionWitness6_at_two` | theorem | 1666 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzTransferOperator.contractionWitness4_not_stationary` | theorem | 1672 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzTransferOperator.contractionWitness6_not_stationary` | theorem | 1680 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzTransferOperator.truncTransfer4_ne_id` | theorem | 1686 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzTransferOperator.truncTransfer6_ne_id` | theorem | 1689 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzTransferOperator.truncTransfer_contractionWitness4_norm` | theorem | 1692 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzTransferOperator.truncTransfer_contractionWitness6_norm` | theorem | 1701 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzTransferOperator.no_meanZero_one_step_contraction_4` | theorem | 1713 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzTransferOperator.no_meanZero_one_step_contraction_6` | theorem | 1724 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzTransferOperator.cycleCorrection` | def | 1756 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzTransferOperator.expectedOrbit_succ` | private theorem | 1763 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzTransferOperator.expectedOrbit_succ_apply` | private theorem | 1767 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzTransferOperator.expected_two_mul_step_of_even` | private theorem | 1773 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzTransferOperator.expected_two_mul_step_of_odd` | private theorem | 1780 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzTransferOperator.expected_affine_orbit` | private theorem | 1791 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzTransferOperator.expected_step_modEq` | private theorem | 1822 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzTransferOperator.expected_orbit_modEq_two` | private theorem | 1845 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzTransferOperator.expected_affine_data_eq_of_modEq` | private theorem | 1858 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzTransferOperator.expected_orbit_add_pow_two` | private theorem | 1881 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzTransferOperator.expected_cycleOdds_pair` | private theorem | 1892 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzTransferOperator.expectedTotalOdds` | def | 1915 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzTransferOperator.expectedTotalOdds_succ` | theorem | 1919 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzTransferOperator.expected_two_mul_totalOdds` | theorem | 1939 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzTransferOperator.expected_two_mul_sum_cycleOdds` | theorem | 1952 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzTransferOperator.expected_cycleOdds_eq_half` | theorem | 1961 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzTransferOperator.expected_cycleOdds_eq_half_mul` | theorem | 1972 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzTransferOperator.finiteSupport` | def | 1985 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzTransferOperator.finiteSupport_bound` | theorem | 1989 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzTransferOperator.finiteSupport_val_eq_mod` | theorem | 1997 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzTransferOperator.finiteSupport_testBit` | theorem | 2003 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzTransferOperator.finiteSupport_unique` | theorem | 2010 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzTransferOperator.finiteSupport_exists_unique` | theorem | 2019 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzTransferOperator.finiteSupport_eq_residue` | theorem | 2037 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
