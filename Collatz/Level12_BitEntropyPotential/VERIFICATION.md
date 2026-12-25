# Level 12 BitEntropyPotential — verification record

## Status

**Gate Siege: `PROVED #33. The argument was checked by: lean, model.` Anche `compute` è PASS.**

**Build diretta: PASS. Build Lake: PASS. Audit degli assiomi: PASS. Ricalcolo indipendente: PASS.**

Sorgente consegnato: `Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean`.

- Lunghezza: 1276 linee; SHA-256 `4865427e3d72603484be3edbee70d4fd7fca2e2d9e1a98d6ed6ac63ca204327f`.
- Lean 4.33.1; solo `import Mathlib`; `warningAsError` attivo e mai disabilitato.
- `lake env lean -o ... CollatzBitPotential.lean`: PASS; vedere `checks/module-direct.log` e `.time`.
- `lake build Collatz`: PASS, 8719 job in 4.24 s dopo la build completa.
- `lake build`: PASS, 8731 job in 1:46.27; RSS massimo 7.304.576 KB.
- Dichiarazioni pubbliche e rapporti reali `#print axioms`: **187/187**.
- Helper privati: 5, coperti dalla build del modulo.
- Attributi: 19, tutti `simp`; nessun comando `attribute` autonomo; zero nomi con apostrofo.
- Assiomi osservati: solo `propext`, `Classical.choice`, `Quot.sound`.
- Dopo aver eliminato commenti e stringhe: zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assiomi custom o opzioni kernel-skip.
- Test fail-closed del generatore di audit: 4/4 PASS.
- `checks/SHA256SUMS`: 86 artefatti; assemblatore e generatore byte-idempotenti. Tutti gli otto manifest dei Livelli 4–11 passano.

## Correzioni obbligatorie e confini

1. **Finestra lineare falsa.** `no_goodTime_27` prova che per ogni `k`, `k ≤ 2*cycleOdds 27 k`. Quindi `bitWindow_12_16384_false` e `not_linearBitWindowCollatzConjecture` sono teoremi, non commenti o limiti della build.
2. **Nessun certificato `c = 12`.** La falsità è già visibile a 27. La parte valida `3 ≤ n < 27` è certificata da sei chunk da quattro input. Il profilo completo 14.753/1.628 è un audit Python separato.
3. **`Nat.popCount` locale.** La toolchain non fornisce quel nome; il sorgente usa `n.bits.count true` e dimostra le ricorrenze e il bound `popCount ≤ size`.
4. **Positività esplicita.** Il decremento `zeroBits` richiede `2 ≤ n`; il bilancio a blocchi richiede `0 < n`; la strictness `zeroBits < size` richiede `0 < n`.
5. **Collasso corretto.** `trailing_one_block` usa `Odd m`, `1 ≤ r`, `n+1 = 2^r*m` e dà tutti gli stati dispari iniziali, l'endpoint `3^r*m-1` pari e `popCount n = popCount(m-1)+r`.
6. **Nessuna formula uniforme falsa.** Per `r = 1,2,3,4`, i teoremi `no_uniform_endpoint_zeroBits_variation_r1`–`_r4` escludono una costante `d` comune per la variazione endpoint. Le righe kernel mostrano i valori effettivi di size/popCount/potenziale.
7. **Ponte vacuo eliminato.** `bitPotentialDriftHypothesis_of_linearBitWindow` non è più presente: nessuna implicazione viene esportata dalla finestra falsa. In compenso `zeroBits_orbit_block_le_iff_size_orbit_add_k_le` dimostra che il bilancio zero-bit è esattamente equivalente a `size_orbit_add_k_le`, senza ipotesi di positività.
8. **Conseguenze non vacue dal drift.** Drift implica convergenza accelerata per induzione sul potenziale, standard per simulazione e Carry per arrivo a 1. Non viene inferito Carry dallo stesso testimone di drift. A `850`, sparsità e calo di size non danno calo del potenziale.
9. **Drift come frontiera aperta.** `BitPotentialDriftHypothesis` è una premessa condizionale aperta e non viene abitata; non viene più dedotta dalla proposizione lineare confutata. Nessuna affermazione incondizionata di Collatz.

## Comandi e risultati osservati

Dalla radice del progetto:

```bash
lake env lean -o Collatz/Level12_BitEntropyPotential/CollatzBitPotential.olean \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean
lake build Collatz
lake build
python3 Collatz/Level12_BitEntropyPotential/work/independent_checks.py
python3 Collatz/Level12_BitEntropyPotential/work/audit_release.py \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean \
  --module Collatz.Level12_BitEntropyPotential.CollatzBitPotential \
  --out Collatz/Level12_BitEntropyPotential/checks/release
lake env lean Collatz/Level12_BitEntropyPotential/checks/release/Axioms.lean \
  > Collatz/Level12_BitEntropyPotential/checks/release/axioms.log 2>&1
python3 Collatz/Level12_BitEntropyPotential/work/audit_release.py \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean \
  --module Collatz.Level12_BitEntropyPotential.CollatzBitPotential \
  --out Collatz/Level12_BitEntropyPotential/checks/release \
  --check-log Collatz/Level12_BitEntropyPotential/checks/release/axioms.log
lake env lean Collatz/Level12_BitEntropyPotential/checks/KeyStatements.lean
(cd Collatz/Level12_BitEntropyPotential/work && python3 -m unittest -v test_audit_release.py)
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level12_BitEntropyPotential
(cd Collatz/Level12_BitEntropyPotential && sha256sum -c checks/SHA256SUMS)
```

| Controllo | Esito | Evidenza |
|---|---|---|
| Build diretta e `.olean` | PASS, zero errori/warning | `checks/module-direct.log`, `.time` |
| `lake build Collatz` | PASS, 8719 job | `checks/lake-collatz.log`, `.time` |
| `lake build` completo | PASS, 8731 job | `checks/lake-all.log`, `.time` |
| Manifest sorgente | PASS, 187 pubbliche, 5 private | `checks/release/source-summary.json` |
| Assiomi pubblici | PASS, 187/187 solo standard | `checks/release/axioms.log`, `axioms-summary.json` |
| Attributi/apostrofi | 19 `simp`, zero apostrofi | `checks/source-audit.log` |
| Firme esportate | PASS | `checks/key-statements.log` |
| Test del generatore | 4/4 PASS | `checks/audit-unit-tests.log` |
| Ricalcolo indipendente | PASS | `checks/independent-checks.log`, `work/audit_summary.json` |
| Gate Siege | **PROVED #33**, `lean`, `model`; anche `compute` PASS | `checks/siege-gate.log`, `ledger.md` |

La riparazione strutturale non richiede modifiche a Lake e preserva i risultati validi del modulo; i Livelli 1–11 non sono stati cambiati.

## Ricalcolo indipendente

`work/independent_checks.py` usa interi Python a precisione arbitraria e verifica:

- prefisso `1 ≤ k ≤ 70` di 27 e 1000 coppie del ciclo terminale, con margini 12/13;
- tutti i 16.381 input del profilo, con 14.753 successi, 1.628 assenze e massimo rapporto finito `65/14`;
- 10.000 controlli di invarianza Hamming nei passi pari;
- 23.920 controlli del bilancio a blocchi;
- run pari per tutti `1 ≤ n ≤ 4096`, con massimo `v2 = 12`;
- 256 blocchi trailing-one per `r = 1,2,3,4`, incluse le identità size/popCount/zeroBits/potenziale;
- 2.112 controlli del ponte temporale ordinario/accelerato;
- i controesempi same-k 19 e 35 e l'anchor 850 tramite i componenti Python separati.

Ulteriori replay indipendenti coprono 2.048 blocchi trailing-one fino a `r = 16`, il prefisso e la coda di 27, i casi piccoli di drift e le quattro non-uniformità. Non vengono usati risultati web o letteratura esterna: gli enunciati sono autocontenuti e verificati localmente.

## Assemblaggio e sciame

Ultramath `smxz2k2j1` usa otto membri `moonshotai/kimi-k3.1-pro`. I sette componenti accettati e ricompilati dal coordinatore sono A (Hamming), B (trailing-one), C (run pari), D (finestra), E (potenziale), F (audit avversario) e G (ponte temporale). La seconda integrazione H, opzionale, ricompila con 207 dichiarazioni pubbliche ma non è stata unita: il rilascio completo del coordinatore era già verificato. Lo swarm è stato chiuso come **solved** dopo il gate.

`work/assemble_release.py` conserva le dichiarazioni controllate, elimina solo le basi duplicate elencate esplicitamente ed emette una sola semantica canonica `Odd → 1`. Gli errori di assemblaggio iniziali (binder, namespace, linter) sono stati corretti prima della build finale; non sono presenti buchi o assiomi aggiunti.

## Tabella reale completa degli assiomi

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `Nat.popCount` | — | def | 31 | propext, Quot.sound |
| 2 | `Nat.popCount_zero` | @[simp] | theorem | 33 | propext, Quot.sound |
| 3 | `Nat.popCount_one` | @[simp] | theorem | 35 | propext, Quot.sound |
| 4 | `CollatzBitPotential.acceleratedStep` | — | def | 45 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzBitPotential.acceleratedOrbit` | — | def | 49 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzBitPotential.cycleOdds` | — | def | 52 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzBitPotential.zeroBits` | — | def | 57 | propext, Quot.sound |
| 8 | `CollatzBitPotential.bitPotential` | — | def | 60 | propext, Quot.sound |
| 9 | `CollatzBitPotential.LinearBitWindowCollatzConjecture` | — | def | 64 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzBitPotential.BitPotentialDriftHypothesis` | — | def | 71 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzBitPotential.AcceleratedCollatzConjecture` | — | def | 77 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzBitPotential.CarryOverflowNonPersistence` | — | def | 81 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzBitPotential.standardStep` | — | def | 86 | Nessuno |
| 14 | `CollatzBitPotential.standardOrbit` | — | def | 90 | Nessuno |
| 15 | `CollatzBitPotential.StandardCollatzConjecture` | — | def | 93 | Nessuno |
| 16 | `CollatzBitPotential.acceleratedOrbit_zero` | @[simp] | theorem | 96 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzBitPotential.standardOrbit_zero` | @[simp] | theorem | 98 | Nessuno |
| 18 | `CollatzBitPotential.cycleOdds_zero` | @[simp] | theorem | 100 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzBitPotential.acceleratedOrbit_succ` | — | theorem | 102 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzBitPotential.standardOrbit_succ` | — | theorem | 106 | propext, Quot.sound |
| 21 | `CollatzBitPotential.acceleratedOrbit_add` | — | theorem | 110 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzBitPotential.cycleOdds_succ` | — | theorem | 115 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzBitPotential.acceleratedStep_one` | @[simp] | theorem | 119 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzBitPotential.acceleratedStep_two` | @[simp] | theorem | 122 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzBitPotential.acceleratedStep_pos` | — | theorem | 126 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzBitPotential.acceleratedOrbit_pos` | — | theorem | 137 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzBitPotential.orbit_27_prefix_anchor` | — | theorem | 146 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzBitPotential.cycleOdds_27_finite_prefix` | — | theorem | 152 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzBitPotential.orbit_27_tail` | — | theorem | 157 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzBitPotential.two_mul_cycleOdds_27_ge` | — | theorem | 185 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzBitPotential.not_linearBitWindowCollatzConjecture` | — | theorem | 200 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzBitPotential.small_potential_drift_3_to_7` | — | theorem | 208 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzBitPotential.suggested_size_inequality_iff` | — | theorem | 220 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzBitPotential.suggested_size_four_counterexample` | — | theorem | 225 | Nessuno |
| 35 | `CollatzBitPotential.odd_step_potential_increase_three` | — | theorem | 230 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzBitPotential.acceleratedCollatzConjecture_of_bitPotentialDrift` | — | theorem | 237 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzBitPotential.exists_standardOrbit_eq_acceleratedOrbit` | — | theorem | 269 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzBitPotential.standardCollatzConjecture_of_acceleratedCollatz` | — | theorem | 290 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzBitPotential.standardCollatzConjecture_of_bitPotentialDrift` | — | theorem | 298 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzBitPotential.carryOverflowNonPersistence_of_acceleratedCollatz` | — | theorem | 306 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzBitPotential.carryOverflowNonPersistence_of_bitPotentialDrift` | — | theorem | 320 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzBitPotential.potential_drop_not_same_k_carry` | — | theorem | 328 | propext, Classical.choice, Quot.sound |
| 43 | `Nat.popCount_two` | @[simp] | theorem | 337 | propext, Quot.sound |
| 44 | `Nat.popCount_two_mul` | @[simp] | theorem | 339 | propext, Quot.sound |
| 45 | `Nat.popCount_two_mul_add_one` | @[simp] | theorem | 344 | propext, Quot.sound |
| 46 | `Nat.popCount_le_size` | — | theorem | 349 | propext, Quot.sound |
| 47 | `Nat.popCount_mul_two_pow` | — | theorem | 352 | propext, Quot.sound |
| 48 | `Nat.popCount_pos` | — | theorem | 360 | propext, Classical.choice, Quot.sound |
| 49 | `Nat.size_mul_two_pow` | — | theorem | 374 | propext, Quot.sound |
| 50 | `CollatzBitPotential.zeroBits_add_popCount` | @[simp] | theorem | 379 | propext, Quot.sound |
| 51 | `CollatzBitPotential.cycleOdds_succ_of_even` | — | theorem | 382 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzBitPotential.cycleOdds_succ_of_odd` | — | theorem | 387 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzBitPotential.two_mul_acceleratedStep_of_even` | — | theorem | 391 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzBitPotential.two_mul_acceleratedStep_of_odd` | — | theorem | 395 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzBitPotential.size_acceleratedStep_add_one_of_even` | — | theorem | 403 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzBitPotential.size_acceleratedStep_le_add_one_of_odd` | — | theorem | 416 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzBitPotential.popCount_acceleratedStep_of_even` | @[simp] | theorem | 427 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzBitPotential.zeroBits_acceleratedStep_add_one_of_even` | — | theorem | 435 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzBitPotential.zeroBits_acceleratedStep_of_even` | — | theorem | 444 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzBitPotential.size_orbit_add_k_le` | — | theorem | 448 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzBitPotential.zeroBits_orbit_block_le` | — | theorem | 468 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzBitPotential.zeroBits_orbit_block_le_iff_size_orbit_add_k_le` | — | theorem | 474 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzBitPotential.bit_edge_values` | — | theorem | 479 | propext, Quot.sound |
| 64 | `CollatzBitPotential.zero_even_step_counterexample` | — | theorem | 484 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzBitPotential.one_two_step_values` | — | theorem | 488 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzBitPotential.zero_block_counterexample` | — | theorem | 494 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzBitPotential.small_block_checks` | — | theorem | 498 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzBitPotential.zeroBits_zero` | @[simp] | theorem | 506 | propext, Quot.sound |
| 69 | `CollatzBitPotential.zeroBits_one` | @[simp] | theorem | 507 | propext, Quot.sound |
| 70 | `CollatzBitPotential.zeroBits_lt_size` | — | theorem | 508 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzBitPotential.zeroBits_mul_two_pow` | — | theorem | 513 | propext, Quot.sound |
| 72 | `CollatzBitPotential.acceleratedStep_zero` | @[simp] | theorem | 519 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzBitPotential.acceleratedStep_two_mul` | — | theorem | 521 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzBitPotential.acceleratedOrbit_succ_shift` | — | theorem | 523 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzBitPotential.acceleratedOrbit_succ_apply` | — | theorem | 526 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzBitPotential.acceleratedOrbit_two_mul` | — | theorem | 529 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzBitPotential.acceleratedOrbit_two_pow_mul` | — | theorem | 532 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzBitPotential.acceleratedOrbit_two_pow_mul_of_le` | — | theorem | 541 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzBitPotential.even_two_pow_mul` | — | theorem | 551 | propext |
| 80 | `CollatzBitPotential.acceleratedOrbit_padicValNat_two` | — | theorem | 556 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzBitPotential.odd_divMaxPow_two` | — | theorem | 564 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzBitPotential.even_acceleratedOrbit_of_lt_padicValNat_two` | — | theorem | 567 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzBitPotential.odd_acceleratedOrbit_padicValNat_two` | — | theorem | 576 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzBitPotential.initial_even_run_eq_padicValNat_two` | — | theorem | 580 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzBitPotential.initial_even_run_iff` | — | theorem | 591 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzBitPotential.acceleratedOrbit_zero_input` | — | theorem | 600 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzBitPotential.size_eq_endpoint_add_padicValNat_two` | — | theorem | 604 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzBitPotential.zeroBits_eq_endpoint_add_padicValNat_two` | — | theorem | 617 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzBitPotential.padicValNat_two_le_zeroBits` | — | theorem | 630 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzBitPotential.initial_even_run_length_bounds` | — | theorem | 634 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzBitPotential.edge_one` | — | theorem | 637 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzBitPotential.edge_one_strict` | — | theorem | 639 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzBitPotential.edge_two` | — | theorem | 640 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzBitPotential.edge_zero_not_strict` | — | theorem | 648 | propext, Quot.sound |
| 95 | `CollatzBitPotential.edge_zero` | — | theorem | 649 | propext, Classical.choice, Quot.sound |
| 96 | `Nat.popCount_bit` | @[simp] | theorem | 659 | propext, Quot.sound |
| 97 | `Nat.popCount_bit_false` | @[simp] | theorem | 663 | propext, Quot.sound |
| 98 | `Nat.popCount_bit_true` | @[simp] | theorem | 666 | propext, Quot.sound |
| 99 | `Nat.popCount_two_pow_mul_sub_one` | — | theorem | 669 | propext, Quot.sound |
| 100 | `Nat.size_two_pow_mul_sub_one` | — | theorem | 685 | propext, Quot.sound |
| 101 | `CollatzBitPotential.popCount_of_add_one_eq_two_pow_mul` | — | theorem | 703 | propext, Quot.sound |
| 102 | `CollatzBitPotential.odd_acceleratedOrbit_of_add_one_eq_two_pow_mul` | — | theorem | 774 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzBitPotential.acceleratedOrbit_of_add_one_eq_two_pow_mul` | — | theorem | 781 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzBitPotential.even_acceleratedOrbit_of_add_one_eq_two_pow_mul` | — | theorem | 786 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzBitPotential.size_of_add_one_eq_two_pow_mul` | — | theorem | 791 | propext, Quot.sound |
| 106 | `CollatzBitPotential.zeroBits_of_add_one_eq_two_pow_mul` | — | theorem | 797 | propext, Quot.sound |
| 107 | `CollatzBitPotential.bitPotential_of_add_one_eq_two_pow_mul` | — | theorem | 805 | propext, Quot.sound |
| 108 | `CollatzBitPotential.initial_trailing_one_variation_r1` | — | theorem | 813 | propext, Quot.sound |
| 109 | `CollatzBitPotential.initial_trailing_one_variation_r2` | — | theorem | 824 | propext, Quot.sound |
| 110 | `CollatzBitPotential.initial_trailing_one_variation_r3` | — | theorem | 835 | propext, Quot.sound |
| 111 | `CollatzBitPotential.initial_trailing_one_variation_r4` | — | theorem | 846 | propext, Quot.sound |
| 112 | `CollatzBitPotential.no_uniform_endpoint_zeroBits_variation_r1` | — | theorem | 857 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzBitPotential.no_uniform_endpoint_zeroBits_variation_r2` | — | theorem | 871 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzBitPotential.no_uniform_endpoint_zeroBits_variation_r3` | — | theorem | 886 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzBitPotential.no_uniform_endpoint_zeroBits_variation_r4` | — | theorem | 901 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzBitPotential.small_r_two_one_potential_values` | — | theorem | 916 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzBitPotential.small_r_two_one_potential_not_dropping` | — | theorem | 922 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzBitPotential.trailing_one_block` | — | theorem | 928 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzBitPotential.scan` | — | def | 942 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzBitPotential.GoodTime` | — | def | 947 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzBitPotential.FastGoodTime` | — | def | 949 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzBitPotential.fastGoodTimeDecidable` | — | instance | 951 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzBitPotential.scan_zero` | @[simp] | theorem | 954 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzBitPotential.scan_succ` | — | theorem | 955 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzBitPotential.scan_fst` | — | theorem | 959 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzBitPotential.cycleOdds_eq_scan` | — | theorem | 965 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzBitPotential.cycleOdds_eq_count` | — | theorem | 970 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzBitPotential.fastGoodTime_iff` | — | theorem | 975 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzBitPotential.findGoodFrom` | — | def | 978 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzBitPotential.findGood` | — | def | 982 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzBitPotential.findGoodFrom_some` | — | theorem | 984 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzBitPotential.findGoodFrom_none` | — | theorem | 998 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzBitPotential.findGood_some` | — | theorem | 1014 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzBitPotential.findGoodFrom_some_before` | — | theorem | 1018 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzBitPotential.findGood_none` | — | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzBitPotential.findGood_some_first` | — | theorem | 1040 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzBitPotential.chunkCertified` | — | def | 1045 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzBitPotential.chunkCertified_sound` | — | theorem | 1048 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzBitPotential.chunkCertified_sound_union` | — | theorem | 1057 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzBitPotential.scan_27_70` | — | theorem | 1065 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzBitPotential.orbit_27_70` | — | theorem | 1067 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzBitPotential.cycleOdds_27_70` | — | theorem | 1069 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzBitPotential.cycleOdds_27_71` | — | theorem | 1071 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzBitPotential.cycle_27` | — | theorem | 1074 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzBitPotential.cycleOdds_27_initial` | — | theorem | 1100 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzBitPotential.no_goodTime_27` | — | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzBitPotential.chunk_3_7` | — | theorem | 1122 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzBitPotential.chunk_7_11` | — | theorem | 1123 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzBitPotential.chunk_11_15` | — | theorem | 1124 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzBitPotential.chunk_15_19` | — | theorem | 1125 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzBitPotential.chunk_19_23` | — | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzBitPotential.chunk_23_27` | — | theorem | 1127 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzBitPotential.bitWindow_12_below_27` | — | theorem | 1128 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzBitPotential.no_window_27` | — | theorem | 1139 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzBitPotential.bitWindow_12_16384_false` | — | theorem | 1143 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzBitPotential.linearBitWindowCollatzConjecture_false` | — | theorem | 1149 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzBitPotential.Audit.acceleratedStep` | — | def | 1157 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzBitPotential.Audit.acceleratedOrbit` | — | def | 1159 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzBitPotential.Audit.cycleOdds` | — | def | 1160 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzBitPotential.Audit.zeroBits` | — | def | 1163 | propext, Quot.sound |
| 161 | `CollatzBitPotential.Audit.bitPotential` | — | def | 1164 | propext, Quot.sound |
| 162 | `CollatzBitPotential.Audit.UniformBlockDrop` | — | def | 1166 | propext, Quot.sound |
| 163 | `CollatzBitPotential.Audit.UniformBlockNonDrop` | — | def | 1169 | propext, Quot.sound |
| 164 | `CollatzBitPotential.Audit.not_uniformBlockDrop_of_witness` | — | theorem | 1172 | propext, Quot.sound |
| 165 | `CollatzBitPotential.Audit.not_uniformBlockNonDrop_of_witness` | — | theorem | 1177 | propext, Quot.sound |
| 166 | `CollatzBitPotential.Audit.popCount_api_anchors` | — | theorem | 1182 | propext, Quot.sound |
| 167 | `CollatzBitPotential.Audit.edge_zero` | — | theorem | 1187 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzBitPotential.Audit.edge_one` | — | theorem | 1191 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzBitPotential.Audit.edge_two` | — | theorem | 1195 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzBitPotential.Audit.zeroBits_strict_fails_at_zero` | — | theorem | 1200 | propext, Quot.sound |
| 171 | `CollatzBitPotential.Audit.dropping_block_rows` | — | theorem | 1202 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzBitPotential.Audit.dropping_block_bit_values` | — | theorem | 1212 | propext, Quot.sound |
| 173 | `CollatzBitPotential.Audit.trailing_one_input_formula_anchors` | — | theorem | 1222 | propext, Quot.sound |
| 174 | `CollatzBitPotential.Audit.trailing_one_wrong_popcount_formula` | — | theorem | 1233 | propext, Quot.sound |
| 175 | `CollatzBitPotential.Audit.trailing_one_wrong_size_formula` | — | theorem | 1236 | propext, Quot.sound |
| 176 | `CollatzBitPotential.Audit.uniformBlockDrop_one_false` | — | theorem | 1239 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzBitPotential.Audit.uniformBlockNonDrop_one_false` | — | theorem | 1241 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzBitPotential.Audit.uniformBlockDrop_two_false` | — | theorem | 1243 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzBitPotential.Audit.uniformBlockNonDrop_two_false` | — | theorem | 1245 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzBitPotential.Audit.uniformBlockDrop_three_false` | — | theorem | 1247 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzBitPotential.Audit.uniformBlockNonDrop_three_false` | — | theorem | 1249 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzBitPotential.Audit.uniformBlockDrop_four_false` | — | theorem | 1251 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzBitPotential.Audit.uniformBlockNonDrop_four_false` | — | theorem | 1253 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzBitPotential.Audit.potential_drop_not_same_time_carry_19` | — | theorem | 1255 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzBitPotential.Audit.potential_drop_not_same_time_carry_35` | — | theorem | 1261 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzBitPotential.Audit.suggested_size_inequality_iff` | — | theorem | 1266 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzBitPotential.Audit.sparse_size_drop_not_potential_drop_850` | — | theorem | 1269 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
