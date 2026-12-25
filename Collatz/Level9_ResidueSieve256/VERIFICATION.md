# Level 9 ResidueSieve256 — verification record

## Status

**Siege gate:** `PROVED #25. The argument was checked by: lean, model.` An independent `compute` check also passed.

The delivered module is `Collatz/Level9_ResidueSieve256/CollatzResidueSieve256.lean`.

- Source length: 3234 lines.
- Source SHA-256: `3c469e7cb76e6503d515a079728fd04abfe254694d59e2218a701c526c788836`.
- Sole import: `Mathlib`; `warningAsError` enabled.
- Named public declarations and real `#print axioms` reports: **338/338**.
- Private declarations checked by the module build: **15**.
- Attached source attributes: **16**, all `simp`.
- Apostrophe declarations covered explicitly: **3**.
- Axioms observed: only `propext`, `Classical.choice`, `Quot.sound`.
- Forbidden constructs after stripping comments and strings: zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, or custom `axiom` declarations.

The module is autonomous: no Level 1–8 source is imported or modified. The Lake configuration only adds `Collatz.Level9_ResidueSieve256.CollatzResidueSieve256`.

## Proved statement boundaries

### Affine and modular results

The module proves the exact affine identity, divisibility and quotient forms, full parity-word/affine-state invariance modulo `2^k`, and the stronger orbit congruence modulo `2^(k-j)`. Exact transport is

`T^k(n) = T^k(n%2^k) + 3^S*(n/2^k)`.

`modular_descent_of_small_odd_count` proves strict numerical descent from `3^S<2^k` and `C<(2^k-3^S)n` for any exact affine representation. The equivalence and natural-division threshold forms are also present. The literal modulus `2^0` statement is included separately as trivial.

### Complete classification and thresholds

`Survives8 r := 6≤cycleOdds r 8` is decided by ordinary kernel computation. All 256 profile rows, the explicit 37-residue survivor list, the complementary 219-residue good list, no-duplicate proofs and membership interfaces are certified. The same 37/219 counts are proved on `Finset.range 256`.

The thresholds have separate meanings:

| Bound | Status |
|---|---|
| 505 | Requested sufficient cutoff, valid but non-sharp. |
| 130 | Sharp uniform correction-ratio cutoff, with maximum `1688/13` at residue 248. |
| 26 | Least global cutoff after the finite small-input certificate; `T^8(25)=26`. |

`not_descent_iff_survives_or_exception` characterizes non-descent at time eight by a survivor residue or one of `{0,1,2,7,9,18,19,25}`. The 37 survivors are exactly the residues with at least six odd steps, not a set of inputs proved to converge or diverge.

### LSB–MSB cage and countermodels

The lower-edge distance decreases under a strict numerical decrease within one fixed size band. The general cage quantifies over every band value and yields a positive-time strict size drop by strong induction. Intermediate values may increase in size, and restart endpoints need not be consecutive in the original orbit. The bounded-gap time bound is `B*(n-2^(s-1)+1)`; `oneStep_value_descent_chain_forces_size_drop` specializes it to `k≤2^(s-1)`.

The `4↔5` oscillation is included as a countermodel: later good events and fixed size alone do not imply Carry. The earlier strengthened good-visit/non-growth proposal is separately refuted at `n=505`: its required prefix condition already fails at time one because `505↦758` increases `Nat.size` from `9` to `10`.

### Conditional Collatz closure

The minimal `HighOddDensityResidue256Conjecture` is positive-time critical descent on large survivor classes. The finite good-class certificate and the small base are proved internally, so this residual alone implies canonical `CarryOverflowNonPersistence` and accelerated convergence. Conversely convergence supplies the residual; it is exactly Collatz-strength.

The former named good-visit/non-growth definition and all four vacuous bridges have been removed. `highOddVisitNonGrowth_residue256_refuted` retains only the explicit negative result with the legacy formula expanded in its statement. `HighOddDensityResidue256Conjecture` is therefore the sole open residual frontier; it is not inhabited, and no declaration asserts Collatz unconditionally.

## Commands and observed results

Run from the repository root:

```bash
lake env lean -DwarningAsError=true \
  Collatz/Level9_ResidueSieve256/CollatzResidueSieve256.lean
lake build Collatz
lake build
python3 Collatz/Level9_ResidueSieve256/work/independent_checks.py
python3 Collatz/Level9_ResidueSieve256/work/audit_release.py \
  Collatz/Level9_ResidueSieve256/CollatzResidueSieve256.lean \
  --module Collatz.Level9_ResidueSieve256.CollatzResidueSieve256 \
  --out Collatz/Level9_ResidueSieve256/checks/release
lake env lean -DwarningAsError=true \
  Collatz/Level9_ResidueSieve256/checks/release/Axioms.lean
python3 Collatz/Level9_ResidueSieve256/work/audit_release.py \
  Collatz/Level9_ResidueSieve256/CollatzResidueSieve256.lean \
  --module Collatz.Level9_ResidueSieve256.CollatzResidueSieve256 \
  --out Collatz/Level9_ResidueSieve256/checks/release \
  --check-log Collatz/Level9_ResidueSieve256/checks/release/axioms.log
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level9_ResidueSieve256
```

| Check | Result | Output/resource |
|---|---|---|
| Direct module elaboration | PASS, zero errors/warnings | `checks/module-direct.log`, `.time` |
| `lake build Collatz` | PASS | 8719 jobs; 4.24 s after the full build |
| Full `lake build` | PASS | 8731 jobs; 1:46.27; maximum RSS 7,304,576 KB |
| Public axiom audit | PASS | 338/338; only standard axioms |
| Source policy | PASS | Sole Mathlib import; no forbidden constructs |
| Audit generator unit tests | PASS | 4/4 fail-closed tests |
| Independent arithmetic | PASS | All 256 profiles and 502 small cases |
| Siege gate | PROVED #25 | Checked by `lean`, `model`, and `compute` |

## Independent numerical audit

`work/independent_checks.py` uses direct iteration, affine evaluation, and parity-word combinatorics with arbitrary-precision Python integers. It verifies:

- all 1024 profile fields and all 256 parity words;
- the 37/219 partition and histogram `1,8,28,56,70,56,28,8,1`;
- correction extrema and the sharp bound;
- invariance for every residue with 37 quotients, including a quotient above `10^30`;
- the three cutoffs and all eight small exceptions;
- every small numerical descent, with maximum time 59 at 27;
- the LSB shortcut failure, lower-modulus failures, survivor growth, and the value/size distinction at 505.

The final output is `All exact arithmetic, combinatorial, cutoff, and counterexample checks passed.` This is an independent audit, not a replacement for the Lean proofs and not an extension beyond the finite computations.

## Swarm and reproducibility

Ultramath swarm `smxyrsya3` ended solved with eight accepted solutions. Every submission was read and recompiled before acceptance. The integrated base selected from `m4` is byte-identical to its final audited source. Canonical adapters were then added in `work/ApiExtra.lean` and the complete final module was rebuilt and audited again.

`work/assemble_release.py` regenerates the module from the frozen base, adapters and countermodels. `work/audit_release.py` strips nested comments and strings, records every named public declaration with attributes and apostrophes, and emits the import-based axiom audit. `work/update_axiom_table.py` inserts the actual report below; no row is written from memory.

## Complete real axiom table

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedStep` | — | def | 35 | propext, Classical.choice, Quot.sound |
| 2 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit` | — | def | 39 | propext, Classical.choice, Quot.sound |
| 3 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit_zero` | @[simp] | theorem | 41 | propext, Classical.choice, Quot.sound |
| 4 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit_succ` | — | theorem | 43 | propext, Classical.choice, Quot.sound |
| 5 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit_add` | — | theorem | 47 | propext, Classical.choice, Quot.sound |
| 6 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit_one` | @[simp] | theorem | 52 | propext, Classical.choice, Quot.sound |
| 7 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedStep_of_even` | — | theorem | 56 | propext, Classical.choice, Quot.sound |
| 8 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedStep_of_odd` | — | theorem | 60 | propext, Classical.choice, Quot.sound |
| 9 | `Assembly256.Conditional.CollatzResidueSieve256.two_mul_acceleratedStep_of_even` | — | theorem | 65 | propext, Classical.choice, Quot.sound |
| 10 | `Assembly256.Conditional.CollatzResidueSieve256.two_mul_acceleratedStep_of_odd` | — | theorem | 70 | propext, Classical.choice, Quot.sound |
| 11 | `Assembly256.Conditional.CollatzResidueSieve256.orbitOdds` | — | def | 79 | propext, Classical.choice, Quot.sound |
| 12 | `Assembly256.Conditional.CollatzResidueSieve256.affineCorrection` | — | def | 84 | propext, Classical.choice, Quot.sound |
| 13 | `Assembly256.Conditional.CollatzResidueSieve256.orbitOdds_zero` | @[simp] | theorem | 91 | propext, Classical.choice, Quot.sound |
| 14 | `Assembly256.Conditional.CollatzResidueSieve256.orbitOdds_succ` | — | theorem | 93 | propext, Classical.choice, Quot.sound |
| 15 | `Assembly256.Conditional.CollatzResidueSieve256.affineCorrection_zero` | @[simp] | theorem | 97 | propext, Classical.choice, Quot.sound |
| 16 | `Assembly256.Conditional.CollatzResidueSieve256.affineCorrection_succ` | — | theorem | 99 | propext, Classical.choice, Quot.sound |
| 17 | `Assembly256.Conditional.CollatzResidueSieve256.affine_identity` | — | theorem | 106 | propext, Classical.choice, Quot.sound |
| 18 | `Assembly256.Conditional.CollatzResidueSieve256.Survives8` | — | def | 141 | propext, Classical.choice, Quot.sound |
| 19 | `Assembly256.Conditional.CollatzResidueSieve256.CriticalDescentAt` | — | def | 145 | propext, Classical.choice, Quot.sound |
| 20 | `Assembly256.Conditional.CollatzResidueSieve256.criticalDescentAt_iff_orbit_lt` | — | theorem | 151 | propext, Classical.choice, Quot.sound |
| 21 | `Assembly256.Conditional.CollatzResidueSieve256.EightStepDescentCertificate` | — | def | 184 | propext, Classical.choice, Quot.sound |
| 22 | `Assembly256.Conditional.CollatzResidueSieve256.HighOddDensityResidue256Conjecture` | — | def | 194 | propext, Classical.choice, Quot.sound |
| 23 | `Assembly256.Conditional.CollatzResidueSieve256.SurvivorValueDescent` | — | def | 199 | propext, Classical.choice, Quot.sound |
| 24 | `Assembly256.Conditional.CollatzResidueSieve256.highOddDensity_iff_survivorValueDescent` | — | theorem | 204 | propext, Classical.choice, Quot.sound |
| 25 | `Assembly256.Conditional.CollatzResidueSieve256.BoundedHighOddDensityResidue256Conjecture` | — | def | 215 | propext, Classical.choice, Quot.sound |
| 26 | `Assembly256.Conditional.CollatzResidueSieve256.highOddDensity_of_bounded` | — | theorem | 221 | propext, Classical.choice, Quot.sound |
| 27 | `Assembly256.Conditional.CollatzResidueSieve256.large_value_descent_of_highOddDensity` | — | theorem | 230 | propext, Classical.choice, Quot.sound |
| 28 | `Assembly256.Conditional.CollatzResidueSieve256.small_descent_fin` | — | theorem | 243 | propext, Classical.choice, Quot.sound |
| 29 | `Assembly256.Conditional.CollatzResidueSieve256.small_value_descent` | — | theorem | 248 | propext, Classical.choice, Quot.sound |
| 30 | `Assembly256.Conditional.CollatzResidueSieve256.CarryOverflowNonPersistence` | — | def | 254 | propext, Classical.choice, Quot.sound |
| 31 | `Assembly256.Conditional.CollatzResidueSieve256.AcceleratedCollatzConjecture` | — | def | 259 | propext, Classical.choice, Quot.sound |
| 32 | `Assembly256.Conditional.CollatzResidueSieve256.carryOverflowNonPersistence_of_highOddDensity` | — | theorem | 264 | propext, Classical.choice, Quot.sound |
| 33 | `Assembly256.Conditional.CollatzResidueSieve256.lt_of_size_lt` | — | theorem | 276 | propext, Classical.choice, Quot.sound |
| 34 | `Assembly256.Conditional.CollatzResidueSieve256.StrictNumericalDescent` | — | def | 282 | propext, Classical.choice, Quot.sound |
| 35 | `Assembly256.Conditional.CollatzResidueSieve256.strictNumericalDescent_of_carry` | — | theorem | 287 | propext, Classical.choice, Quot.sound |
| 36 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedStep_pos` | — | theorem | 298 | propext, Classical.choice, Quot.sound |
| 37 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit_pos` | — | theorem | 308 | propext, Classical.choice, Quot.sound |
| 38 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedCollatz_of_carry` | — | theorem | 317 | propext, Classical.choice, Quot.sound |
| 39 | `Assembly256.Conditional.CollatzResidueSieve256.acceleratedCollatz_of_highOddDensity` | — | theorem | 335 | propext, Classical.choice, Quot.sound |
| 40 | `Assembly256.Conditional.CollatzResidueSieve256.highOddDensity_of_acceleratedCollatz` | — | theorem | 344 | propext, Classical.choice, Quot.sound |
| 41 | `Assembly256.Conditional.CollatzResidueSieve256.highOddDensity_iff_acceleratedCollatz` | — | theorem | 362 | propext, Classical.choice, Quot.sound |
| 42 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedStep` | — | def | 389 | propext, Classical.choice, Quot.sound |
| 43 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit` | — | def | 393 | propext, Classical.choice, Quot.sound |
| 44 | `Assembly256.Affine.Collatz.ResidueSieve256.affineState` | — | def | 398 | propext, Classical.choice, Quot.sound |
| 45 | `Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds` | — | def | 406 | propext, Classical.choice, Quot.sound |
| 46 | `Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection` | — | def | 409 | propext, Classical.choice, Quot.sound |
| 47 | `Assembly256.Affine.Collatz.ResidueSieve256.parityWord` | — | def | 412 | propext, Classical.choice, Quot.sound |
| 48 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_zero` | @[simp] | theorem | 415 | propext, Classical.choice, Quot.sound |
| 49 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_succ` | @[simp] | theorem | 418 | propext, Classical.choice, Quot.sound |
| 50 | `Assembly256.Affine.Collatz.ResidueSieve256.affineState_zero` | @[simp] | theorem | 422 | propext, Classical.choice, Quot.sound |
| 51 | `Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ` | — | theorem | 425 | propext, Classical.choice, Quot.sound |
| 52 | `Assembly256.Affine.Collatz.ResidueSieve256.affine_identity` | — | theorem | 433 | propext, Classical.choice, Quot.sound |
| 53 | `Assembly256.Affine.Collatz.ResidueSieve256.affine_numerator_dvd` | — | theorem | 483 | propext, Classical.choice, Quot.sound |
| 54 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_eq_affine_div` | — | theorem | 488 | propext, Classical.choice, Quot.sound |
| 55 | `Assembly256.Affine.Collatz.ResidueSieve256.affine_numerator_modEq` | — | theorem | 496 | propext, Classical.choice, Quot.sound |
| 56 | `Assembly256.Affine.Collatz.ResidueSieve256.even_iff_even_of_modEq_two` | — | theorem | 501 | propext, Classical.choice, Quot.sound |
| 57 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_modEq_two_aux` | — | theorem | 509 | propext, Classical.choice, Quot.sound |
| 58 | `Assembly256.Affine.Collatz.ResidueSieve256.affineState_eq_of_modEq` | — | theorem | 524 | propext, Classical.choice, Quot.sound |
| 59 | `Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds_eq_of_modEq` | — | theorem | 538 | propext, Classical.choice, Quot.sound |
| 60 | `Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection_eq_of_modEq` | — | theorem | 543 | propext, Classical.choice, Quot.sound |
| 61 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_modEq_of_modEq` | — | theorem | 549 | propext, Classical.choice, Quot.sound |
| 62 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_modEq_two_of_modEq` | — | theorem | 568 | propext, Classical.choice, Quot.sound |
| 63 | `Assembly256.Affine.Collatz.ResidueSieve256.modEq_of_mod_eq_of_lt` | — | theorem | 574 | propext |
| 64 | `Assembly256.Affine.Collatz.ResidueSieve256.parityWord_eq_of_modEq` | — | theorem | 580 | propext, Classical.choice, Quot.sound |
| 65 | `Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds_le` | — | theorem | 593 | propext, Classical.choice, Quot.sound |
| 66 | `Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection_add_two_pow_le` | — | theorem | 609 | propext, Classical.choice, Quot.sound |
| 67 | `Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection_le_sharp` | — | theorem | 654 | propext, Classical.choice, Quot.sound |
| 68 | `Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection_lt_three_pow` | — | theorem | 666 | propext, Classical.choice, Quot.sound |
| 69 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_lt_of_descent_test` | — | theorem | 680 | propext, Classical.choice, Quot.sound |
| 70 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_lt_iff_descent_test` | — | theorem | 700 | propext, Classical.choice, Quot.sound |
| 71 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_lt_iff_threshold` | — | theorem | 719 | propext, Classical.choice, Quot.sound |
| 72 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_lt_of_odd_count_le` | — | theorem | 730 | propext, Classical.choice, Quot.sound |
| 73 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_lt_eight_of_odd_count_le_five_130` | — | theorem | 748 | propext, Classical.choice, Quot.sound |
| 74 | `Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_lt_eight_of_odd_count_le_five` | — | theorem | 764 | propext, Classical.choice, Quot.sound |
| 75 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.acceleratedStep` | — | def | 798 | propext, Classical.choice, Quot.sound |
| 76 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.acceleratedOrbit` | — | def | 802 | propext, Classical.choice, Quot.sound |
| 77 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds` | — | def | 806 | propext, Classical.choice, Quot.sound |
| 78 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleCorrection` | — | def | 812 | propext, Classical.choice, Quot.sound |
| 79 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.Survives8` | — | def | 820 | propext, Classical.choice, Quot.sound |
| 80 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.descent_of_base` | — | theorem | 824 | propext, Classical.choice, Quot.sound |
| 81 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.survives_of_not_descent_130` | — | theorem | 832 | propext, Classical.choice, Quot.sound |
| 82 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.baseCertificate` | — | theorem | 855 | propext, Classical.choice, Quot.sound |
| 83 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.correctionRatioBound` | — | theorem | 862 | propext, Classical.choice, Quot.sound |
| 84 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.correctionRatioBound_attained` | — | theorem | 870 | propext, Classical.choice, Quot.sound |
| 85 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.smallCertificate` | — | theorem | 876 | propext, Classical.choice, Quot.sound |
| 86 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.survives8_of_not_descent` | — | theorem | 884 | propext, Classical.choice, Quot.sound |
| 87 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.survives8_of_not_descent_505` | — | theorem | 898 | propext, Classical.choice, Quot.sound |
| 88 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.counterexample_25` | — | theorem | 907 | propext, Classical.choice, Quot.sound |
| 89 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.exceptionCertificate` | — | theorem | 914 | propext, Classical.choice, Quot.sound |
| 90 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.not_descent_of_survives8` | — | theorem | 923 | propext, Classical.choice, Quot.sound |
| 91 | `Assembly256.Threshold.Collatz.Level9.ResidueSieve256.not_descent_iff_survives_or_exception` | — | theorem | 945 | propext, Classical.choice, Quot.sound |
| 92 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.acceleratedStep` | — | def | 986 | propext, Classical.choice, Quot.sound |
| 93 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.acceleratedOrbit` | — | def | 990 | propext, Classical.choice, Quot.sound |
| 94 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.ResidueProfile` | — | structure | 995 | Nessuno |
| 95 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.residueProfile` | — | def | 1006 | propext, Classical.choice, Quot.sound |
| 96 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.cycleOdds` | — | def | 1016 | propext, Classical.choice, Quot.sound |
| 97 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.affineCorrection` | — | def | 1020 | propext, Classical.choice, Quot.sound |
| 98 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.parityWordMask` | — | def | 1024 | propext, Classical.choice, Quot.sound |
| 99 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.Survives8` | — | def | 1029 | propext, Classical.choice, Quot.sound |
| 100 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survives8Decidable` | — | instance | 1033 | propext, Classical.choice, Quot.sound |
| 101 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survives8b` | — | def | 1037 | propext, Classical.choice, Quot.sound |
| 102 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.good8b` | — | def | 1041 | propext, Classical.choice, Quot.sound |
| 103 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survives8b_eq_true` | — | theorem | 1045 | propext, Classical.choice, Quot.sound |
| 104 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.good8b_eq_true` | — | theorem | 1049 | propext, Classical.choice, Quot.sound |
| 105 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.residueTable` | — | def | 1053 | Nessuno |
| 106 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.residueTable_eq` | — | theorem | 1312 | propext, Classical.choice, Quot.sound |
| 107 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.tableProfile` | — | def | 1317 | propext, Classical.choice, Quot.sound |
| 108 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.tableProfile_eq` | — | theorem | 1321 | propext, Classical.choice, Quot.sound |
| 109 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.residueTable_length` | — | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 110 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survivorResidues` | — | def | 1332 | Nessuno |
| 111 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.goodResidues` | — | def | 1336 | Nessuno |
| 112 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survivor_filter_eq` | — | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 113 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.good_filter_eq` | — | theorem | 1345 | propext, Classical.choice, Quot.sound |
| 114 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survivor_count` | — | theorem | 1350 | Nessuno |
| 115 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.good_count` | — | theorem | 1354 | Nessuno |
| 116 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survivor_filter_count` | — | theorem | 1358 | propext, Classical.choice, Quot.sound |
| 117 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.good_filter_count` | — | theorem | 1363 | propext, Classical.choice, Quot.sound |
| 118 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.mem_survivorResidues_iff` | — | theorem | 1368 | propext, Classical.choice, Quot.sound |
| 119 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.mem_goodResidues_iff` | — | theorem | 1374 | propext, Classical.choice, Quot.sound |
| 120 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survives8_iff_mem` | — | theorem | 1380 | propext, Classical.choice, Quot.sound |
| 121 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survives8_mod_iff` | — | theorem | 1386 | propext, Classical.choice, Quot.sound |
| 122 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survivorResidues_nodup` | — | theorem | 1391 | Nessuno |
| 123 | `Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.goodResidues_nodup` | — | theorem | 1394 | Nessuno |
| 124 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.InSizeBand` | — | def | 1422 | propext, Quot.sound |
| 125 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.NumericalDescentCage` | — | def | 1427 | propext, Quot.sound |
| 126 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.CarryCage` | — | def | 1433 | propext, Quot.sound |
| 127 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.CarryCage.ofNumericalDescent` | — | theorem | 1438 | propext, Quot.sound |
| 128 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.size_eq_of_band_bounds` | — | theorem | 1446 | propext, Classical.choice, Quot.sound |
| 129 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.band_bounds_of_size_eq` | — | theorem | 1454 | propext, Classical.choice, Quot.sound |
| 130 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_size_descent_of_carryCage` | — | theorem | 1467 | propext, Classical.choice, Quot.sound |
| 131 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_size_descent_of_numericalDescentCage` | — | theorem | 1491 | propext, Classical.choice, Quot.sound |
| 132 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_iterate_below_band` | — | theorem | 1498 | propext, Classical.choice, Quot.sound |
| 133 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.BoundedNumericalDescentCage` | — | def | 1507 | propext, Quot.sound |
| 134 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.BoundedCarryCage` | — | def | 1513 | propext, Quot.sound |
| 135 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.BoundedCarryCage.ofNumericalDescent` | — | theorem | 1519 | propext, Quot.sound |
| 136 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.BoundedCarryCage.carryCage` | — | theorem | 1526 | propext, Quot.sound |
| 137 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.carryCage_of_threshold` | — | theorem | 1535 | propext, Quot.sound |
| 138 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_bounded_size_descent_of_boundedCarryCage` | — | theorem | 1552 | propext, Classical.choice, Quot.sound |
| 139 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_bounded_size_descent_of_boundedNumericalDescentCage` | — | theorem | 1589 | propext, Classical.choice, Quot.sound |
| 140 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_bounded_iterate_below_band` | — | theorem | 1599 | propext, Classical.choice, Quot.sound |
| 141 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.OneStepNumericalDescentCage` | — | def | 1610 | propext, Quot.sound |
| 142 | `Assembly256.Cage.CollatzResidueSieve256.SizeCage.NumericalDescentCage.ofOneStep` | — | theorem | 1614 | propext, Quot.sound |
| 143 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedStep` | — | def | 1699 | propext, Classical.choice, Quot.sound |
| 144 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit` | — | def | 1703 | propext, Classical.choice, Quot.sound |
| 145 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_zero` | @[simp] | theorem | 1705 | propext, Classical.choice, Quot.sound |
| 146 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_succ` | — | theorem | 1707 | propext, Classical.choice, Quot.sound |
| 147 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_succ'` | — | theorem | 1711 | propext, Classical.choice, Quot.sound |
| 148 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedStep_of_even` | — | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 149 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedStep_of_odd` | — | theorem | 1719 | propext, Classical.choice, Quot.sound |
| 150 | `Assembly256.Compatibility.CollatzResidueSieve256.two_mul_acceleratedStep_of_even` | — | theorem | 1724 | propext, Classical.choice, Quot.sound |
| 151 | `Assembly256.Compatibility.CollatzResidueSieve256.two_mul_acceleratedStep_of_odd` | — | theorem | 1729 | propext, Classical.choice, Quot.sound |
| 152 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedStep_modEq` | — | theorem | 1738 | propext, Classical.choice, Quot.sound |
| 153 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_modEq_full` | — | theorem | 1760 | propext, Classical.choice, Quot.sound |
| 154 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_modEq_of_le` | — | theorem | 1772 | propext, Classical.choice, Quot.sound |
| 155 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_parity_eq` | — | theorem | 1779 | propext, Classical.choice, Quot.sound |
| 156 | `Assembly256.Compatibility.CollatzResidueSieve256.parityWord` | — | def | 1786 | propext, Classical.choice, Quot.sound |
| 157 | `Assembly256.Compatibility.CollatzResidueSieve256.parityWord_eq_of_modEq` | — | theorem | 1790 | propext, Classical.choice, Quot.sound |
| 158 | `Assembly256.Compatibility.CollatzResidueSieve256.parityWordPrefix` | — | def | 1797 | Nessuno |
| 159 | `Assembly256.Compatibility.CollatzResidueSieve256.parityWordPrefix_parityWord` | — | theorem | 1801 | propext, Classical.choice, Quot.sound |
| 160 | `Assembly256.Compatibility.CollatzResidueSieve256.dyadicResidue` | — | def | 1806 | propext |
| 161 | `Assembly256.Compatibility.CollatzResidueSieve256.dyadicResidue_restrict` | — | theorem | 1809 | propext |
| 162 | `Assembly256.Compatibility.CollatzResidueSieve256.modEq_two_pow_iff` | — | theorem | 1814 | propext |
| 163 | `Assembly256.Compatibility.CollatzResidueSieve256.eq_of_dyadicResidue_eq_and_div_eq` | — | theorem | 1819 | propext |
| 164 | `Assembly256.Compatibility.CollatzResidueSieve256.residue256_to64` | @[simp] | theorem | 1824 | propext |
| 165 | `Assembly256.Compatibility.CollatzResidueSieve256.residue64_to16` | @[simp] | theorem | 1827 | propext |
| 166 | `Assembly256.Compatibility.CollatzResidueSieve256.residue256_to64_to16` | — | theorem | 1831 | propext |
| 167 | `Assembly256.Compatibility.CollatzResidueSieve256.residue16_to1` | — | theorem | 1835 | propext |
| 168 | `Assembly256.Compatibility.CollatzResidueSieve256.parityWord4_eq_of_mod16` | — | theorem | 1839 | propext, Classical.choice, Quot.sound |
| 169 | `Assembly256.Compatibility.CollatzResidueSieve256.parityWord6_eq_of_mod64` | — | theorem | 1845 | propext, Classical.choice, Quot.sound |
| 170 | `Assembly256.Compatibility.CollatzResidueSieve256.parityWord8_eq_of_mod256` | — | theorem | 1851 | propext, Classical.choice, Quot.sound |
| 171 | `Assembly256.Compatibility.CollatzResidueSieve256.cycleOdds` | — | def | 1857 | propext, Classical.choice, Quot.sound |
| 172 | `Assembly256.Compatibility.CollatzResidueSieve256.cycleOdds_zero` | @[simp] | theorem | 1861 | propext, Classical.choice, Quot.sound |
| 173 | `Assembly256.Compatibility.CollatzResidueSieve256.cycleOdds_eq_of_modEq` | — | theorem | 1864 | propext, Classical.choice, Quot.sound |
| 174 | `Assembly256.Compatibility.CollatzResidueSieve256.SurvivesAt` | — | def | 1877 | propext, Classical.choice, Quot.sound |
| 175 | `Assembly256.Compatibility.CollatzResidueSieve256.Survives8` | — | def | 1880 | propext, Classical.choice, Quot.sound |
| 176 | `Assembly256.Compatibility.CollatzResidueSieve256.survivesAt_iff_of_modEq` | — | theorem | 1882 | propext, Classical.choice, Quot.sound |
| 177 | `Assembly256.Compatibility.CollatzResidueSieve256.ResidueStable` | — | def | 1887 | propext |
| 178 | `Assembly256.Compatibility.CollatzResidueSieve256.survivesAt_residueStable` | — | theorem | 1890 | propext, Classical.choice, Quot.sound |
| 179 | `Assembly256.Compatibility.CollatzResidueSieve256.residueStable_mono` | — | theorem | 1896 | propext |
| 180 | `Assembly256.Compatibility.CollatzResidueSieve256.residueStable_iff_mod` | — | theorem | 1902 | propext |
| 181 | `Assembly256.Compatibility.CollatzResidueSieve256.survives8_iff_of_mod256` | — | theorem | 1907 | propext, Classical.choice, Quot.sound |
| 182 | `Assembly256.Compatibility.CollatzResidueSieve256.survives8_iff_mod256` | — | theorem | 1913 | propext, Classical.choice, Quot.sound |
| 183 | `Assembly256.Compatibility.CollatzResidueSieve256.mod256_orbit4_mod16` | — | theorem | 1919 | propext, Classical.choice, Quot.sound |
| 184 | `Assembly256.Compatibility.CollatzResidueSieve256.mod256_orbit6_mod4` | — | theorem | 1926 | propext, Classical.choice, Quot.sound |
| 185 | `Assembly256.Compatibility.CollatzResidueSieve256.mod64_orbit4_mod4` | — | theorem | 1933 | propext, Classical.choice, Quot.sound |
| 186 | `Assembly256.Compatibility.CollatzResidueSieve256.mod16_orbit2_mod4` | — | theorem | 1940 | propext, Classical.choice, Quot.sound |
| 187 | `Assembly256.Compatibility.CollatzResidueSieve256.mod256_orbit8_mod1` | — | theorem | 1947 | propext, Classical.choice, Quot.sound |
| 188 | `Assembly256.Compatibility.CollatzResidueSieve256.mod64_does_not_determine_survives8` | — | theorem | 1952 | propext, Classical.choice, Quot.sound |
| 189 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_eq_add_of_affine` | — | theorem | 1958 | propext, Classical.choice, Quot.sound |
| 190 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_modEq_three_pow_of_affine` | — | theorem | 1972 | propext, Classical.choice, Quot.sound |
| 191 | `Assembly256.Compatibility.CollatzResidueSieve256.eq_mod_add_two_pow_mul_div` | — | theorem | 1981 | propext |
| 192 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit_eq_residue_add_of_affine` | — | theorem | 1986 | propext, Classical.choice, Quot.sound |
| 193 | `Assembly256.Compatibility.CollatzResidueSieve256.acceleratedOrbit8_eq_residue_add_of_affine` | — | theorem | 1995 | propext, Classical.choice, Quot.sound |
| 194 | `Assembly256.Numerical.CollatzResidueSieve256Audit.acceleratedStep` | — | def | 2028 | Nessuno |
| 195 | `Assembly256.Numerical.CollatzResidueSieve256Audit.acceleratedOrbit` | — | def | 2032 | Nessuno |
| 196 | `Assembly256.Numerical.CollatzResidueSieve256Audit.cycleOdds` | — | def | 2035 | Nessuno |
| 197 | `Assembly256.Numerical.CollatzResidueSieve256Audit.cycleCorrection` | — | def | 2040 | propext |
| 198 | `Assembly256.Numerical.CollatzResidueSieve256Audit.Survives8` | — | abbrev | 2047 | Nessuno |
| 199 | `Assembly256.Numerical.CollatzResidueSieve256Audit.survivorResidues256` | — | def | 2050 | Nessuno |
| 200 | `Assembly256.Numerical.CollatzResidueSieve256Audit.survivor_list_certificate` | — | theorem | 2056 | Nessuno |
| 201 | `Assembly256.Numerical.CollatzResidueSieve256Audit.survivor_count` | — | theorem | 2062 | Nessuno |
| 202 | `Assembly256.Numerical.CollatzResidueSieve256Audit.good_count` | — | theorem | 2066 | Nessuno |
| 203 | `Assembly256.Numerical.CollatzResidueSieve256Audit.survivor_list_nodup` | — | theorem | 2072 | Nessuno |
| 204 | `Assembly256.Numerical.CollatzResidueSieve256Audit.universal_correction_bound_certificate` | — | theorem | 2076 | propext |
| 205 | `Assembly256.Numerical.CollatzResidueSieve256Audit.good_power_gap_certificate` | — | theorem | 2082 | propext |
| 206 | `Assembly256.Numerical.CollatzResidueSieve256Audit.correction_bound_by_odds_certificate` | — | theorem | 2088 | propext |
| 207 | `Assembly256.Numerical.CollatzResidueSieve256Audit.sharp_good_correction_witness` | — | theorem | 2096 | propext |
| 208 | `Assembly256.Numerical.CollatzResidueSieve256Audit.classCutoff` | — | def | 2102 | propext |
| 209 | `Assembly256.Numerical.CollatzResidueSieve256Audit.maximum_classCutoff` | — | theorem | 2108 | propext |
| 210 | `Assembly256.Numerical.CollatzResidueSieve256Audit.cutoff_arithmetic` | — | theorem | 2113 | propext |
| 211 | `Assembly256.Numerical.CollatzResidueSieve256Audit.finite_nonDescent_certificate` | — | theorem | 2118 | Nessuno |
| 212 | `Assembly256.Numerical.CollatzResidueSieve256Audit.sharp_cutoff_counterexample` | — | theorem | 2125 | Nessuno |
| 213 | `Assembly256.Numerical.CollatzResidueSieve256Audit.lsb_shortcut_counterexample` | — | theorem | 2130 | propext |
| 214 | `Assembly256.Numerical.CollatzResidueSieve256Audit.modulus_128_insufficient` | — | theorem | 2135 | Nessuno |
| 215 | `Assembly256.Numerical.CollatzResidueSieve256Audit.survivor_growth_counterexample` | — | theorem | 2140 | Nessuno |
| 216 | `Assembly256.Numerical.CollatzResidueSieve256Audit.value_descent_does_not_imply_size_descent` | — | theorem | 2145 | propext, Quot.sound |
| 217 | `Assembly256.Numerical.CollatzResidueSieve256Audit.descent_orbit_with_initial_growth` | — | theorem | 2152 | propext, Quot.sound |
| 218 | `Assembly256.Numerical.CollatzResidueSieve256Audit.nonmonotone_descent_counterexample` | — | theorem | 2158 | Nessuno |
| 219 | `Assembly256.Numerical.CollatzResidueSieve256Audit.finite_affine_invariance_audit` | — | theorem | 2164 | propext |
| 220 | `Assembly256.Numerical.CollatzResidueSieve256Audit.smallDescentWitnesses` | — | def | 2175 | Nessuno |
| 221 | `Assembly256.Numerical.CollatzResidueSieve256Audit.smallDescentWitness` | — | def | 2212 | propext |
| 222 | `Assembly256.Numerical.CollatzResidueSieve256Audit.small_descent_certificate` | — | theorem | 2216 | propext |
| 223 | `Assembly256.Numerical.CollatzResidueSieve256Audit.exists_size_or_value_descent_of_small` | — | theorem | 2224 | propext, Quot.sound |
| 224 | `Assembly256.Numerical.CollatzResidueSieve256Audit.worst_small_descent_witness` | — | theorem | 2238 | propext |
| 225 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.oscillate` | — | def | 2266 | Nessuno |
| 226 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.Good` | — | abbrev | 2269 | Nessuno |
| 227 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.local_descent_at_good` | — | theorem | 2273 | Nessuno |
| 228 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.bounded_good_event` | — | theorem | 2280 | Nessuno |
| 229 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.oscillate_iterate_four` | — | theorem | 2287 | propext, Quot.sound |
| 230 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.oscillate_same_size` | — | theorem | 2301 | propext, Quot.sound |
| 231 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.no_size_or_value_descent_from_four` | — | theorem | 2311 | propext, Quot.sound |
| 232 | `Assembly256.Models.CollatzResidueSieve256Audit.Countermodels.good_blocks_without_carry` | — | theorem | 2321 | propext, Quot.sound |
| 233 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedStep` | — | def | 2355 | propext, Classical.choice, Quot.sound |
| 234 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedOrbit` | — | def | 2359 | propext, Classical.choice, Quot.sound |
| 235 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedOrbit_zero` | @[simp] | theorem | 2361 | propext, Classical.choice, Quot.sound |
| 236 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedOrbit_succ` | — | theorem | 2364 | propext, Classical.choice, Quot.sound |
| 237 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedOrbit_succ'` | — | theorem | 2369 | propext, Classical.choice, Quot.sound |
| 238 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedOrbit_add` | — | theorem | 2374 | propext, Classical.choice, Quot.sound |
| 239 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedStep_eq_mod` | — | theorem | 2380 | propext, Classical.choice, Quot.sound |
| 240 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedStep_pos` | — | theorem | 2385 | propext, Classical.choice, Quot.sound |
| 241 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedOrbit_pos` | — | theorem | 2392 | propext, Classical.choice, Quot.sound |
| 242 | `Assembly256.Integration.CollatzResidueSieve256.lt_of_size_lt` | — | theorem | 2401 | propext, Classical.choice, Quot.sound |
| 243 | `Assembly256.Integration.CollatzResidueSieve256.StrictDescent` | — | def | 2407 | Nessuno |
| 244 | `Assembly256.Integration.CollatzResidueSieve256.CarryOverflowNonPersistence` | — | def | 2412 | propext, Classical.choice, Quot.sound |
| 245 | `Assembly256.Integration.CollatzResidueSieve256.SizeDescentNonPersistence` | — | def | 2419 | propext, Classical.choice, Quot.sound |
| 246 | `Assembly256.Integration.CollatzResidueSieve256.AcceleratedCollatzConjecture` | — | def | 2424 | propext, Classical.choice, Quot.sound |
| 247 | `Assembly256.Integration.CollatzResidueSieve256.strictDescent_of_carryOverflowNonPersistence` | — | theorem | 2428 | propext, Classical.choice, Quot.sound |
| 248 | `Assembly256.Integration.CollatzResidueSieve256.iterate_pos` | — | theorem | 2440 | propext, Quot.sound |
| 249 | `Assembly256.Integration.CollatzResidueSieve256.reachesOne_of_strictDescent` | — | theorem | 2450 | propext, Quot.sound |
| 250 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedCollatz_of_carryOverflowNonPersistence` | — | theorem | 2468 | propext, Classical.choice, Quot.sound |
| 251 | `Assembly256.Integration.CollatzResidueSieve256.carryOverflowNonPersistence_of_acceleratedCollatz` | — | theorem | 2477 | propext, Classical.choice, Quot.sound |
| 252 | `Assembly256.Integration.CollatzResidueSieve256.carryOverflowNonPersistence_iff_acceleratedCollatz` | — | theorem | 2490 | propext, Classical.choice, Quot.sound |
| 253 | `Assembly256.Integration.CollatzResidueSieve256.sizeDescentNonPersistence_of_carryOverflowNonPersistence` | — | theorem | 2497 | propext, Classical.choice, Quot.sound |
| 254 | `Assembly256.Integration.CollatzResidueSieve256.carryOverflowNonPersistence_of_sizeDescentNonPersistence` | — | theorem | 2530 | propext, Classical.choice, Quot.sound |
| 255 | `Assembly256.Integration.CollatzResidueSieve256.sizeDescentNonPersistence_iff_carryOverflowNonPersistence` | — | theorem | 2537 | propext, Classical.choice, Quot.sound |
| 256 | `Assembly256.Integration.CollatzResidueSieve256.acceleratedCollatz_of_sizeDescentNonPersistence` | — | theorem | 2543 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzResidueSieve256.acceleratedStep` | — | abbrev | 2565 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzResidueSieve256.acceleratedOrbit` | — | abbrev | 2569 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzResidueSieve256.cycleOdds` | — | abbrev | 2573 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzResidueSieve256.cycleCorrection` | — | abbrev | 2577 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzResidueSieve256.parityWord` | — | abbrev | 2581 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzResidueSieve256.Survives8` | — | abbrev | 2585 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzResidueSieve256.CriticalDescentAt` | — | abbrev | 2589 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzResidueSieve256.HighOddDensityResidue256Conjecture` | — | abbrev | 2593 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzResidueSieve256.BoundedHighOddDensityResidue256Conjecture` | — | abbrev | 2597 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzResidueSieve256.CarryOverflowNonPersistence` | — | abbrev | 2601 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzResidueSieve256.SizeDescentNonPersistence` | — | abbrev | 2605 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzResidueSieve256.AcceleratedCollatzConjecture` | — | abbrev | 2609 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzResidueSieve256.EightStepDescentCertificate` | — | abbrev | 2613 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzResidueSieve256.acceleratedOrbit_zero` | @[simp] | theorem | 2616 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzResidueSieve256.acceleratedOrbit_succ` | @[simp] | theorem | 2618 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzResidueSieve256.acceleratedOrbit_succ'` | — | theorem | 2622 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzResidueSieve256.acceleratedOrbit_add` | — | theorem | 2626 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzResidueSieve256.cycleOdds_zero` | @[simp] | theorem | 2630 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzResidueSieve256.cycleOdds_succ` | — | theorem | 2632 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzResidueSieve256.cycleCorrection_zero` | @[simp] | theorem | 2636 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzResidueSieve256.cycleCorrection_succ` | — | theorem | 2638 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzResidueSieve256.affine_identity` | — | theorem | 2645 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzResidueSieve256.affine_numerator_modEq` | — | theorem | 2650 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzResidueSieve256.criticalDescentAt_iff_orbit_lt` | — | theorem | 2656 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzResidueSieve256.acceleratedOrbit_lt_of_descent_test` | — | theorem | 2661 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzResidueSieve256.cycleOdds_eq_of_modEq` | — | theorem | 2712 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzResidueSieve256.cycleCorrection_eq_of_modEq` | — | theorem | 2718 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzResidueSieve256.parityWord_eq_of_modEq` | — | theorem | 2724 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzResidueSieve256.acceleratedOrbit_modEq_of_modEq` | — | theorem | 2729 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzResidueSieve256.cycleCorrection_le_sharp` | — | theorem | 2735 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzResidueSieve256.acceleratedOrbit_lt_eight_of_odd_count_le_five_130` | — | theorem | 2742 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzResidueSieve256.acceleratedOrbit_lt_eight_of_odd_count_le_five_505` | — | theorem | 2750 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzResidueSieve256.survives8_iff_mod256` | — | theorem | 2755 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzResidueSieve256.acceleratedOrbit_eq_residue_add` | — | theorem | 2760 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzResidueSieve256.acceleratedOrbit8_eq_residue_add_256` | — | theorem | 2786 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzResidueSieve256.correctionRatioBound` | — | theorem | 2861 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzResidueSieve256.correctionRatioBound_attained` | — | theorem | 2872 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzResidueSieve256.survives8_of_not_descent` | — | theorem | 2877 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzResidueSieve256.survives8_of_not_descent_505` | — | theorem | 2884 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzResidueSieve256.counterexample_25` | — | theorem | 2889 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzResidueSieve256.not_descent_of_survives8` | — | theorem | 2895 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzResidueSieve256.not_descent_iff_survives_or_exception` | — | theorem | 2901 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzResidueSieve256.eightStepDescentCertificate` | — | theorem | 2910 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzResidueSieve256.carryOverflowNonPersistence_of_highOddDensity` | — | theorem | 2917 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzResidueSieve256.acceleratedCollatz_of_highOddDensity` | — | theorem | 2923 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzResidueSieve256.highOddDensity_of_acceleratedCollatz` | — | theorem | 2929 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzResidueSieve256.highOddDensity_iff_acceleratedCollatz` | — | theorem | 2934 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzResidueSieve256.survivorResidues` | — | abbrev | 2939 | Nessuno |
| 305 | `CollatzResidueSieve256.goodResidues` | — | abbrev | 2943 | Nessuno |
| 306 | `CollatzResidueSieve256.survives8_iff_mem` | — | theorem | 2954 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzResidueSieve256.survivor_count` | — | theorem | 2960 | Nessuno |
| 308 | `CollatzResidueSieve256.good_count` | — | theorem | 2964 | Nessuno |
| 309 | `CollatzResidueSieve256.survivor_good_count` | — | theorem | 2968 | Nessuno |
| 310 | `CollatzResidueSieve256.sizeDescentNonPersistence_iff_carryOverflowNonPersistence` | — | theorem | 2972 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzResidueSieve256.carryOverflowNonPersistence_iff_acceleratedCollatz` | — | theorem | 2977 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzResidueSieve256.CarryCage` | — | abbrev | 2982 | propext, Quot.sound |
| 313 | `CollatzResidueSieve256.InSizeBand` | — | abbrev | 2986 | propext, Quot.sound |
| 314 | `CollatzResidueSieve256.exists_size_descent_of_carryCage` | — | theorem | 2990 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzResidueSieve256.BoundedCarryCage` | — | abbrev | 2996 | propext, Quot.sound |
| 316 | `CollatzResidueSieve256.exists_bounded_size_descent_of_boundedCarryCage` | — | theorem | 3001 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzResidueSieve256.value_descent_does_not_imply_size_descent` | — | theorem | 3009 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzResidueSieve256.descent_orbit_with_initial_growth` | — | theorem | 3015 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzResidueSieve256.mod256_orbit4_mod16` | — | theorem | 3021 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzResidueSieve256.mod256_orbit6_mod4` | — | theorem | 3026 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzResidueSieve256.mod256_orbit8_mod1` | — | theorem | 3031 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzResidueSieve256.modular_descent_of_small_odd_count` | — | theorem | 3051 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzResidueSieve256.distance_to_lower_band_decreases` | — | theorem | 3070 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzResidueSieve256.NumericalDescentCage` | — | abbrev | 3080 | propext, Quot.sound |
| 325 | `CollatzResidueSieve256.value_descent_chain_forces_size_drop` | — | theorem | 3086 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzResidueSieve256.oneStep_value_descent_chain_forces_size_drop` | — | theorem | 3094 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzResidueSieve256.survives8Decidable` | — | instance | 3119 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzResidueSieve256.survivor_finset_card` | — | theorem | 3124 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzResidueSieve256.good_finset_card` | — | theorem | 3129 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzResidueSieve256.highOddVisitNonGrowth_residue256_refuted` | — | theorem | 3138 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzResidueSieve256Audit.Countermodels.oscillate` | — | def | 3168 | Nessuno |
| 332 | `CollatzResidueSieve256Audit.Countermodels.Good` | — | abbrev | 3171 | Nessuno |
| 333 | `CollatzResidueSieve256Audit.Countermodels.local_descent_at_good` | — | theorem | 3175 | Nessuno |
| 334 | `CollatzResidueSieve256Audit.Countermodels.bounded_good_event` | — | theorem | 3182 | Nessuno |
| 335 | `CollatzResidueSieve256Audit.Countermodels.oscillate_iterate_four` | — | theorem | 3189 | propext, Quot.sound |
| 336 | `CollatzResidueSieve256Audit.Countermodels.oscillate_same_size` | — | theorem | 3203 | propext, Quot.sound |
| 337 | `CollatzResidueSieve256Audit.Countermodels.no_size_or_value_descent_from_four` | — | theorem | 3213 | propext, Quot.sound |
| 338 | `CollatzResidueSieve256Audit.Countermodels.good_blocks_without_carry` | — | theorem | 3223 | propext, Quot.sound |
<!-- AXIOM_TABLE_END -->
