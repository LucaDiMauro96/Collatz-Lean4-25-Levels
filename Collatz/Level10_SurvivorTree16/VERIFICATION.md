# Level 10 SurvivorTree16 — verification record

## Status

**Siege gate:** `PROVED #26. The argument was checked by: lean, model.` An independent `compute` check also passed.

The delivered module is `Collatz/Level10_SurvivorTree16/CollatzSurvivorTree16.lean`.

- Source length: 2707 lines.
- Source SHA-256: `f5957e827a9a77961ea0d93e8869f74dba06ae3bf90f4158052dc27cc8a4f186`.
- Sole import: `Mathlib`; `warningAsError` enabled.
- Named public declarations and real `#print axioms` reports: **548/548**.
- Private declarations: **0**.
- Attached attributes: **8**, all `simp`; no standalone `attribute` commands.
- Apostrophe declarations covered explicitly: **2**.
- Axioms observed: only `propext`, `Classical.choice`, `Quot.sound`.
- Forbidden constructs after stripping comments and strings: zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, or custom `axiom` declarations.

The module is autonomous: no Level 1–9 source is imported or modified. The only Lake configuration change is the new root `Collatz.Level10_SurvivorTree16.CollatzSurvivorTree16`.

## Corrections certified in Lean

The literal requirements are not consistent with the accelerated map and are not asserted.

1. **Hierarchy counterexample:** `Survives16 73` holds (`cycleOdds 73 16 = 11`), while `¬Survives8 (73 % 256)` holds (`cycleOdds 73 8 = 5`). The universal implication is therefore refuted.
2. **Raw density counterexample:** `Nat.count Survives16 65536 = 6885`, hence `100*6885 > 9*65536`; the raw `<9%` statement is false.
3. **Corrected tree:** `TreeSurvives16 x := Survives8 (x % 256) ∧ Survives16 x`. The 37 parent fibers contain 9472 pairs and the transposed-grid proof identifies the actual `Nat.count TreeSurvives16 65536` with `TreeN16 = 4127`, or 6.297302%, which is below 9%.
4. **Difference:** the raw and corrected counts differ by exactly 2758 classes, matching the hierarchy counterexamples.

The executable reverse and canonical forward odd counts are connected by `cycleOdds_front_succ` and `cycleOdds_eq_forward`, so the 6885/4127 results hold for the canonical public predicates.

## Proved results and boundaries

### Exact block algebra and fibers

The module proves `cycleOdds_add`, the two-block correction `C₁₂ = 3^S₂*C₁ + 2^k₁*C₂`, and the affine composition theorem. Dyadic invariance gives exact odd-count and correction dependence on `n mod 2^k`.

For `n=256q+r`, `T^8(n)=3^S*q+T^8(r)`. Therefore the next residue modulo 256 depends only on `r` and `q mod 256`, equivalently on `n mod 65536`. In `ZMod 256`, `3^64=1`, so multiplication by `3^(64-S)` recovers the fiber coordinate.

### Thresholds and finite base

The sharp correction estimate is `C + 2^16 ≤ 2^(16-S)*3^S`. The maximum ratio for `S≤10` is `3713600/6487`, attained at residue 65472, so 573 is the least uniform residue-class cutoff. The coarse bound gives 6636.

Finite kernel checks give exact good-class non-descents `{0,1,2}` at time 16 and least global cutoff 3 for simultaneous non-descent at the fixed times 8 and 16. Input 2 is the lower counterexample to that statement. For the distinct existential `SixteenStepDescentCertificate`, cutoff 2 already works: input 2 descends at `k=1`, and larger inputs use the certificate at 3. Cutoffs 0 and 1 are refuted, so 2 is the exact least cutoff for the finite existential decomposition.

Eight ordinary `decide +revert` chunks prove positive numerical descent for every `3≤n<573` within 64 steps; independent computation gives maximum first descent 59 at 27.

### Conditional closure

`HighOddDensityResidue16Conjecture N₀` asks for positive-time critical descent from the current input on the corrected tree. The critical inequality is equivalent to actual numerical descent. Literal-survivor and tree-only variants are distinct, and the literal variant restricts to the tree by projection.

Outside the tree, the existential certificate at cutoff 2 gives a witness within 16 steps; inside, `[H]` applies. With the small base this yields canonical `CarryOverflowNonPersistence`, and strong induction gives accelerated convergence and the Level-9 residual. Convergence implies the residual at every cutoff, without the former `1<N₀` premise: 0 and 1 fail the tree predicate, while arrival at 1 from `n≥2` has positive time. The same generalization is proved for `LiteralHighOddDensityResidue16Conjecture`, where 0 and 1 fail `Survives16`. The residual is exactly Collatz-strength modulo the finite certificates. No residual proposition is inhabited.

## Commands and observed results

Run from the repository root:

```bash
lake env lean -DwarningAsError=true \
  Collatz/Level10_SurvivorTree16/CollatzSurvivorTree16.lean
lake build Collatz
lake build
python3 Collatz/Level10_SurvivorTree16/work/independent_checks.py
python3 Collatz/Level10_SurvivorTree16/work/audit_release.py \
  Collatz/Level10_SurvivorTree16/CollatzSurvivorTree16.lean \
  --module Collatz.Level10_SurvivorTree16.CollatzSurvivorTree16 \
  --out Collatz/Level10_SurvivorTree16/checks/release
lake env lean -DwarningAsError=true \
  Collatz/Level10_SurvivorTree16/checks/release/Axioms.lean
python3 Collatz/Level10_SurvivorTree16/work/audit_release.py \
  Collatz/Level10_SurvivorTree16/CollatzSurvivorTree16.lean \
  --module Collatz.Level10_SurvivorTree16.CollatzSurvivorTree16 \
  --out Collatz/Level10_SurvivorTree16/checks/release \
  --check-log Collatz/Level10_SurvivorTree16/checks/release/axioms.log
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level10_SurvivorTree16
```

| Check | Result | Output/resource |
|---|---|---|
| Direct elaboration | PASS, zero errors/warnings | `checks/module-direct.log`, `.time` |
| `lake build Collatz` | PASS | 8719 jobs; 4.24 s after the full build |
| Full `lake build` | PASS | 8731 jobs; 1:46.27; maximum RSS 7,304,576 KB |
| Public axiom audit | PASS | 548/548; only standard axioms |
| Source policy | PASS | Sole Mathlib import; no forbidden constructs |
| Audit generator unit tests | PASS | 4/4 fail-closed tests |
| Independent arithmetic | PASS | All 65536 profiles, 9472 pairs, 570 small cases |
| Siege gate | PROVED #26 | Checked by `lean`, `model`, and `compute` |

## Independent numerical audit

`work/independent_checks.py` uses arbitrary-precision Python integers and independently recomputes:

- all 65536 profiles and the binomial histogram;
- `N16=6885`, the corrected 4127 tree, and the 2758 hierarchy counterexamples;
- exact agreement between the full tree and the 9472 parent-fiber pairs;
- all 65536 eight-step fiber identities and inverse coordinates;
- block composition for every `k₁,k₂≤5` on inputs below 256;
- the sharp ratio and cutoffs 573/6636, the exact joint cutoff 3, and all 570 small cases with maximum 59 at 27.

The final line is `All independent Level-10 arithmetic, tree, fiber, threshold, and small-base checks passed.` It is a finite audit, not an unconditional convergence claim and not a substitute for the Lean proofs.

## Swarm and reproducibility

Ultramath swarm `smxyubnc8` ended solved with seven accepted solutions. The integration direction ended without a solution and was completed by the coordinator from the verified components. Every accepted submission was read and recompiled, and the final module was rebuilt and audited independently of the swarm's logs.

`work/assemble_release.py` regenerates the module from the frozen base, survivor table, canonical adapters and adversarial counterexamples. `work/audit_release.py` records every named public declaration, including attributes and apostrophes. `work/update_axiom_table.py` inserts the real `axioms.log` below; no row is written from memory.

## Complete real axiom table

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `CollatzSurvivorTree16.acceleratedStep` | — | def | 23 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzSurvivorTree16.acceleratedOrbit` | — | def | 27 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzSurvivorTree16.cycleOdds` | — | def | 30 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzSurvivorTree16.cycleCorrection` | — | def | 35 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzSurvivorTree16.acceleratedOrbit_zero` | @[simp] | theorem | 42 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzSurvivorTree16.acceleratedOrbit_succ` | — | theorem | 44 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzSurvivorTree16.acceleratedOrbit_succ'` | — | theorem | 48 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzSurvivorTree16.acceleratedOrbit_add` | — | theorem | 52 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzSurvivorTree16.acceleratedOrbit_one` | @[simp] | theorem | 57 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzSurvivorTree16.acceleratedStep_of_even` | — | theorem | 61 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzSurvivorTree16.acceleratedStep_of_odd` | — | theorem | 65 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzSurvivorTree16.two_mul_acceleratedStep_of_even` | — | theorem | 70 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzSurvivorTree16.two_mul_acceleratedStep_of_odd` | — | theorem | 75 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzSurvivorTree16.cycleOdds_zero` | @[simp] | theorem | 83 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzSurvivorTree16.cycleOdds_succ` | — | theorem | 85 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzSurvivorTree16.cycleCorrection_zero` | @[simp] | theorem | 89 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzSurvivorTree16.cycleCorrection_succ` | — | theorem | 91 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzSurvivorTree16.cycleOdds_add` | — | theorem | 98 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzSurvivorTree16.cycleCorrection_add` | — | theorem | 110 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzSurvivorTree16.affine_two_block` | — | theorem | 127 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzSurvivorTree16.affine_identity` | — | theorem | 147 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzSurvivorTree16.affine_identity_add` | — | theorem | 183 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzSurvivorTree16.cycleOdds_le` | — | theorem | 192 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzSurvivorTree16.acceleratedStep_modEq` | — | theorem | 200 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzSurvivorTree16.acceleratedOrbit_modEq_full` | — | theorem | 222 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzSurvivorTree16.acceleratedOrbit_modEq_of_le` | — | theorem | 234 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzSurvivorTree16.acceleratedOrbit_parity_eq` | — | theorem | 241 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzSurvivorTree16.cycleOdds_eq_of_modEq` | — | theorem | 248 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzSurvivorTree16.cycleCorrection_eq_of_modEq` | — | theorem | 264 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzSurvivorTree16.acceleratedOrbit_eq_add_of_affine` | — | theorem | 280 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzSurvivorTree16.acceleratedOrbit_eq_residue_add` | — | theorem | 294 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzSurvivorTree16.acceleratedOrbit8_fiber` | — | theorem | 310 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzSurvivorTree16.acceleratedOrbit8_fiber_mod` | — | theorem | 330 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzSurvivorTree16.acceleratedOrbit8_mod256_of_mod65536` | — | theorem | 341 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzSurvivorTree16.acceleratedOrbit8_fiber_zmod` | — | theorem | 350 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzSurvivorTree16.three_pow_sixty_four_zmod` | — | theorem | 359 | propext, Quot.sound |
| 37 | `CollatzSurvivorTree16.acceleratedOrbit8_fiber_quotient_zmod` | — | theorem | 364 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzSurvivorTree16.Survives8` | — | def | 386 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzSurvivorTree16.Survives16` | — | def | 389 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzSurvivorTree16.TreeSurvives16` | — | def | 392 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzSurvivorTree16.treeSurvives16_implies_survives8` | — | theorem | 395 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzSurvivorTree16.survives16_not_survives8_counterexample` | — | theorem | 399 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzSurvivorTree16.survives8Decidable` | — | instance | 404 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzSurvivorTree16.survives16Decidable` | — | instance | 407 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzSurvivorTree16.treeSurvives16Decidable` | — | instance | 410 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzSurvivorTree16.Threshold.cycleOdds_le` | — | theorem | 436 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzSurvivorTree16.Threshold.cycleCorrection_add_two_pow_le` | — | theorem | 452 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzSurvivorTree16.Threshold.cycleCorrection16_sharp` | — | theorem | 497 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzSurvivorTree16.Threshold.descent_of_base` | — | theorem | 503 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzSurvivorTree16.Threshold.correctionRatioBound` | — | theorem | 512 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzSurvivorTree16.Threshold.baseCertificate16` | — | theorem | 525 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzSurvivorTree16.Threshold.survives_of_not_descent_573` | — | theorem | 538 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzSurvivorTree16.Threshold.correctionRatioBound_attained` | — | theorem | 563 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzSurvivorTree16.Threshold.uniform_base_cutoff_cannot_be_572` | — | theorem | 571 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzSurvivorTree16.Threshold.baseCertificate8` | — | theorem | 579 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzSurvivorTree16.Threshold.survives8_of_not_descent_130` | — | theorem | 585 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzSurvivorTree16.Threshold.smallCertificate8` | — | theorem | 608 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzSurvivorTree16.Threshold.survives8_of_not_descent` | — | theorem | 616 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzSurvivorTree16.Threshold.counterexample_25` | — | theorem | 627 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzSurvivorTree16.Threshold.smallCertificate16` | — | theorem | 633 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzSurvivorTree16.Threshold.survives16_of_not_descent` | — | theorem | 641 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzSurvivorTree16.Threshold.counterexample_2` | — | theorem | 656 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzSurvivorTree16.Threshold.exceptionCertificate16` | — | theorem | 663 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzSurvivorTree16.Threshold.smallCertificateBoth` | — | theorem | 671 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzSurvivorTree16.Threshold.survives8_and_survives16_of_not_descent_573` | — | theorem | 680 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzSurvivorTree16.Threshold.survives8_and_survives16_of_not_descent` | — | theorem | 696 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzSurvivorTree16.Threshold.survives16_of_not_descent_affine` | — | theorem | 714 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzSurvivorTree16.Threshold.survives8_and_survives16_of_not_descent_573_affine` | — | theorem | 722 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzSurvivorTree16.Threshold.survives8_and_survives16_of_not_descent_affine` | — | theorem | 735 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzSurvivorTree16.Threshold.counterexample_both_2` | — | theorem | 748 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_0` | — | theorem | 756 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_73` | — | theorem | 761 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_146` | — | theorem | 766 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_219` | — | theorem | 771 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_292` | — | theorem | 776 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_365` | — | theorem | 781 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_438` | — | theorem | 786 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzSurvivorTree16.Threshold.small_descent_chunk_511` | — | theorem | 791 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzSurvivorTree16.Threshold.small_descent_fin` | — | theorem | 798 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzSurvivorTree16.Threshold.small_value_descent` | — | theorem | 840 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzSurvivorTree16.Bridge.acceleratedOrbit_zero` | @[simp] | theorem | 861 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzSurvivorTree16.Bridge.acceleratedOrbit_succ` | — | theorem | 863 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzSurvivorTree16.Bridge.acceleratedOrbit_add` | — | theorem | 867 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzSurvivorTree16.Bridge.acceleratedOrbit_one` | @[simp] | theorem | 872 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzSurvivorTree16.Bridge.acceleratedStep_of_even` | — | theorem | 876 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzSurvivorTree16.Bridge.acceleratedStep_of_odd` | — | theorem | 880 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzSurvivorTree16.Bridge.two_mul_acceleratedStep_of_even` | — | theorem | 885 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzSurvivorTree16.Bridge.two_mul_acceleratedStep_of_odd` | — | theorem | 890 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzSurvivorTree16.Bridge.cycleOdds_zero` | @[simp] | theorem | 898 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzSurvivorTree16.Bridge.cycleOdds_succ` | — | theorem | 900 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzSurvivorTree16.Bridge.cycleCorrection_zero` | @[simp] | theorem | 904 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzSurvivorTree16.Bridge.cycleCorrection_succ` | — | theorem | 906 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzSurvivorTree16.Bridge.affine_identity` | — | theorem | 913 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzSurvivorTree16.Bridge.treeSurvives16_mod_iff` | — | theorem | 949 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzSurvivorTree16.Bridge.CriticalDescentAt` | — | def | 956 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzSurvivorTree16.Bridge.criticalDescentAt_iff_orbit_lt` | — | theorem | 961 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzSurvivorTree16.Bridge.HighOddDensityResidue16Conjecture` | — | def | 996 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzSurvivorTree16.Bridge.SurvivorValueDescent16` | — | def | 1001 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzSurvivorTree16.Bridge.highOddDensity16_iff_survivorValueDescent` | — | theorem | 1005 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzSurvivorTree16.Bridge.HighOddDensityResidue256Conjecture` | — | def | 1016 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzSurvivorTree16.Bridge.SixteenStepDescentCertificate` | — | def | 1022 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzSurvivorTree16.Bridge.SmallDescentCertificate` | — | def | 1027 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzSurvivorTree16.Bridge.sixteenStepDescentCertificate_of_nonDescent` | — | theorem | 1034 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzSurvivorTree16.Bridge.large_value_descent_of_highOddDensity16` | — | theorem | 1049 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzSurvivorTree16.Bridge.CarryOverflowNonPersistence` | — | def | 1061 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzSurvivorTree16.Bridge.AcceleratedCollatzConjecture` | — | def | 1067 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzSurvivorTree16.Bridge.carryOverflowNonPersistence_of_highOddDensity16` | — | theorem | 1071 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzSurvivorTree16.Bridge.lt_of_size_lt` | — | theorem | 1084 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzSurvivorTree16.Bridge.StrictNumericalDescent` | — | def | 1090 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzSurvivorTree16.Bridge.strictNumericalDescent_of_carry` | — | theorem | 1093 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzSurvivorTree16.Bridge.acceleratedStep_pos` | — | theorem | 1104 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzSurvivorTree16.Bridge.acceleratedOrbit_pos` | — | theorem | 1114 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzSurvivorTree16.Bridge.acceleratedCollatz_of_carry` | — | theorem | 1123 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzSurvivorTree16.Bridge.acceleratedCollatz_of_highOddDensity16` | — | theorem | 1140 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzSurvivorTree16.Bridge.carryOverflowNonPersistence_of_acceleratedCollatz` | — | theorem | 1149 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzSurvivorTree16.Bridge.carryOverflowNonPersistence_iff_acceleratedCollatz` | — | theorem | 1161 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzSurvivorTree16.Bridge.highOddDensity16_of_acceleratedCollatz_any_cutoff` | — | theorem | 1169 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzSurvivorTree16.Bridge.highOddDensity16_of_acceleratedCollatz` | — | theorem | 1189 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzSurvivorTree16.Bridge.highOddDensity256_of_acceleratedCollatz` | — | theorem | 1195 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzSurvivorTree16.Bridge.highOddDensity256_of_highOddDensity16` | — | theorem | 1211 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzSurvivorTree16.Bridge.highOddDensity16_iff_acceleratedCollatz` | — | theorem | 1221 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzSurvivorTree16.CriticalDescentAt` | — | abbrev | 1235 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzSurvivorTree16.HighOddDensityResidue16Conjecture` | — | abbrev | 1236 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzSurvivorTree16.SurvivorValueDescent16` | — | abbrev | 1238 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzSurvivorTree16.HighOddDensityResidue256Conjecture` | — | abbrev | 1239 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzSurvivorTree16.SixteenStepDescentCertificate` | — | abbrev | 1241 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzSurvivorTree16.SmallDescentCertificate` | — | abbrev | 1243 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzSurvivorTree16.CarryOverflowNonPersistence` | — | abbrev | 1244 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzSurvivorTree16.AcceleratedCollatzConjecture` | — | abbrev | 1245 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzSurvivorTree16.StrictNumericalDescent` | — | abbrev | 1246 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzSurvivorTree16.criticalDescentAt_iff_orbit_lt` | — | theorem | 1248 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzSurvivorTree16.treeSurvives16_mod_iff` | — | theorem | 1252 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzSurvivorTree16.highOddDensity16_iff_survivorValueDescent` | — | theorem | 1257 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzSurvivorTree16.sixteenStepDescentCertificate_of_nonDescent` | — | theorem | 1261 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzSurvivorTree16.affine_identity8_residue` | — | theorem | 1269 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzSurvivorTree16.affine_identity16_residue` | — | theorem | 1283 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzSurvivorTree16.correctionRatioBound_attained` | — | theorem | 1296 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzSurvivorTree16.uniform_base_cutoff_cannot_be_572` | — | theorem | 1300 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzSurvivorTree16.survives8_and_survives16_of_not_descent_573` | — | theorem | 1305 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzSurvivorTree16.survives8_and_survives16_of_not_descent` | — | theorem | 1312 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzSurvivorTree16.counterexample_2` | — | theorem | 1318 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzSurvivorTree16.counterexample_both_2` | — | theorem | 1322 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzSurvivorTree16.sixteenStepDescentCertificate_573` | — | theorem | 1328 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzSurvivorTree16.sixteenStepDescentCertificate_3` | — | theorem | 1334 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzSurvivorTree16.smallDescentCertificate_573` | — | theorem | 1339 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzSurvivorTree16.smallDescentCertificate_3` | — | theorem | 1345 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzSurvivorTree16.sixteenStepDescentCertificate_2` | — | theorem | 1351 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzSurvivorTree16.smallDescentCertificate_2` | — | theorem | 1359 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzSurvivorTree16.not_sixteenStepDescentCertificate_0` | — | theorem | 1364 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzSurvivorTree16.not_sixteenStepDescentCertificate_1` | — | theorem | 1371 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzSurvivorTree16.large_value_descent_of_highOddDensity16` | — | theorem | 1378 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzSurvivorTree16.carryOverflowNonPersistence_of_highOddDensity16` | — | theorem | 1384 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzSurvivorTree16.acceleratedCollatz_of_carry` | — | theorem | 1390 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzSurvivorTree16.acceleratedCollatz_of_highOddDensity16` | — | theorem | 1393 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzSurvivorTree16.carryOverflowNonPersistence_of_acceleratedCollatz` | — | theorem | 1399 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzSurvivorTree16.carryOverflowNonPersistence_iff_acceleratedCollatz` | — | theorem | 1403 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzSurvivorTree16.highOddDensity16_of_acceleratedCollatz_any_cutoff` | — | theorem | 1408 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzSurvivorTree16.highOddDensity16_of_acceleratedCollatz` | — | theorem | 1413 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzSurvivorTree16.highOddDensity256_of_acceleratedCollatz` | — | theorem | 1417 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzSurvivorTree16.highOddDensity256_of_highOddDensity16` | — | theorem | 1421 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzSurvivorTree16.highOddDensity16_iff_acceleratedCollatz` | — | theorem | 1427 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzSurvivorTree16.acceleratedCollatz_of_highOddDensity16_2` | — | theorem | 1436 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzSurvivorTree16.highOddDensity16_iff_acceleratedCollatz_2` | — | theorem | 1441 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzSurvivorTree16.LiteralHighOddDensityResidue16Conjecture` | — | def | 1448 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzSurvivorTree16.LiteralSurvivorValueDescent16` | — | def | 1453 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzSurvivorTree16.literalHighOddDensity16_iff_survivorValueDescent` | — | theorem | 1457 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzSurvivorTree16.highOddDensity16_of_literalHighOddDensity16` | — | theorem | 1469 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzSurvivorTree16.literalHighOddDensity16_of_highOddDensity16` | — | theorem | 1477 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzSurvivorTree16.literalHighOddDensity16_iff_highOddDensity16` | — | theorem | 1487 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzSurvivorTree16.acceleratedCollatz_of_literalHighOddDensity16` | — | theorem | 1495 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzSurvivorTree16.highOddDensity256_of_literalHighOddDensity16` | — | theorem | 1504 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzSurvivorTree16.literalHighOddDensity16_of_acceleratedCollatz` | — | theorem | 1515 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzSurvivorTree16.literalHighOddDensity16_iff_acceleratedCollatz` | — | theorem | 1535 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzSurvivorTree16.acceleratedCollatz_of_highOddDensity16_573` | — | theorem | 1544 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzSurvivorTree16.carryOverflowNonPersistence_of_highOddDensity16_573` | — | theorem | 1549 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzSurvivorTree16.highOddDensity256_of_highOddDensity16_573` | — | theorem | 1554 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzSurvivorTree16.highOddDensity16_iff_acceleratedCollatz_573` | — | theorem | 1559 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzSurvivorTree16.acceleratedCollatz_of_literalHighOddDensity16_573` | — | theorem | 1565 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzSurvivorTree16.literalHighOddDensity16_iff_acceleratedCollatz_573` | — | theorem | 1571 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzSurvivorTree16.acceleratedCollatz_of_highOddDensity16_exact` | — | theorem | 1580 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzSurvivorTree16.highOddDensity16_iff_acceleratedCollatz_exact` | — | theorem | 1585 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzSurvivorTree16.Kernel.acceleratedStep` | — | def | 1601 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzSurvivorTree16.Kernel.acceleratedOrbit` | — | def | 1605 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzSurvivorTree16.Kernel.ResidueProfile` | — | structure | 1608 | Nessuno |
| 185 | `CollatzSurvivorTree16.Kernel.residueProfile` | — | def | 1615 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzSurvivorTree16.Kernel.cycleOdds` | — | def | 1625 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzSurvivorTree16.Kernel.cycleOdds_eq_profile` | — | theorem | 1632 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzSurvivorTree16.Kernel.forwardCycleOdds` | — | def | 1642 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzSurvivorTree16.Kernel.acceleratedOrbit_succ_reverse` | — | theorem | 1647 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzSurvivorTree16.Kernel.cycleOdds_add` | — | theorem | 1652 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzSurvivorTree16.Kernel.cycleOdds_eq_forward` | — | theorem | 1666 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzSurvivorTree16.Kernel.affineCorrection` | — | def | 1681 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzSurvivorTree16.Kernel.Survives8` | — | def | 1684 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzSurvivorTree16.Kernel.Survives16` | — | def | 1687 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzSurvivorTree16.Kernel.survives8Decidable` | — | instance | 1689 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzSurvivorTree16.Kernel.survives16Decidable` | — | instance | 1692 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzSurvivorTree16.Kernel.survives16b` | — | def | 1696 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzSurvivorTree16.Kernel.counterexample_73` | — | theorem | 1699 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzSurvivorTree16.Kernel.not_survives16_implies_survives8` | — | theorem | 1703 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzSurvivorTree16.Kernel.TreeSurvives16` | — | def | 1709 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzSurvivorTree16.Kernel.treeSurvives16Decidable` | — | instance | 1711 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzSurvivorTree16.Kernel.treeSurvives16_implies_survives8` | — | theorem | 1715 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzSurvivorTree16.Kernel.treeSurvives16_implies_survives16` | — | theorem | 1719 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzSurvivorTree16.Kernel.countBlocks` | — | def | 1723 | propext |
| 205 | `CollatzSurvivorTree16.Kernel.countBlocks_eq` | — | theorem | 1727 | propext, Quot.sound |
| 206 | `CollatzSurvivorTree16.Kernel.rawChunkCount` | — | def | 1739 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzSurvivorTree16.Kernel.raw_count_eq_chunks` | — | theorem | 1743 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzSurvivorTree16.Kernel.parentResidues` | — | def | 1749 | Nessuno |
| 209 | `CollatzSurvivorTree16.Kernel.parent_filter_eq` | — | theorem | 1755 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzSurvivorTree16.Kernel.parent_count` | — | theorem | 1760 | Nessuno |
| 211 | `CollatzSurvivorTree16.Kernel.rawChunkCount_0` | — | theorem | 1764 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzSurvivorTree16.Kernel.rawChunkCount_1` | — | theorem | 1766 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzSurvivorTree16.Kernel.rawChunkCount_2` | — | theorem | 1768 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzSurvivorTree16.Kernel.rawChunkCount_3` | — | theorem | 1770 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzSurvivorTree16.Kernel.rawChunkCount_4` | — | theorem | 1772 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzSurvivorTree16.Kernel.rawChunkCount_5` | — | theorem | 1774 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzSurvivorTree16.Kernel.rawChunkCount_6` | — | theorem | 1776 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzSurvivorTree16.Kernel.rawChunkCount_7` | — | theorem | 1778 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzSurvivorTree16.Kernel.rawChunkCount_8` | — | theorem | 1780 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzSurvivorTree16.Kernel.rawChunkCount_9` | — | theorem | 1782 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzSurvivorTree16.Kernel.rawChunkCount_10` | — | theorem | 1784 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzSurvivorTree16.Kernel.rawChunkCount_11` | — | theorem | 1786 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzSurvivorTree16.Kernel.rawChunkCount_12` | — | theorem | 1788 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzSurvivorTree16.Kernel.rawChunkCount_13` | — | theorem | 1790 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzSurvivorTree16.Kernel.rawChunkCount_14` | — | theorem | 1792 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzSurvivorTree16.Kernel.rawChunkCount_15` | — | theorem | 1794 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzSurvivorTree16.Kernel.rawChunkCount_16` | — | theorem | 1796 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzSurvivorTree16.Kernel.rawChunkCount_17` | — | theorem | 1798 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzSurvivorTree16.Kernel.rawChunkCount_18` | — | theorem | 1800 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzSurvivorTree16.Kernel.rawChunkCount_19` | — | theorem | 1802 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzSurvivorTree16.Kernel.rawChunkCount_20` | — | theorem | 1804 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzSurvivorTree16.Kernel.rawChunkCount_21` | — | theorem | 1806 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzSurvivorTree16.Kernel.rawChunkCount_22` | — | theorem | 1808 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzSurvivorTree16.Kernel.rawChunkCount_23` | — | theorem | 1810 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzSurvivorTree16.Kernel.rawChunkCount_24` | — | theorem | 1812 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzSurvivorTree16.Kernel.rawChunkCount_25` | — | theorem | 1814 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzSurvivorTree16.Kernel.rawChunkCount_26` | — | theorem | 1816 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzSurvivorTree16.Kernel.rawChunkCount_27` | — | theorem | 1818 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzSurvivorTree16.Kernel.rawChunkCount_28` | — | theorem | 1820 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzSurvivorTree16.Kernel.rawChunkCount_29` | — | theorem | 1822 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzSurvivorTree16.Kernel.rawChunkCount_30` | — | theorem | 1824 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzSurvivorTree16.Kernel.rawChunkCount_31` | — | theorem | 1826 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzSurvivorTree16.Kernel.rawChunkCount_32` | — | theorem | 1828 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzSurvivorTree16.Kernel.rawChunkCount_33` | — | theorem | 1830 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzSurvivorTree16.Kernel.rawChunkCount_34` | — | theorem | 1832 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzSurvivorTree16.Kernel.rawChunkCount_35` | — | theorem | 1834 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzSurvivorTree16.Kernel.rawChunkCount_36` | — | theorem | 1836 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzSurvivorTree16.Kernel.rawChunkCount_37` | — | theorem | 1838 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzSurvivorTree16.Kernel.rawChunkCount_38` | — | theorem | 1840 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzSurvivorTree16.Kernel.rawChunkCount_39` | — | theorem | 1842 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzSurvivorTree16.Kernel.rawChunkCount_40` | — | theorem | 1844 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzSurvivorTree16.Kernel.rawChunkCount_41` | — | theorem | 1846 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzSurvivorTree16.Kernel.rawChunkCount_42` | — | theorem | 1848 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzSurvivorTree16.Kernel.rawChunkCount_43` | — | theorem | 1850 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzSurvivorTree16.Kernel.rawChunkCount_44` | — | theorem | 1852 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzSurvivorTree16.Kernel.rawChunkCount_45` | — | theorem | 1854 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzSurvivorTree16.Kernel.rawChunkCount_46` | — | theorem | 1856 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzSurvivorTree16.Kernel.rawChunkCount_47` | — | theorem | 1858 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzSurvivorTree16.Kernel.rawChunkCount_48` | — | theorem | 1860 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzSurvivorTree16.Kernel.rawChunkCount_49` | — | theorem | 1862 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzSurvivorTree16.Kernel.rawChunkCount_50` | — | theorem | 1864 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzSurvivorTree16.Kernel.rawChunkCount_51` | — | theorem | 1866 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzSurvivorTree16.Kernel.rawChunkCount_52` | — | theorem | 1868 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzSurvivorTree16.Kernel.rawChunkCount_53` | — | theorem | 1870 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzSurvivorTree16.Kernel.rawChunkCount_54` | — | theorem | 1872 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzSurvivorTree16.Kernel.rawChunkCount_55` | — | theorem | 1874 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzSurvivorTree16.Kernel.rawChunkCount_56` | — | theorem | 1876 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzSurvivorTree16.Kernel.rawChunkCount_57` | — | theorem | 1878 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzSurvivorTree16.Kernel.rawChunkCount_58` | — | theorem | 1880 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzSurvivorTree16.Kernel.rawChunkCount_59` | — | theorem | 1882 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzSurvivorTree16.Kernel.rawChunkCount_60` | — | theorem | 1884 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzSurvivorTree16.Kernel.rawChunkCount_61` | — | theorem | 1886 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzSurvivorTree16.Kernel.rawChunkCount_62` | — | theorem | 1888 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzSurvivorTree16.Kernel.rawChunkCount_63` | — | theorem | 1890 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzSurvivorTree16.Kernel.rawChunkCount_64` | — | theorem | 1892 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzSurvivorTree16.Kernel.rawChunkCount_65` | — | theorem | 1894 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzSurvivorTree16.Kernel.rawChunkCount_66` | — | theorem | 1896 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzSurvivorTree16.Kernel.rawChunkCount_67` | — | theorem | 1898 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzSurvivorTree16.Kernel.rawChunkCount_68` | — | theorem | 1900 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzSurvivorTree16.Kernel.rawChunkCount_69` | — | theorem | 1902 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzSurvivorTree16.Kernel.rawChunkCount_70` | — | theorem | 1904 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzSurvivorTree16.Kernel.rawChunkCount_71` | — | theorem | 1906 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzSurvivorTree16.Kernel.rawChunkCount_72` | — | theorem | 1908 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzSurvivorTree16.Kernel.rawChunkCount_73` | — | theorem | 1910 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzSurvivorTree16.Kernel.rawChunkCount_74` | — | theorem | 1912 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzSurvivorTree16.Kernel.rawChunkCount_75` | — | theorem | 1914 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzSurvivorTree16.Kernel.rawChunkCount_76` | — | theorem | 1916 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzSurvivorTree16.Kernel.rawChunkCount_77` | — | theorem | 1918 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzSurvivorTree16.Kernel.rawChunkCount_78` | — | theorem | 1920 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzSurvivorTree16.Kernel.rawChunkCount_79` | — | theorem | 1922 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzSurvivorTree16.Kernel.rawChunkCount_80` | — | theorem | 1924 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzSurvivorTree16.Kernel.rawChunkCount_81` | — | theorem | 1926 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzSurvivorTree16.Kernel.rawChunkCount_82` | — | theorem | 1928 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzSurvivorTree16.Kernel.rawChunkCount_83` | — | theorem | 1930 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzSurvivorTree16.Kernel.rawChunkCount_84` | — | theorem | 1932 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzSurvivorTree16.Kernel.rawChunkCount_85` | — | theorem | 1934 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzSurvivorTree16.Kernel.rawChunkCount_86` | — | theorem | 1936 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzSurvivorTree16.Kernel.rawChunkCount_87` | — | theorem | 1938 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzSurvivorTree16.Kernel.rawChunkCount_88` | — | theorem | 1940 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzSurvivorTree16.Kernel.rawChunkCount_89` | — | theorem | 1942 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzSurvivorTree16.Kernel.rawChunkCount_90` | — | theorem | 1944 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzSurvivorTree16.Kernel.rawChunkCount_91` | — | theorem | 1946 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzSurvivorTree16.Kernel.rawChunkCount_92` | — | theorem | 1948 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzSurvivorTree16.Kernel.rawChunkCount_93` | — | theorem | 1950 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzSurvivorTree16.Kernel.rawChunkCount_94` | — | theorem | 1952 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzSurvivorTree16.Kernel.rawChunkCount_95` | — | theorem | 1954 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzSurvivorTree16.Kernel.rawChunkCount_96` | — | theorem | 1956 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzSurvivorTree16.Kernel.rawChunkCount_97` | — | theorem | 1958 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzSurvivorTree16.Kernel.rawChunkCount_98` | — | theorem | 1960 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzSurvivorTree16.Kernel.rawChunkCount_99` | — | theorem | 1962 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzSurvivorTree16.Kernel.rawChunkCount_100` | — | theorem | 1964 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzSurvivorTree16.Kernel.rawChunkCount_101` | — | theorem | 1966 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzSurvivorTree16.Kernel.rawChunkCount_102` | — | theorem | 1968 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzSurvivorTree16.Kernel.rawChunkCount_103` | — | theorem | 1970 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzSurvivorTree16.Kernel.rawChunkCount_104` | — | theorem | 1972 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzSurvivorTree16.Kernel.rawChunkCount_105` | — | theorem | 1974 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzSurvivorTree16.Kernel.rawChunkCount_106` | — | theorem | 1976 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzSurvivorTree16.Kernel.rawChunkCount_107` | — | theorem | 1978 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzSurvivorTree16.Kernel.rawChunkCount_108` | — | theorem | 1980 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzSurvivorTree16.Kernel.rawChunkCount_109` | — | theorem | 1982 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzSurvivorTree16.Kernel.rawChunkCount_110` | — | theorem | 1984 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzSurvivorTree16.Kernel.rawChunkCount_111` | — | theorem | 1986 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzSurvivorTree16.Kernel.rawChunkCount_112` | — | theorem | 1988 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzSurvivorTree16.Kernel.rawChunkCount_113` | — | theorem | 1990 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzSurvivorTree16.Kernel.rawChunkCount_114` | — | theorem | 1992 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzSurvivorTree16.Kernel.rawChunkCount_115` | — | theorem | 1994 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzSurvivorTree16.Kernel.rawChunkCount_116` | — | theorem | 1996 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzSurvivorTree16.Kernel.rawChunkCount_117` | — | theorem | 1998 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzSurvivorTree16.Kernel.rawChunkCount_118` | — | theorem | 2000 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzSurvivorTree16.Kernel.rawChunkCount_119` | — | theorem | 2002 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzSurvivorTree16.Kernel.rawChunkCount_120` | — | theorem | 2004 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzSurvivorTree16.Kernel.rawChunkCount_121` | — | theorem | 2006 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzSurvivorTree16.Kernel.rawChunkCount_122` | — | theorem | 2008 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzSurvivorTree16.Kernel.rawChunkCount_123` | — | theorem | 2010 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzSurvivorTree16.Kernel.rawChunkCount_124` | — | theorem | 2012 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzSurvivorTree16.Kernel.rawChunkCount_125` | — | theorem | 2014 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzSurvivorTree16.Kernel.rawChunkCount_126` | — | theorem | 2016 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzSurvivorTree16.Kernel.rawChunkCount_127` | — | theorem | 2018 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzSurvivorTree16.Kernel.rawChunkCount_128` | — | theorem | 2020 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzSurvivorTree16.Kernel.rawChunkCount_129` | — | theorem | 2022 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzSurvivorTree16.Kernel.rawChunkCount_130` | — | theorem | 2024 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzSurvivorTree16.Kernel.rawChunkCount_131` | — | theorem | 2026 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzSurvivorTree16.Kernel.rawChunkCount_132` | — | theorem | 2028 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzSurvivorTree16.Kernel.rawChunkCount_133` | — | theorem | 2030 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzSurvivorTree16.Kernel.rawChunkCount_134` | — | theorem | 2032 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzSurvivorTree16.Kernel.rawChunkCount_135` | — | theorem | 2034 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzSurvivorTree16.Kernel.rawChunkCount_136` | — | theorem | 2036 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzSurvivorTree16.Kernel.rawChunkCount_137` | — | theorem | 2038 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzSurvivorTree16.Kernel.rawChunkCount_138` | — | theorem | 2040 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzSurvivorTree16.Kernel.rawChunkCount_139` | — | theorem | 2042 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzSurvivorTree16.Kernel.rawChunkCount_140` | — | theorem | 2044 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzSurvivorTree16.Kernel.rawChunkCount_141` | — | theorem | 2046 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzSurvivorTree16.Kernel.rawChunkCount_142` | — | theorem | 2048 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzSurvivorTree16.Kernel.rawChunkCount_143` | — | theorem | 2050 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzSurvivorTree16.Kernel.rawChunkCount_144` | — | theorem | 2052 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzSurvivorTree16.Kernel.rawChunkCount_145` | — | theorem | 2054 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzSurvivorTree16.Kernel.rawChunkCount_146` | — | theorem | 2056 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzSurvivorTree16.Kernel.rawChunkCount_147` | — | theorem | 2058 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzSurvivorTree16.Kernel.rawChunkCount_148` | — | theorem | 2060 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzSurvivorTree16.Kernel.rawChunkCount_149` | — | theorem | 2062 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzSurvivorTree16.Kernel.rawChunkCount_150` | — | theorem | 2064 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzSurvivorTree16.Kernel.rawChunkCount_151` | — | theorem | 2066 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzSurvivorTree16.Kernel.rawChunkCount_152` | — | theorem | 2068 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzSurvivorTree16.Kernel.rawChunkCount_153` | — | theorem | 2070 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzSurvivorTree16.Kernel.rawChunkCount_154` | — | theorem | 2072 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzSurvivorTree16.Kernel.rawChunkCount_155` | — | theorem | 2074 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzSurvivorTree16.Kernel.rawChunkCount_156` | — | theorem | 2076 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzSurvivorTree16.Kernel.rawChunkCount_157` | — | theorem | 2078 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzSurvivorTree16.Kernel.rawChunkCount_158` | — | theorem | 2080 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzSurvivorTree16.Kernel.rawChunkCount_159` | — | theorem | 2082 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzSurvivorTree16.Kernel.rawChunkCount_160` | — | theorem | 2084 | propext, Classical.choice, Quot.sound |
| 372 | `CollatzSurvivorTree16.Kernel.rawChunkCount_161` | — | theorem | 2086 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzSurvivorTree16.Kernel.rawChunkCount_162` | — | theorem | 2088 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzSurvivorTree16.Kernel.rawChunkCount_163` | — | theorem | 2090 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzSurvivorTree16.Kernel.rawChunkCount_164` | — | theorem | 2092 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzSurvivorTree16.Kernel.rawChunkCount_165` | — | theorem | 2094 | propext, Classical.choice, Quot.sound |
| 377 | `CollatzSurvivorTree16.Kernel.rawChunkCount_166` | — | theorem | 2096 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzSurvivorTree16.Kernel.rawChunkCount_167` | — | theorem | 2098 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzSurvivorTree16.Kernel.rawChunkCount_168` | — | theorem | 2100 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzSurvivorTree16.Kernel.rawChunkCount_169` | — | theorem | 2102 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzSurvivorTree16.Kernel.rawChunkCount_170` | — | theorem | 2104 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzSurvivorTree16.Kernel.rawChunkCount_171` | — | theorem | 2106 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzSurvivorTree16.Kernel.rawChunkCount_172` | — | theorem | 2108 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzSurvivorTree16.Kernel.rawChunkCount_173` | — | theorem | 2110 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzSurvivorTree16.Kernel.rawChunkCount_174` | — | theorem | 2112 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzSurvivorTree16.Kernel.rawChunkCount_175` | — | theorem | 2114 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzSurvivorTree16.Kernel.rawChunkCount_176` | — | theorem | 2116 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzSurvivorTree16.Kernel.rawChunkCount_177` | — | theorem | 2118 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzSurvivorTree16.Kernel.rawChunkCount_178` | — | theorem | 2120 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzSurvivorTree16.Kernel.rawChunkCount_179` | — | theorem | 2122 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzSurvivorTree16.Kernel.rawChunkCount_180` | — | theorem | 2124 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzSurvivorTree16.Kernel.rawChunkCount_181` | — | theorem | 2126 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzSurvivorTree16.Kernel.rawChunkCount_182` | — | theorem | 2128 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzSurvivorTree16.Kernel.rawChunkCount_183` | — | theorem | 2130 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzSurvivorTree16.Kernel.rawChunkCount_184` | — | theorem | 2132 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzSurvivorTree16.Kernel.rawChunkCount_185` | — | theorem | 2134 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzSurvivorTree16.Kernel.rawChunkCount_186` | — | theorem | 2136 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzSurvivorTree16.Kernel.rawChunkCount_187` | — | theorem | 2138 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzSurvivorTree16.Kernel.rawChunkCount_188` | — | theorem | 2140 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzSurvivorTree16.Kernel.rawChunkCount_189` | — | theorem | 2142 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzSurvivorTree16.Kernel.rawChunkCount_190` | — | theorem | 2144 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzSurvivorTree16.Kernel.rawChunkCount_191` | — | theorem | 2146 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzSurvivorTree16.Kernel.rawChunkCount_192` | — | theorem | 2148 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzSurvivorTree16.Kernel.rawChunkCount_193` | — | theorem | 2150 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzSurvivorTree16.Kernel.rawChunkCount_194` | — | theorem | 2152 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzSurvivorTree16.Kernel.rawChunkCount_195` | — | theorem | 2154 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzSurvivorTree16.Kernel.rawChunkCount_196` | — | theorem | 2156 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzSurvivorTree16.Kernel.rawChunkCount_197` | — | theorem | 2158 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzSurvivorTree16.Kernel.rawChunkCount_198` | — | theorem | 2160 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzSurvivorTree16.Kernel.rawChunkCount_199` | — | theorem | 2162 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzSurvivorTree16.Kernel.rawChunkCount_200` | — | theorem | 2164 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzSurvivorTree16.Kernel.rawChunkCount_201` | — | theorem | 2166 | propext, Classical.choice, Quot.sound |
| 413 | `CollatzSurvivorTree16.Kernel.rawChunkCount_202` | — | theorem | 2168 | propext, Classical.choice, Quot.sound |
| 414 | `CollatzSurvivorTree16.Kernel.rawChunkCount_203` | — | theorem | 2170 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzSurvivorTree16.Kernel.rawChunkCount_204` | — | theorem | 2172 | propext, Classical.choice, Quot.sound |
| 416 | `CollatzSurvivorTree16.Kernel.rawChunkCount_205` | — | theorem | 2174 | propext, Classical.choice, Quot.sound |
| 417 | `CollatzSurvivorTree16.Kernel.rawChunkCount_206` | — | theorem | 2176 | propext, Classical.choice, Quot.sound |
| 418 | `CollatzSurvivorTree16.Kernel.rawChunkCount_207` | — | theorem | 2178 | propext, Classical.choice, Quot.sound |
| 419 | `CollatzSurvivorTree16.Kernel.rawChunkCount_208` | — | theorem | 2180 | propext, Classical.choice, Quot.sound |
| 420 | `CollatzSurvivorTree16.Kernel.rawChunkCount_209` | — | theorem | 2182 | propext, Classical.choice, Quot.sound |
| 421 | `CollatzSurvivorTree16.Kernel.rawChunkCount_210` | — | theorem | 2184 | propext, Classical.choice, Quot.sound |
| 422 | `CollatzSurvivorTree16.Kernel.rawChunkCount_211` | — | theorem | 2186 | propext, Classical.choice, Quot.sound |
| 423 | `CollatzSurvivorTree16.Kernel.rawChunkCount_212` | — | theorem | 2188 | propext, Classical.choice, Quot.sound |
| 424 | `CollatzSurvivorTree16.Kernel.rawChunkCount_213` | — | theorem | 2190 | propext, Classical.choice, Quot.sound |
| 425 | `CollatzSurvivorTree16.Kernel.rawChunkCount_214` | — | theorem | 2192 | propext, Classical.choice, Quot.sound |
| 426 | `CollatzSurvivorTree16.Kernel.rawChunkCount_215` | — | theorem | 2194 | propext, Classical.choice, Quot.sound |
| 427 | `CollatzSurvivorTree16.Kernel.rawChunkCount_216` | — | theorem | 2196 | propext, Classical.choice, Quot.sound |
| 428 | `CollatzSurvivorTree16.Kernel.rawChunkCount_217` | — | theorem | 2198 | propext, Classical.choice, Quot.sound |
| 429 | `CollatzSurvivorTree16.Kernel.rawChunkCount_218` | — | theorem | 2200 | propext, Classical.choice, Quot.sound |
| 430 | `CollatzSurvivorTree16.Kernel.rawChunkCount_219` | — | theorem | 2202 | propext, Classical.choice, Quot.sound |
| 431 | `CollatzSurvivorTree16.Kernel.rawChunkCount_220` | — | theorem | 2204 | propext, Classical.choice, Quot.sound |
| 432 | `CollatzSurvivorTree16.Kernel.rawChunkCount_221` | — | theorem | 2206 | propext, Classical.choice, Quot.sound |
| 433 | `CollatzSurvivorTree16.Kernel.rawChunkCount_222` | — | theorem | 2208 | propext, Classical.choice, Quot.sound |
| 434 | `CollatzSurvivorTree16.Kernel.rawChunkCount_223` | — | theorem | 2210 | propext, Classical.choice, Quot.sound |
| 435 | `CollatzSurvivorTree16.Kernel.rawChunkCount_224` | — | theorem | 2212 | propext, Classical.choice, Quot.sound |
| 436 | `CollatzSurvivorTree16.Kernel.rawChunkCount_225` | — | theorem | 2214 | propext, Classical.choice, Quot.sound |
| 437 | `CollatzSurvivorTree16.Kernel.rawChunkCount_226` | — | theorem | 2216 | propext, Classical.choice, Quot.sound |
| 438 | `CollatzSurvivorTree16.Kernel.rawChunkCount_227` | — | theorem | 2218 | propext, Classical.choice, Quot.sound |
| 439 | `CollatzSurvivorTree16.Kernel.rawChunkCount_228` | — | theorem | 2220 | propext, Classical.choice, Quot.sound |
| 440 | `CollatzSurvivorTree16.Kernel.rawChunkCount_229` | — | theorem | 2222 | propext, Classical.choice, Quot.sound |
| 441 | `CollatzSurvivorTree16.Kernel.rawChunkCount_230` | — | theorem | 2224 | propext, Classical.choice, Quot.sound |
| 442 | `CollatzSurvivorTree16.Kernel.rawChunkCount_231` | — | theorem | 2226 | propext, Classical.choice, Quot.sound |
| 443 | `CollatzSurvivorTree16.Kernel.rawChunkCount_232` | — | theorem | 2228 | propext, Classical.choice, Quot.sound |
| 444 | `CollatzSurvivorTree16.Kernel.rawChunkCount_233` | — | theorem | 2230 | propext, Classical.choice, Quot.sound |
| 445 | `CollatzSurvivorTree16.Kernel.rawChunkCount_234` | — | theorem | 2232 | propext, Classical.choice, Quot.sound |
| 446 | `CollatzSurvivorTree16.Kernel.rawChunkCount_235` | — | theorem | 2234 | propext, Classical.choice, Quot.sound |
| 447 | `CollatzSurvivorTree16.Kernel.rawChunkCount_236` | — | theorem | 2236 | propext, Classical.choice, Quot.sound |
| 448 | `CollatzSurvivorTree16.Kernel.rawChunkCount_237` | — | theorem | 2238 | propext, Classical.choice, Quot.sound |
| 449 | `CollatzSurvivorTree16.Kernel.rawChunkCount_238` | — | theorem | 2240 | propext, Classical.choice, Quot.sound |
| 450 | `CollatzSurvivorTree16.Kernel.rawChunkCount_239` | — | theorem | 2242 | propext, Classical.choice, Quot.sound |
| 451 | `CollatzSurvivorTree16.Kernel.rawChunkCount_240` | — | theorem | 2244 | propext, Classical.choice, Quot.sound |
| 452 | `CollatzSurvivorTree16.Kernel.rawChunkCount_241` | — | theorem | 2246 | propext, Classical.choice, Quot.sound |
| 453 | `CollatzSurvivorTree16.Kernel.rawChunkCount_242` | — | theorem | 2248 | propext, Classical.choice, Quot.sound |
| 454 | `CollatzSurvivorTree16.Kernel.rawChunkCount_243` | — | theorem | 2250 | propext, Classical.choice, Quot.sound |
| 455 | `CollatzSurvivorTree16.Kernel.rawChunkCount_244` | — | theorem | 2252 | propext, Classical.choice, Quot.sound |
| 456 | `CollatzSurvivorTree16.Kernel.rawChunkCount_245` | — | theorem | 2254 | propext, Classical.choice, Quot.sound |
| 457 | `CollatzSurvivorTree16.Kernel.rawChunkCount_246` | — | theorem | 2256 | propext, Classical.choice, Quot.sound |
| 458 | `CollatzSurvivorTree16.Kernel.rawChunkCount_247` | — | theorem | 2258 | propext, Classical.choice, Quot.sound |
| 459 | `CollatzSurvivorTree16.Kernel.rawChunkCount_248` | — | theorem | 2260 | propext, Classical.choice, Quot.sound |
| 460 | `CollatzSurvivorTree16.Kernel.rawChunkCount_249` | — | theorem | 2262 | propext, Classical.choice, Quot.sound |
| 461 | `CollatzSurvivorTree16.Kernel.rawChunkCount_250` | — | theorem | 2264 | propext, Classical.choice, Quot.sound |
| 462 | `CollatzSurvivorTree16.Kernel.rawChunkCount_251` | — | theorem | 2266 | propext, Classical.choice, Quot.sound |
| 463 | `CollatzSurvivorTree16.Kernel.rawChunkCount_252` | — | theorem | 2268 | propext, Classical.choice, Quot.sound |
| 464 | `CollatzSurvivorTree16.Kernel.rawChunkCount_253` | — | theorem | 2270 | propext, Classical.choice, Quot.sound |
| 465 | `CollatzSurvivorTree16.Kernel.rawChunkCount_254` | — | theorem | 2272 | propext, Classical.choice, Quot.sound |
| 466 | `CollatzSurvivorTree16.Kernel.rawChunkCount_255` | — | theorem | 2274 | propext, Classical.choice, Quot.sound |
| 467 | `CollatzSurvivorTree16.Kernel.raw_count_exact` | — | theorem | 2277 | propext, Classical.choice, Quot.sound |
| 468 | `CollatzSurvivorTree16.Kernel.N16_card` | — | theorem | 2284 | propext, Classical.choice, Quot.sound |
| 469 | `CollatzSurvivorTree16.Kernel.raw_not_below_nine_percent` | — | theorem | 2289 | propext, Classical.choice, Quot.sound |
| 470 | `CollatzSurvivorTree16.Kernel.raw_density_counterexample` | — | theorem | 2295 | Nessuno |
| 471 | `CollatzSurvivorTree16.Kernel.parentFiberCount` | — | def | 2299 | propext, Classical.choice, Quot.sound |
| 472 | `CollatzSurvivorTree16.Kernel.TreeN16` | — | def | 2303 | propext, Classical.choice, Quot.sound |
| 473 | `CollatzSurvivorTree16.Kernel.parentFiberCount_27` | — | theorem | 2305 | propext, Classical.choice, Quot.sound |
| 474 | `CollatzSurvivorTree16.Kernel.parentFiberCount_31` | — | theorem | 2307 | propext, Classical.choice, Quot.sound |
| 475 | `CollatzSurvivorTree16.Kernel.parentFiberCount_41` | — | theorem | 2309 | propext, Classical.choice, Quot.sound |
| 476 | `CollatzSurvivorTree16.Kernel.parentFiberCount_47` | — | theorem | 2311 | propext, Classical.choice, Quot.sound |
| 477 | `CollatzSurvivorTree16.Kernel.parentFiberCount_54` | — | theorem | 2313 | propext, Classical.choice, Quot.sound |
| 478 | `CollatzSurvivorTree16.Kernel.parentFiberCount_55` | — | theorem | 2315 | propext, Classical.choice, Quot.sound |
| 479 | `CollatzSurvivorTree16.Kernel.parentFiberCount_62` | — | theorem | 2317 | propext, Classical.choice, Quot.sound |
| 480 | `CollatzSurvivorTree16.Kernel.parentFiberCount_63` | — | theorem | 2319 | propext, Classical.choice, Quot.sound |
| 481 | `CollatzSurvivorTree16.Kernel.parentFiberCount_71` | — | theorem | 2321 | propext, Classical.choice, Quot.sound |
| 482 | `CollatzSurvivorTree16.Kernel.parentFiberCount_82` | — | theorem | 2323 | propext, Classical.choice, Quot.sound |
| 483 | `CollatzSurvivorTree16.Kernel.parentFiberCount_83` | — | theorem | 2325 | propext, Classical.choice, Quot.sound |
| 484 | `CollatzSurvivorTree16.Kernel.parentFiberCount_91` | — | theorem | 2327 | propext, Classical.choice, Quot.sound |
| 485 | `CollatzSurvivorTree16.Kernel.parentFiberCount_103` | — | theorem | 2329 | propext, Classical.choice, Quot.sound |
| 486 | `CollatzSurvivorTree16.Kernel.parentFiberCount_111` | — | theorem | 2331 | propext, Classical.choice, Quot.sound |
| 487 | `CollatzSurvivorTree16.Kernel.parentFiberCount_121` | — | theorem | 2333 | propext, Classical.choice, Quot.sound |
| 488 | `CollatzSurvivorTree16.Kernel.parentFiberCount_126` | — | theorem | 2335 | propext, Classical.choice, Quot.sound |
| 489 | `CollatzSurvivorTree16.Kernel.parentFiberCount_127` | — | theorem | 2337 | propext, Classical.choice, Quot.sound |
| 490 | `CollatzSurvivorTree16.Kernel.parentFiberCount_137` | — | theorem | 2339 | propext, Classical.choice, Quot.sound |
| 491 | `CollatzSurvivorTree16.Kernel.parentFiberCount_155` | — | theorem | 2341 | propext, Classical.choice, Quot.sound |
| 492 | `CollatzSurvivorTree16.Kernel.parentFiberCount_159` | — | theorem | 2343 | propext, Classical.choice, Quot.sound |
| 493 | `CollatzSurvivorTree16.Kernel.parentFiberCount_167` | — | theorem | 2345 | propext, Classical.choice, Quot.sound |
| 494 | `CollatzSurvivorTree16.Kernel.parentFiberCount_169` | — | theorem | 2347 | propext, Classical.choice, Quot.sound |
| 495 | `CollatzSurvivorTree16.Kernel.parentFiberCount_191` | — | theorem | 2349 | propext, Classical.choice, Quot.sound |
| 496 | `CollatzSurvivorTree16.Kernel.parentFiberCount_206` | — | theorem | 2351 | propext, Classical.choice, Quot.sound |
| 497 | `CollatzSurvivorTree16.Kernel.parentFiberCount_207` | — | theorem | 2353 | propext, Classical.choice, Quot.sound |
| 498 | `CollatzSurvivorTree16.Kernel.parentFiberCount_222` | — | theorem | 2355 | propext, Classical.choice, Quot.sound |
| 499 | `CollatzSurvivorTree16.Kernel.parentFiberCount_223` | — | theorem | 2357 | propext, Classical.choice, Quot.sound |
| 500 | `CollatzSurvivorTree16.Kernel.parentFiberCount_225` | — | theorem | 2359 | propext, Classical.choice, Quot.sound |
| 501 | `CollatzSurvivorTree16.Kernel.parentFiberCount_231` | — | theorem | 2361 | propext, Classical.choice, Quot.sound |
| 502 | `CollatzSurvivorTree16.Kernel.parentFiberCount_233` | — | theorem | 2363 | propext, Classical.choice, Quot.sound |
| 503 | `CollatzSurvivorTree16.Kernel.parentFiberCount_235` | — | theorem | 2365 | propext, Classical.choice, Quot.sound |
| 504 | `CollatzSurvivorTree16.Kernel.parentFiberCount_239` | — | theorem | 2367 | propext, Classical.choice, Quot.sound |
| 505 | `CollatzSurvivorTree16.Kernel.parentFiberCount_251` | — | theorem | 2369 | propext, Classical.choice, Quot.sound |
| 506 | `CollatzSurvivorTree16.Kernel.parentFiberCount_252` | — | theorem | 2371 | propext, Classical.choice, Quot.sound |
| 507 | `CollatzSurvivorTree16.Kernel.parentFiberCount_253` | — | theorem | 2373 | propext, Classical.choice, Quot.sound |
| 508 | `CollatzSurvivorTree16.Kernel.parentFiberCount_254` | — | theorem | 2375 | propext, Classical.choice, Quot.sound |
| 509 | `CollatzSurvivorTree16.Kernel.parentFiberCount_255` | — | theorem | 2377 | propext, Classical.choice, Quot.sound |
| 510 | `CollatzSurvivorTree16.Kernel.treeN16_exact` | — | theorem | 2380 | propext, Classical.choice, Quot.sound |
| 511 | `CollatzSurvivorTree16.Kernel.treeN16_below_nine_percent` | — | theorem | 2388 | propext, Classical.choice, Quot.sound |
| 512 | `CollatzSurvivorTree16.Kernel.raw_tree_count_difference` | — | theorem | 2393 | Nessuno |
| 513 | `CollatzSurvivorTree16.Kernel.count_eq_sum_mod_fibers` | — | theorem | 2396 | propext, Classical.choice, Quot.sound |
| 514 | `CollatzSurvivorTree16.Kernel.treeN16_eq_finset_parent` | — | theorem | 2444 | propext, Classical.choice, Quot.sound |
| 515 | `CollatzSurvivorTree16.Kernel.treeFiber_eq_zero_of_not_parent` | — | theorem | 2452 | propext, Classical.choice, Quot.sound |
| 516 | `CollatzSurvivorTree16.Kernel.treeFiber_eq_parentFiberCount` | — | theorem | 2462 | propext, Classical.choice, Quot.sound |
| 517 | `CollatzSurvivorTree16.Kernel.tree_count_eq_treeN16` | — | theorem | 2473 | propext, Classical.choice, Quot.sound |
| 518 | `CollatzSurvivorTree16.Kernel.treeN16_card` | — | theorem | 2495 | propext, Classical.choice, Quot.sound |
| 519 | `CollatzSurvivorTree16.Kernel.raw_count_sub_tree_count` | — | theorem | 2500 | propext, Classical.choice, Quot.sound |
| 520 | `CollatzSurvivorTree16.cycleOdds_front_succ` | — | theorem | 2513 | propext, Classical.choice, Quot.sound |
| 521 | `CollatzSurvivorTree16.kernel_cycleOdds_eq` | — | theorem | 2525 | propext, Classical.choice, Quot.sound |
| 522 | `CollatzSurvivorTree16.kernel_survives8_iff` | — | theorem | 2539 | propext, Classical.choice, Quot.sound |
| 523 | `CollatzSurvivorTree16.kernel_survives16_iff` | — | theorem | 2544 | propext, Classical.choice, Quot.sound |
| 524 | `CollatzSurvivorTree16.kernel_treeSurvives16_iff` | — | theorem | 2549 | propext, Classical.choice, Quot.sound |
| 525 | `CollatzSurvivorTree16.raw_count_exact_canonical` | — | theorem | 2555 | propext, Classical.choice, Quot.sound |
| 526 | `CollatzSurvivorTree16.tree_count_exact_canonical` | — | theorem | 2565 | propext, Classical.choice, Quot.sound |
| 527 | `Collatz.Level10.SurvivorTree16.Audit.acceleratedStep` | — | def | 2591 | propext, Classical.choice, Quot.sound |
| 528 | `Collatz.Level10.SurvivorTree16.Audit.acceleratedOrbit` | — | def | 2595 | propext, Classical.choice, Quot.sound |
| 529 | `Collatz.Level10.SurvivorTree16.Audit.cycleOdds` | — | def | 2598 | propext, Classical.choice, Quot.sound |
| 530 | `Collatz.Level10.SurvivorTree16.Audit.cycleCorrection` | — | def | 2603 | propext, Classical.choice, Quot.sound |
| 531 | `Collatz.Level10.SurvivorTree16.Audit.Survives8` | — | def | 2610 | propext, Classical.choice, Quot.sound |
| 532 | `Collatz.Level10.SurvivorTree16.Audit.Survives16` | — | def | 2613 | propext, Classical.choice, Quot.sound |
| 533 | `Collatz.Level10.SurvivorTree16.Audit.TreeSurvives16` | — | def | 2616 | propext, Classical.choice, Quot.sound |
| 534 | `Collatz.Level10.SurvivorTree16.Audit.treeSurvives16_implies_survives8` | — | theorem | 2619 | propext, Classical.choice, Quot.sound |
| 535 | `Collatz.Level10.SurvivorTree16.Audit.hierarchy_counterexample` | — | theorem | 2623 | propext, Classical.choice, Quot.sound |
| 536 | `Collatz.Level10.SurvivorTree16.Audit.hierarchy_counterexample'` | — | theorem | 2628 | propext, Classical.choice, Quot.sound |
| 537 | `Collatz.Level10.SurvivorTree16.Audit.literal_hierarchy_false` | — | theorem | 2632 | propext, Classical.choice, Quot.sound |
| 538 | `Collatz.Level10.SurvivorTree16.Audit.literal_N16_as_binomial_sum` | — | theorem | 2639 | propext, Classical.choice, Quot.sound |
| 539 | `Collatz.Level10.SurvivorTree16.Audit.literal_density_not_below_nine_percent` | — | theorem | 2644 | Nessuno |
| 540 | `Collatz.Level10.SurvivorTree16.Audit.tree_density_below_nine_percent` | — | theorem | 2648 | Nessuno |
| 541 | `Collatz.Level10.SurvivorTree16.Audit.counterexample_count_arithmetic` | — | theorem | 2652 | Nessuno |
| 542 | `Collatz.Level10.SurvivorTree16.Audit.survivor_parent_table_arithmetic` | — | theorem | 2657 | Nessuno |
| 543 | `Collatz.Level10.SurvivorTree16.Audit.uniform_ratio_attained` | — | theorem | 2665 | propext, Classical.choice, Quot.sound |
| 544 | `Collatz.Level10.SurvivorTree16.Audit.uniform_cutoff_573_sharp` | — | theorem | 2671 | Nessuno |
| 545 | `Collatz.Level10.SurvivorTree16.Audit.good16_nondescent_below_26` | — | theorem | 2678 | propext, Classical.choice, Quot.sound |
| 546 | `Collatz.Level10.SurvivorTree16.Audit.joint_nondescent_below_26` | — | theorem | 2685 | propext, Classical.choice, Quot.sound |
| 547 | `Collatz.Level10.SurvivorTree16.Audit.level9_exceptions_descend_at_16` | — | theorem | 2693 | propext, Classical.choice, Quot.sound |
| 548 | `Collatz.Level10.SurvivorTree16.Audit.joint_cutoff_lower_witness` | — | theorem | 2700 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
