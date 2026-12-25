# Level 11 AdaptiveSieve — verification record

## Status

**Siege gate: `PROVED #17. The argument was checked by: lean, model.` The independent `compute` check also passed.**

**Standalone build: PASS. Lake builds: PASS. Independent computation: PASS. Source and axiom audits: PASS.**

Delivered source: `Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.lean`.

- Source length: 2928 lines; SHA-256 `24f6468391548f71e7ddc2cff2a6f407a9aeddae8fd667738fd64a142ddfcbdc`.
- Lean version: 4.33.1.
- Sole import: `Mathlib`; `warningAsError` enabled and never disabled.
- Direct full-module build and `.olean` production: PASS; see `checks/module-direct.log` and `.time`.
- `lake build Collatz`: PASS, 8719 jobs in 4.24 s after the full build.
- Full `lake build`: PASS, 8731 jobs in 1:46.27; maximum RSS 7,304,576 KB.
- Public declarations and real `#print axioms` coverage: **501/501**, regenerated against the delivered `.olean`.
- Private declarations: 0.
- Attached attributes: 8, all `simp`; no standalone attribute commands.
- Apostrophe declarations covered explicitly: `CollatzAdaptiveSieve.orbit_succ'` and `CollatzLevel11OddRuns.orbit_succ'`.
- Axioms observed: only `propext`, `Classical.choice`, `Quot.sound`.
- After stripping comments and strings, the fail-closed source audit found no `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, custom axiom, or kernel-skip setting.
- Audit-generator unit tests: 4/4 PASS.
- Independent Python audit: PASS, including direct parent lifts, affine/word correction checks, and an independent parity-word/binomial count.
- Ultramath swarm `smxyx5ov1`: solved, six accepted components; final source independently replayed by the coordinator.
- `checks/SHA256SUMS`: 83 verified artifacts; generator byte-idempotent. The existing checksum manifests for Levels 4–10 (seven manifests) also pass; Levels 1–3 have no such manifest.

## Required corrections and boundaries

1. The exact theorem is `TreeN24 = 559690`. The proposed strict $3\%$ inequality is false and Lean proves its negation. The failure margin is 5,637,352; a strict $4\%$ bound is true.
2. `TreeSurvives24` uses the requested final conjunct `Survives24 (x % 16777216)` definitionally.
3. The sharp unrestricted 24-step uniform ratio threshold is 3019, not 130. The optional staged prefix-restricted ratio bound is 130; the exact global cutoff after finite checks is 3.
4. Not every input below 3019 descends at exactly time 24: 27 is a kernel counterexample. The small base instead proves a per-input positive descent time at most 81.
5. Positive-start hypotheses are retained for bit balance. At zero the unqualified inequality is false.
6. `LinearBitWindowCollatzConjecture` is **proved false** at `n=27`: `two_mul_cycleOdds_27_ge` covers the finite prefix and the two-phase tail, yielding `not_linearBitWindowCollatzConjecture`. All conditional closures depending on that proposition have been removed. The definition remains only to state this negative result; valid carry and standard/accelerated equivalences are preserved.
7. The adversarial audit found that a survivor-only suffix table would be false at parent odd counts 8, 9, and 10. The delivered `suffixValue` therefore includes their exact values 1, 9, and 37 (and zero below 8); `parentFiberCount24_eq_suffixValue` is valid for every `r < 65536`, not only for surviving parents.

## Exact-count resource audit

The count proof first transports every parent fiber by an explicit inverse affine map modulo 256. It then evaluates six generic suffix counts and 256 separate parent-block subtotals, each containing only 256 possible 16-bit parents. No goal enumerates $2^{24}$ residues and no goal decides the complete filtered 65536-parent sum.

Two attempted global shortcuts were rejected during integration: a monolithic small-descent check (heartbeat failure, about 8.8 GB) and a global filtered-sum `decide` (killed after 158 seconds, about 11.5 GB). They are not present in the delivered source. The full build peaks at 7,304,576 KB.

## Commands and observed results

Run from the project root:

```bash
lean -o Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.olean \
  Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.lean
lake build Collatz
lake build
python3 Collatz/Level11_AdaptiveSieve/work/independent_checks.py
python3 Collatz/Level11_AdaptiveSieve/work/audit_release.py \
  Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.lean \
  --module Collatz.Level11_AdaptiveSieve.CollatzAdaptiveSieve \
  --out Collatz/Level11_AdaptiveSieve/checks/release
LEAN_PATH="$PWD:$LEAN_PATH" lean \
  Collatz/Level11_AdaptiveSieve/checks/release/Axioms.lean \
  > Collatz/Level11_AdaptiveSieve/checks/release/axioms.log 2>&1
python3 Collatz/Level11_AdaptiveSieve/work/audit_release.py \
  Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.lean \
  --module Collatz.Level11_AdaptiveSieve.CollatzAdaptiveSieve \
  --out Collatz/Level11_AdaptiveSieve/checks/release \
  --check-log Collatz/Level11_AdaptiveSieve/checks/release/axioms.log
(cd Collatz/Level11_AdaptiveSieve/work && python3 -m unittest -v test_audit_release.py)
(cd Collatz/Level11_AdaptiveSieve && sha256sum -c checks/SHA256SUMS)
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level11_AdaptiveSieve
```

| Check | Result | Record |
|---|---|---|
| Direct elaboration and `.olean` production | PASS, zero errors/warnings | `checks/module-direct.log`, `.time` |
| `lake build Collatz` | PASS, 8719 jobs | `checks/lake-collatz.log`, `.time` |
| Full `lake build` | PASS, 8731 jobs | `checks/lake-all.log`, `.time` |
| Public axiom audit | PASS, 501/501 standard-only | `checks/release/axioms.log` |
| Source policy | PASS | `checks/source-audit.log` |
| Attribute/apostrophe audit | PASS, 8 attributes, 2 apostrophes | `checks/release/source-summary.json` |
| Audit-generator tests | PASS, 4/4 | `checks/audit-unit-tests.log` |
| Independent arithmetic | PASS | `checks/independent-checks.log` |
| Coordinator replay of integrated source | PASS; fresh `.olean`, 501/501 reports | `checks/m4-replay-direct.*`, `checks/m4-release-axioms.log` |
| Siege gate | **PROVED #17**, checked by `lean`, `model`; `compute` also PASS | `checks/siege-gate.log`, `ledger.md` |

The structural repair requires no Lake configuration change. The axiom audit is run against the regenerated `.olean` with the project root prepended to `LEAN_PATH`; no Level 1–10 source is changed.

## Independent numerical audit

`work/independent_checks.py` uses exact Python integers and three layers: direct tracing of the 37×256 then 4127×256 lifts; affine and parity-word correction identities; and a parent histogram from $2^{16}$ parity prefixes combined with binomial suffix tails. It confirms 4127 parents, TreeN24=559690, the false $3\%$ claim, sharp threshold 3019, optional staged threshold 130, all 3016 small descents, and the Mersenne/adaptive checks. Maximum small descent time 81 occurs at both 703 and 1407.

This finite audit is not an unconditional convergence proof and is not a substitute for the Lean proofs.

## Complete real axiom table

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `CollatzAdaptiveSieve.acceleratedStep` | — | def | 23 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzAdaptiveSieve.orbit` | — | def | 27 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzAdaptiveSieve.cycleOdds` | — | def | 30 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzAdaptiveSieve.cycleCorrection` | — | def | 35 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzAdaptiveSieve.orbit_zero` | @[simp] | theorem | 42 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzAdaptiveSieve.orbit_succ` | — | theorem | 44 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzAdaptiveSieve.orbit_succ'` | — | theorem | 48 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzAdaptiveSieve.orbit_add` | — | theorem | 52 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzAdaptiveSieve.orbit_one` | @[simp] | theorem | 57 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzAdaptiveSieve.acceleratedStep_of_even` | — | theorem | 61 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzAdaptiveSieve.acceleratedStep_of_odd` | — | theorem | 65 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzAdaptiveSieve.two_mul_acceleratedStep_of_even` | — | theorem | 70 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzAdaptiveSieve.two_mul_acceleratedStep_of_odd` | — | theorem | 75 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzAdaptiveSieve.cycleOdds_zero` | @[simp] | theorem | 83 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzAdaptiveSieve.cycleOdds_succ` | — | theorem | 85 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzAdaptiveSieve.cycleCorrection_zero` | @[simp] | theorem | 89 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzAdaptiveSieve.cycleCorrection_succ` | — | theorem | 91 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzAdaptiveSieve.cycleOdds_add` | — | theorem | 98 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzAdaptiveSieve.cycleCorrection_add` | — | theorem | 110 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzAdaptiveSieve.affine_two_block` | — | theorem | 127 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzAdaptiveSieve.affine_identity` | — | theorem | 147 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzAdaptiveSieve.affine_identity_add` | — | theorem | 183 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzAdaptiveSieve.cycleOdds_le` | — | theorem | 192 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzAdaptiveSieve.acceleratedStep_modEq` | — | theorem | 200 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzAdaptiveSieve.orbit_modEq_full` | — | theorem | 222 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzAdaptiveSieve.orbit_modEq_of_le` | — | theorem | 234 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzAdaptiveSieve.orbit_parity_eq` | — | theorem | 241 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzAdaptiveSieve.cycleOdds_eq_of_modEq` | — | theorem | 248 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzAdaptiveSieve.cycleCorrection_eq_of_modEq` | — | theorem | 264 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzAdaptiveSieve.orbit_eq_add_of_affine` | — | theorem | 280 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzAdaptiveSieve.orbit_eq_residue_add` | — | theorem | 294 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzAdaptiveSieve.orbit8_fiber` | — | theorem | 310 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzAdaptiveSieve.orbit8_fiber_mod` | — | theorem | 330 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzAdaptiveSieve.orbit8_mod256_of_mod65536` | — | theorem | 341 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzAdaptiveSieve.orbit8_fiber_zmod` | — | theorem | 350 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzAdaptiveSieve.three_pow_sixty_four_zmod` | — | theorem | 359 | propext, Quot.sound |
| 37 | `CollatzAdaptiveSieve.orbit8_fiber_quotient_zmod` | — | theorem | 364 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzAdaptiveSieve.Survives8` | — | def | 386 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzAdaptiveSieve.Survives16` | — | def | 389 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzAdaptiveSieve.TreeSurvives16` | — | def | 392 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzAdaptiveSieve.treeSurvives16_implies_survives8` | — | theorem | 395 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzAdaptiveSieve.survives16_not_survives8_counterexample` | — | theorem | 399 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzAdaptiveSieve.survives8Decidable` | — | instance | 404 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzAdaptiveSieve.survives16Decidable` | — | instance | 407 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzAdaptiveSieve.treeSurvives16Decidable` | — | instance | 410 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzAdaptiveSieve.Survives24` | — | def | 418 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzAdaptiveSieve.TreeSurvives24` | — | def | 422 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzAdaptiveSieve.survives24Decidable` | — | instance | 425 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzAdaptiveSieve.treeSurvives24Decidable` | — | instance | 428 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzAdaptiveSieve.affine_identity_residue` | — | theorem | 434 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzAdaptiveSieve.orbit_fiber` | — | theorem | 445 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzAdaptiveSieve.cycleCorrection_add_two_pow_le` | — | theorem | 463 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzAdaptiveSieve.cycleCorrection24_sharp` | — | theorem | 508 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzAdaptiveSieve.descent_of_base` | — | theorem | 514 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzAdaptiveSieve.correctionRatioBound24` | — | theorem | 521 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzAdaptiveSieve.baseCertificate24` | — | theorem | 533 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzAdaptiveSieve.survives24_of_not_descent_3019` | — | theorem | 546 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzAdaptiveSieve.correctionRatioBound24_attained` | — | theorem | 570 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzAdaptiveSieve.uniform_base_cutoff24_cannot_be_3018` | — | theorem | 576 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzAdaptiveSieve.three_pow_fifteen_lt_two_pow_twenty_four` | — | theorem | 584 | propext |
| 61 | `CollatzAdaptiveSieve.treeSurvives24_mod_iff` | — | theorem | 589 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzAdaptiveSieve.cycleCorrection16_sharp` | — | theorem | 602 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzAdaptiveSieve.baseCertificate8` | — | theorem | 608 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzAdaptiveSieve.survives8_of_not_descent_130` | — | theorem | 614 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzAdaptiveSieve.baseCertificate16` | — | theorem | 635 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzAdaptiveSieve.survives16_of_not_descent_573` | — | theorem | 647 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzAdaptiveSieve.treeSurvives24_of_not_descent_3019` | — | theorem | 670 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_0` | — | theorem | 679 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_256` | — | theorem | 689 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_512` | — | theorem | 699 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_768` | — | theorem | 709 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_1024` | — | theorem | 719 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_1280` | — | theorem | 729 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_1536` | — | theorem | 739 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_1792` | — | theorem | 749 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_2048` | — | theorem | 759 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_2304` | — | theorem | 769 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_2560` | — | theorem | 779 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzAdaptiveSieve.smallCertificateAll24_chunk_2816` | — | theorem | 789 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzAdaptiveSieve.smallCertificateAll24` | — | theorem | 799 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzAdaptiveSieve.treeSurvives24_of_not_descent` | — | theorem | 878 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzAdaptiveSieve.counterexample_joint_2` | — | theorem | 887 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzAdaptiveSieve.count_eq_sum_fibers24` | — | theorem | 902 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzAdaptiveSieve.parentFiberCount24` | — | def | 953 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzAdaptiveSieve.TreeN24` | — | def | 957 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzAdaptiveSieve.treeN24_eq_sum_tree16_fibers` | — | theorem | 962 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzAdaptiveSieve.treeN24_not_below_three_percent_of_exact` | — | theorem | 978 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzAdaptiveSieve.treeN24_below_four_percent_of_exact` | — | theorem | 985 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzLevel11OddRuns.acceleratedStep` | — | def | 1007 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzLevel11OddRuns.orbit` | — | def | 1011 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzLevel11OddRuns.cycleOdds` | — | def | 1014 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzLevel11OddRuns.orbit_zero` | @[simp] | theorem | 1018 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzLevel11OddRuns.orbit_succ` | — | theorem | 1020 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzLevel11OddRuns.orbit_succ'` | — | theorem | 1024 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzLevel11OddRuns.orbit_one` | @[simp] | theorem | 1028 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzLevel11OddRuns.orbit_add` | — | theorem | 1031 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzLevel11OddRuns.cycleOdds_zero` | @[simp] | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzLevel11OddRuns.cycleOdds_succ_of_even` | — | theorem | 1038 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzLevel11OddRuns.cycleOdds_succ_of_odd` | — | theorem | 1042 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzLevel11OddRuns.acceleratedStep_of_even` | — | theorem | 1046 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzLevel11OddRuns.acceleratedStep_of_odd` | — | theorem | 1050 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzLevel11OddRuns.acceleratedStep_of_even_mod` | — | theorem | 1055 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzLevel11OddRuns.acceleratedStep_of_odd_mod` | — | theorem | 1059 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzLevel11OddRuns.two_mul_acceleratedStep_of_odd` | — | theorem | 1064 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzLevel11OddRuns.two_mul_acceleratedStep_of_odd_mod` | — | theorem | 1072 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzLevel11OddRuns.oddPrefix_data` | — | theorem | 1079 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzLevel11OddRuns.oddPrefix_closedForm` | — | theorem | 1128 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzLevel11OddRuns.two_pow_le_add_one_of_oddPrefix` | — | theorem | 1136 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzLevel11OddRuns.oddPrefix_le_size` | — | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzLevel11OddRuns.oddPrefix_lt_size_add_one` | — | theorem | 1155 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzLevel11OddRuns.even_of_maximalOddPrefix` | — | theorem | 1161 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzLevel11OddRuns.even_after_oddPrefix_of_eq_size` | — | theorem | 1174 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzLevel11OddRuns.exists_even_orbit_le_size` | — | theorem | 1188 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzLevel11OddRuns.not_all_first_size_add_one_odd` | — | theorem | 1199 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzLevel11OddRuns.oddPrefix_of_add_one_eq` | — | theorem | 1206 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzLevel11OddRuns.mersenne_oddPrefix` | — | theorem | 1238 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzLevel11OddRuns.size_two_pow_sub_one` | — | theorem | 1245 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzLevel11OddRuns.mersenne_attains_size_bound` | — | theorem | 1261 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzLevel11OddRuns.exists_maximalOddPrefix` | — | theorem | 1272 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzLevel11OddRuns.exists_maximalOddRun` | — | theorem | 1283 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzLevel11OddRuns.oddRun_le_size` | — | theorem | 1297 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzLevel11OddRuns.maximalOddRun_spec` | — | theorem | 1307 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzLevel11OddRuns.maximalOddPrefix_spec` | — | theorem | 1326 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzLevel11OddRuns.acceleratedStep_pos` | — | theorem | 1334 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzLevel11OddRuns.orbit_pos` | — | theorem | 1344 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzLevel11OddRuns.size_acceleratedStep_add_one_of_even_pos` | — | theorem | 1352 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzLevel11OddRuns.lt_acceleratedStep_of_odd` | — | theorem | 1368 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzLevel11OddRuns.size_acceleratedStep_bounds_of_odd_pos` | — | theorem | 1374 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzLevel11OddRuns.size_orbit_add_k_le` | — | theorem | 1391 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzLevel11OddRuns.size_orbit_lt_of_two_mul_odds_lt` | — | theorem | 1407 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzLevel11OddRuns.lt_of_size_lt` | — | theorem | 1414 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzLevel11OddRuns.adaptive_boundary_tests` | — | theorem | 1421 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzLevel11OddRuns.mersenne_boundary_tests` | — | theorem | 1425 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzLevel11OddRuns.zero_bitBalance_counterexample` | — | theorem | 1432 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzAdaptiveSieve.standardStep` | — | def | 1441 | Nessuno |
| 136 | `CollatzAdaptiveSieve.standardOrbit` | — | def | 1445 | Nessuno |
| 137 | `CollatzAdaptiveSieve.standardOrbit_zero` | @[simp] | theorem | 1447 | Nessuno |
| 138 | `CollatzAdaptiveSieve.standardOrbit_succ` | — | theorem | 1449 | propext, Quot.sound |
| 139 | `CollatzAdaptiveSieve.WindowedBitLengthDescent` | — | def | 1455 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzAdaptiveSieve.CarryOverflowNonPersistence` | — | def | 1460 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzAdaptiveSieve.AcceleratedCollatzConjecture` | — | def | 1465 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzAdaptiveSieve.StandardCollatzConjecture` | — | def | 1469 | Nessuno |
| 143 | `CollatzAdaptiveSieve.OrbitBitBalance` | — | def | 1474 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzAdaptiveSieve.LinearBitWindowCollatzConjecture` | — | def | 1480 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzAdaptiveSieve.size_lt_of_bitBalance` | — | theorem | 1487 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzAdaptiveSieve.carryOverflowNonPersistence_of_windowed` | — | theorem | 1495 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzAdaptiveSieve.lt_of_size_lt` | — | theorem | 1502 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzAdaptiveSieve.StrictNumericalDescent` | — | def | 1508 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzAdaptiveSieve.strictNumericalDescent_of_carry` | — | theorem | 1511 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzAdaptiveSieve.acceleratedStep_pos` | — | theorem | 1522 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzAdaptiveSieve.orbit_pos` | — | theorem | 1533 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzAdaptiveSieve.acceleratedCollatzConjecture_of_carry` | — | theorem | 1541 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzAdaptiveSieve.carryOverflowNonPersistence_of_acceleratedCollatz` | — | theorem | 1557 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzAdaptiveSieve.carryOverflowNonPersistence_iff_acceleratedCollatz` | — | theorem | 1571 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzAdaptiveSieve.exists_standardOrbit_eq_orbit` | — | theorem | 1577 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzAdaptiveSieve.StandardView` | — | def | 1599 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzAdaptiveSieve.exists_standardView` | — | theorem | 1604 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzAdaptiveSieve.exists_orbit_eq_one_of_standard` | — | theorem | 1629 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzAdaptiveSieve.acceleratedCollatz_iff_standardCollatz` | — | theorem | 1637 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzAdaptiveSieve.orbit_27_tail` | — | theorem | 1649 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzAdaptiveSieve.cycleOdds_27_tail` | — | theorem | 1664 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzAdaptiveSieve.two_mul_cycleOdds_27_ge` | — | theorem | 1681 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzAdaptiveSieve.not_linearBitWindowCollatzConjecture` | — | theorem | 1700 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzAdaptiveSieve.orbit_three_anchor` | — | theorem | 1708 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzAdaptiveSieve.orbit_one_two_anchor` | — | theorem | 1712 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzAdaptiveSieve.StatementAudit.acceleratedStep` | — | def | 1728 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzAdaptiveSieve.StatementAudit.orbit` | — | def | 1732 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzAdaptiveSieve.StatementAudit.cycleOdds` | — | def | 1735 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzAdaptiveSieve.StatementAudit.fixed24_small_descent_counterexample` | — | theorem | 1740 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzAdaptiveSieve.StatementAudit.not_fixed24_small_descent` | — | theorem | 1747 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzAdaptiveSieve.StatementAudit.zero_bit_balance_counterexample` | — | theorem | 1755 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzAdaptiveSieve.StatementAudit.zero_strict_descent_counterexample` | — | theorem | 1762 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzAdaptiveSieve.StatementAudit.size_lt_of_bit_balance` | — | theorem | 1769 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzAdaptiveSieve.StatementAudit.strict_odd_count_at_one_iff_even` | — | theorem | 1777 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzAdaptiveSieve.StatementAudit.three_percent_bound_is_false_for_count_559690` | — | theorem | 1788 | Nessuno |
| 176 | `CollatzAdaptiveSieve.StatementAudit.sharp_threshold_arithmetic` | — | theorem | 1793 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzAdaptiveSieve.StatementAudit.sharp_extremal_residue_profile` | — | theorem | 1801 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzAdaptiveSieve.oddRuns_step_eq` | — | theorem | 1813 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzAdaptiveSieve.oddRuns_orbit_eq` | — | theorem | 1817 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzAdaptiveSieve.oddRuns_cycleOdds_eq` | — | theorem | 1825 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzAdaptiveSieve.mersenne_oddPrefix` | — | theorem | 1839 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzAdaptiveSieve.size_two_pow_sub_one` | — | theorem | 1844 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzAdaptiveSieve.exists_even_orbit_le_size` | — | theorem | 1848 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzAdaptiveSieve.not_all_first_size_add_one_odd` | — | theorem | 1853 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzAdaptiveSieve.exists_maximalOddRun` | — | theorem | 1858 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzAdaptiveSieve.size_orbit_add_k_le` | — | theorem | 1864 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzAdaptiveSieve.size_orbit_lt_of_two_mul_odds_lt` | — | theorem | 1870 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzAdaptiveSieve.orbitBitBalance` | — | theorem | 1879 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzLevel11SmallDescent.acceleratedStep` | — | def | 1893 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzLevel11SmallDescent.orbit` | — | def | 1897 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzLevel11SmallDescent.cycleOdds` | — | def | 1902 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzLevel11SmallDescent.descentFrom` | — | def | 1909 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzLevel11SmallDescent.descentFrom_sound` | — | theorem | 1917 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzLevel11SmallDescent.smallDescentWitness` | — | def | 1938 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_0` | — | theorem | 1942 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_256` | — | theorem | 1947 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_512` | — | theorem | 1952 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_768` | — | theorem | 1957 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_1024` | — | theorem | 1962 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_1280` | — | theorem | 1967 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_1536` | — | theorem | 1972 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_1792` | — | theorem | 1977 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_2048` | — | theorem | 1982 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_2304` | — | theorem | 1987 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_2560` | — | theorem | 1992 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzLevel11SmallDescent.small_descent_certificate_chunk_2816` | — | theorem | 1997 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzLevel11SmallDescent.small_descent_certificate` | — | theorem | 2002 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzLevel11SmallDescent.small_descent` | — | theorem | 2077 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzAdaptiveSieve.smallDescent_step_eq` | — | theorem | 2093 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzAdaptiveSieve.smallDescent_orbit_eq` | — | theorem | 2097 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzAdaptiveSieve.small_value_descent` | — | theorem | 2106 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzAdaptiveSieve.ParityAudit.count_eq_count_of_inverse_maps` | — | theorem | 2121 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzAdaptiveSieve.ParityAudit.complement256` | — | def | 2147 | Nessuno |
| 214 | `CollatzAdaptiveSieve.ParityAudit.affineForward256` | — | def | 2150 | Nessuno |
| 215 | `CollatzAdaptiveSieve.ParityAudit.affineBackward256` | — | def | 2153 | Nessuno |
| 216 | `CollatzAdaptiveSieve.ParityAudit.complement256_spec` | — | theorem | 2156 | propext, Quot.sound |
| 217 | `CollatzAdaptiveSieve.ParityAudit.affineBackward_forward` | — | theorem | 2169 | propext, Quot.sound |
| 218 | `CollatzAdaptiveSieve.ParityAudit.affineForward_backward` | — | theorem | 2187 | propext, Quot.sound |
| 219 | `CollatzAdaptiveSieve.ParityAudit.three_pow_inverse_modEq` | — | theorem | 2210 | propext, Quot.sound |
| 220 | `CollatzAdaptiveSieve.ParityAudit.count_three_pow_affine` | — | theorem | 2220 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzAdaptiveSieve.parentFiberCount24_eq_suffix_count` | — | theorem | 2247 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzAdaptiveSieve.suffix_count_11` | — | theorem | 2272 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzAdaptiveSieve.suffix_count_12` | — | theorem | 2274 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzAdaptiveSieve.suffix_count_13` | — | theorem | 2276 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzAdaptiveSieve.suffix_count_14` | — | theorem | 2278 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzAdaptiveSieve.suffix_count_15` | — | theorem | 2280 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzAdaptiveSieve.suffix_count_16` | — | theorem | 2282 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzAdaptiveSieve.suffixValue` | — | def | 2293 | Nessuno |
| 229 | `CollatzAdaptiveSieve.parentFiberCount24_eq_suffixValue` | — | theorem | 2299 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzAdaptiveSieve.fastProfile` | — | def | 2313 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzAdaptiveSieve.fastProfile_eq` | — | theorem | 2320 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzAdaptiveSieve.fastCycleOdds` | — | def | 2328 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzAdaptiveSieve.fastCycleOdds_eq` | — | theorem | 2330 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzAdaptiveSieve.fastTreeSurvives16` | — | def | 2334 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzAdaptiveSieve.fastTreeSurvives16Decidable` | — | instance | 2337 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzAdaptiveSieve.weightedParent` | — | def | 2342 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzAdaptiveSieve.weightedParent_eq` | — | theorem | 2345 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzAdaptiveSieve.sum_range_mul` | — | theorem | 2352 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzAdaptiveSieve.parentChunkTotal` | — | def | 2364 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzAdaptiveSieve.treeN24_eq_parentChunkTotals` | — | theorem | 2368 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzAdaptiveSieve.parentChunkTotal_0` | — | theorem | 2392 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzAdaptiveSieve.parentChunkTotal_1` | — | theorem | 2394 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzAdaptiveSieve.parentChunkTotal_2` | — | theorem | 2396 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzAdaptiveSieve.parentChunkTotal_3` | — | theorem | 2398 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzAdaptiveSieve.parentChunkTotal_4` | — | theorem | 2400 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzAdaptiveSieve.parentChunkTotal_5` | — | theorem | 2402 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzAdaptiveSieve.parentChunkTotal_6` | — | theorem | 2404 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzAdaptiveSieve.parentChunkTotal_7` | — | theorem | 2406 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzAdaptiveSieve.parentChunkTotal_8` | — | theorem | 2408 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzAdaptiveSieve.parentChunkTotal_9` | — | theorem | 2410 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzAdaptiveSieve.parentChunkTotal_10` | — | theorem | 2412 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzAdaptiveSieve.parentChunkTotal_11` | — | theorem | 2414 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzAdaptiveSieve.parentChunkTotal_12` | — | theorem | 2416 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzAdaptiveSieve.parentChunkTotal_13` | — | theorem | 2418 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzAdaptiveSieve.parentChunkTotal_14` | — | theorem | 2420 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzAdaptiveSieve.parentChunkTotal_15` | — | theorem | 2422 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzAdaptiveSieve.parentChunkTotal_16` | — | theorem | 2424 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzAdaptiveSieve.parentChunkTotal_17` | — | theorem | 2426 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzAdaptiveSieve.parentChunkTotal_18` | — | theorem | 2428 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzAdaptiveSieve.parentChunkTotal_19` | — | theorem | 2430 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzAdaptiveSieve.parentChunkTotal_20` | — | theorem | 2432 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzAdaptiveSieve.parentChunkTotal_21` | — | theorem | 2434 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzAdaptiveSieve.parentChunkTotal_22` | — | theorem | 2436 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzAdaptiveSieve.parentChunkTotal_23` | — | theorem | 2438 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzAdaptiveSieve.parentChunkTotal_24` | — | theorem | 2440 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzAdaptiveSieve.parentChunkTotal_25` | — | theorem | 2442 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzAdaptiveSieve.parentChunkTotal_26` | — | theorem | 2444 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzAdaptiveSieve.parentChunkTotal_27` | — | theorem | 2446 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzAdaptiveSieve.parentChunkTotal_28` | — | theorem | 2448 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzAdaptiveSieve.parentChunkTotal_29` | — | theorem | 2450 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzAdaptiveSieve.parentChunkTotal_30` | — | theorem | 2452 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzAdaptiveSieve.parentChunkTotal_31` | — | theorem | 2454 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzAdaptiveSieve.parentChunkTotal_32` | — | theorem | 2456 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzAdaptiveSieve.parentChunkTotal_33` | — | theorem | 2458 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzAdaptiveSieve.parentChunkTotal_34` | — | theorem | 2460 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzAdaptiveSieve.parentChunkTotal_35` | — | theorem | 2462 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzAdaptiveSieve.parentChunkTotal_36` | — | theorem | 2464 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzAdaptiveSieve.parentChunkTotal_37` | — | theorem | 2466 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzAdaptiveSieve.parentChunkTotal_38` | — | theorem | 2468 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzAdaptiveSieve.parentChunkTotal_39` | — | theorem | 2470 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzAdaptiveSieve.parentChunkTotal_40` | — | theorem | 2472 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzAdaptiveSieve.parentChunkTotal_41` | — | theorem | 2474 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzAdaptiveSieve.parentChunkTotal_42` | — | theorem | 2476 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzAdaptiveSieve.parentChunkTotal_43` | — | theorem | 2478 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzAdaptiveSieve.parentChunkTotal_44` | — | theorem | 2480 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzAdaptiveSieve.parentChunkTotal_45` | — | theorem | 2482 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzAdaptiveSieve.parentChunkTotal_46` | — | theorem | 2484 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzAdaptiveSieve.parentChunkTotal_47` | — | theorem | 2486 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzAdaptiveSieve.parentChunkTotal_48` | — | theorem | 2488 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzAdaptiveSieve.parentChunkTotal_49` | — | theorem | 2490 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzAdaptiveSieve.parentChunkTotal_50` | — | theorem | 2492 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzAdaptiveSieve.parentChunkTotal_51` | — | theorem | 2494 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzAdaptiveSieve.parentChunkTotal_52` | — | theorem | 2496 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzAdaptiveSieve.parentChunkTotal_53` | — | theorem | 2498 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzAdaptiveSieve.parentChunkTotal_54` | — | theorem | 2500 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzAdaptiveSieve.parentChunkTotal_55` | — | theorem | 2502 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzAdaptiveSieve.parentChunkTotal_56` | — | theorem | 2504 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzAdaptiveSieve.parentChunkTotal_57` | — | theorem | 2506 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzAdaptiveSieve.parentChunkTotal_58` | — | theorem | 2508 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzAdaptiveSieve.parentChunkTotal_59` | — | theorem | 2510 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzAdaptiveSieve.parentChunkTotal_60` | — | theorem | 2512 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzAdaptiveSieve.parentChunkTotal_61` | — | theorem | 2514 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzAdaptiveSieve.parentChunkTotal_62` | — | theorem | 2516 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzAdaptiveSieve.parentChunkTotal_63` | — | theorem | 2518 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzAdaptiveSieve.parentChunkTotal_64` | — | theorem | 2520 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzAdaptiveSieve.parentChunkTotal_65` | — | theorem | 2522 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzAdaptiveSieve.parentChunkTotal_66` | — | theorem | 2524 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzAdaptiveSieve.parentChunkTotal_67` | — | theorem | 2526 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzAdaptiveSieve.parentChunkTotal_68` | — | theorem | 2528 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzAdaptiveSieve.parentChunkTotal_69` | — | theorem | 2530 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzAdaptiveSieve.parentChunkTotal_70` | — | theorem | 2532 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzAdaptiveSieve.parentChunkTotal_71` | — | theorem | 2534 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzAdaptiveSieve.parentChunkTotal_72` | — | theorem | 2536 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzAdaptiveSieve.parentChunkTotal_73` | — | theorem | 2538 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzAdaptiveSieve.parentChunkTotal_74` | — | theorem | 2540 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzAdaptiveSieve.parentChunkTotal_75` | — | theorem | 2542 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzAdaptiveSieve.parentChunkTotal_76` | — | theorem | 2544 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzAdaptiveSieve.parentChunkTotal_77` | — | theorem | 2546 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzAdaptiveSieve.parentChunkTotal_78` | — | theorem | 2548 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzAdaptiveSieve.parentChunkTotal_79` | — | theorem | 2550 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzAdaptiveSieve.parentChunkTotal_80` | — | theorem | 2552 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzAdaptiveSieve.parentChunkTotal_81` | — | theorem | 2554 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzAdaptiveSieve.parentChunkTotal_82` | — | theorem | 2556 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzAdaptiveSieve.parentChunkTotal_83` | — | theorem | 2558 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzAdaptiveSieve.parentChunkTotal_84` | — | theorem | 2560 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzAdaptiveSieve.parentChunkTotal_85` | — | theorem | 2562 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzAdaptiveSieve.parentChunkTotal_86` | — | theorem | 2564 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzAdaptiveSieve.parentChunkTotal_87` | — | theorem | 2566 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzAdaptiveSieve.parentChunkTotal_88` | — | theorem | 2568 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzAdaptiveSieve.parentChunkTotal_89` | — | theorem | 2570 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzAdaptiveSieve.parentChunkTotal_90` | — | theorem | 2572 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzAdaptiveSieve.parentChunkTotal_91` | — | theorem | 2574 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzAdaptiveSieve.parentChunkTotal_92` | — | theorem | 2576 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzAdaptiveSieve.parentChunkTotal_93` | — | theorem | 2578 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzAdaptiveSieve.parentChunkTotal_94` | — | theorem | 2580 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzAdaptiveSieve.parentChunkTotal_95` | — | theorem | 2582 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzAdaptiveSieve.parentChunkTotal_96` | — | theorem | 2584 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzAdaptiveSieve.parentChunkTotal_97` | — | theorem | 2586 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzAdaptiveSieve.parentChunkTotal_98` | — | theorem | 2588 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzAdaptiveSieve.parentChunkTotal_99` | — | theorem | 2590 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzAdaptiveSieve.parentChunkTotal_100` | — | theorem | 2592 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzAdaptiveSieve.parentChunkTotal_101` | — | theorem | 2594 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzAdaptiveSieve.parentChunkTotal_102` | — | theorem | 2596 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzAdaptiveSieve.parentChunkTotal_103` | — | theorem | 2598 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzAdaptiveSieve.parentChunkTotal_104` | — | theorem | 2600 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzAdaptiveSieve.parentChunkTotal_105` | — | theorem | 2602 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzAdaptiveSieve.parentChunkTotal_106` | — | theorem | 2604 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzAdaptiveSieve.parentChunkTotal_107` | — | theorem | 2606 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzAdaptiveSieve.parentChunkTotal_108` | — | theorem | 2608 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzAdaptiveSieve.parentChunkTotal_109` | — | theorem | 2610 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzAdaptiveSieve.parentChunkTotal_110` | — | theorem | 2612 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzAdaptiveSieve.parentChunkTotal_111` | — | theorem | 2614 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzAdaptiveSieve.parentChunkTotal_112` | — | theorem | 2616 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzAdaptiveSieve.parentChunkTotal_113` | — | theorem | 2618 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzAdaptiveSieve.parentChunkTotal_114` | — | theorem | 2620 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzAdaptiveSieve.parentChunkTotal_115` | — | theorem | 2622 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzAdaptiveSieve.parentChunkTotal_116` | — | theorem | 2624 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzAdaptiveSieve.parentChunkTotal_117` | — | theorem | 2626 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzAdaptiveSieve.parentChunkTotal_118` | — | theorem | 2628 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzAdaptiveSieve.parentChunkTotal_119` | — | theorem | 2630 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzAdaptiveSieve.parentChunkTotal_120` | — | theorem | 2632 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzAdaptiveSieve.parentChunkTotal_121` | — | theorem | 2634 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzAdaptiveSieve.parentChunkTotal_122` | — | theorem | 2636 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzAdaptiveSieve.parentChunkTotal_123` | — | theorem | 2638 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzAdaptiveSieve.parentChunkTotal_124` | — | theorem | 2640 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzAdaptiveSieve.parentChunkTotal_125` | — | theorem | 2642 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzAdaptiveSieve.parentChunkTotal_126` | — | theorem | 2644 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzAdaptiveSieve.parentChunkTotal_127` | — | theorem | 2646 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzAdaptiveSieve.parentChunkTotal_128` | — | theorem | 2648 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzAdaptiveSieve.parentChunkTotal_129` | — | theorem | 2650 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzAdaptiveSieve.parentChunkTotal_130` | — | theorem | 2652 | propext, Classical.choice, Quot.sound |
| 372 | `CollatzAdaptiveSieve.parentChunkTotal_131` | — | theorem | 2654 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzAdaptiveSieve.parentChunkTotal_132` | — | theorem | 2656 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzAdaptiveSieve.parentChunkTotal_133` | — | theorem | 2658 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzAdaptiveSieve.parentChunkTotal_134` | — | theorem | 2660 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzAdaptiveSieve.parentChunkTotal_135` | — | theorem | 2662 | propext, Classical.choice, Quot.sound |
| 377 | `CollatzAdaptiveSieve.parentChunkTotal_136` | — | theorem | 2664 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzAdaptiveSieve.parentChunkTotal_137` | — | theorem | 2666 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzAdaptiveSieve.parentChunkTotal_138` | — | theorem | 2668 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzAdaptiveSieve.parentChunkTotal_139` | — | theorem | 2670 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzAdaptiveSieve.parentChunkTotal_140` | — | theorem | 2672 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzAdaptiveSieve.parentChunkTotal_141` | — | theorem | 2674 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzAdaptiveSieve.parentChunkTotal_142` | — | theorem | 2676 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzAdaptiveSieve.parentChunkTotal_143` | — | theorem | 2678 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzAdaptiveSieve.parentChunkTotal_144` | — | theorem | 2680 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzAdaptiveSieve.parentChunkTotal_145` | — | theorem | 2682 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzAdaptiveSieve.parentChunkTotal_146` | — | theorem | 2684 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzAdaptiveSieve.parentChunkTotal_147` | — | theorem | 2686 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzAdaptiveSieve.parentChunkTotal_148` | — | theorem | 2688 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzAdaptiveSieve.parentChunkTotal_149` | — | theorem | 2690 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzAdaptiveSieve.parentChunkTotal_150` | — | theorem | 2692 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzAdaptiveSieve.parentChunkTotal_151` | — | theorem | 2694 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzAdaptiveSieve.parentChunkTotal_152` | — | theorem | 2696 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzAdaptiveSieve.parentChunkTotal_153` | — | theorem | 2698 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzAdaptiveSieve.parentChunkTotal_154` | — | theorem | 2700 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzAdaptiveSieve.parentChunkTotal_155` | — | theorem | 2702 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzAdaptiveSieve.parentChunkTotal_156` | — | theorem | 2704 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzAdaptiveSieve.parentChunkTotal_157` | — | theorem | 2706 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzAdaptiveSieve.parentChunkTotal_158` | — | theorem | 2708 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzAdaptiveSieve.parentChunkTotal_159` | — | theorem | 2710 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzAdaptiveSieve.parentChunkTotal_160` | — | theorem | 2712 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzAdaptiveSieve.parentChunkTotal_161` | — | theorem | 2714 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzAdaptiveSieve.parentChunkTotal_162` | — | theorem | 2716 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzAdaptiveSieve.parentChunkTotal_163` | — | theorem | 2718 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzAdaptiveSieve.parentChunkTotal_164` | — | theorem | 2720 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzAdaptiveSieve.parentChunkTotal_165` | — | theorem | 2722 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzAdaptiveSieve.parentChunkTotal_166` | — | theorem | 2724 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzAdaptiveSieve.parentChunkTotal_167` | — | theorem | 2726 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzAdaptiveSieve.parentChunkTotal_168` | — | theorem | 2728 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzAdaptiveSieve.parentChunkTotal_169` | — | theorem | 2730 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzAdaptiveSieve.parentChunkTotal_170` | — | theorem | 2732 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzAdaptiveSieve.parentChunkTotal_171` | — | theorem | 2734 | propext, Classical.choice, Quot.sound |
| 413 | `CollatzAdaptiveSieve.parentChunkTotal_172` | — | theorem | 2736 | propext, Classical.choice, Quot.sound |
| 414 | `CollatzAdaptiveSieve.parentChunkTotal_173` | — | theorem | 2738 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzAdaptiveSieve.parentChunkTotal_174` | — | theorem | 2740 | propext, Classical.choice, Quot.sound |
| 416 | `CollatzAdaptiveSieve.parentChunkTotal_175` | — | theorem | 2742 | propext, Classical.choice, Quot.sound |
| 417 | `CollatzAdaptiveSieve.parentChunkTotal_176` | — | theorem | 2744 | propext, Classical.choice, Quot.sound |
| 418 | `CollatzAdaptiveSieve.parentChunkTotal_177` | — | theorem | 2746 | propext, Classical.choice, Quot.sound |
| 419 | `CollatzAdaptiveSieve.parentChunkTotal_178` | — | theorem | 2748 | propext, Classical.choice, Quot.sound |
| 420 | `CollatzAdaptiveSieve.parentChunkTotal_179` | — | theorem | 2750 | propext, Classical.choice, Quot.sound |
| 421 | `CollatzAdaptiveSieve.parentChunkTotal_180` | — | theorem | 2752 | propext, Classical.choice, Quot.sound |
| 422 | `CollatzAdaptiveSieve.parentChunkTotal_181` | — | theorem | 2754 | propext, Classical.choice, Quot.sound |
| 423 | `CollatzAdaptiveSieve.parentChunkTotal_182` | — | theorem | 2756 | propext, Classical.choice, Quot.sound |
| 424 | `CollatzAdaptiveSieve.parentChunkTotal_183` | — | theorem | 2758 | propext, Classical.choice, Quot.sound |
| 425 | `CollatzAdaptiveSieve.parentChunkTotal_184` | — | theorem | 2760 | propext, Classical.choice, Quot.sound |
| 426 | `CollatzAdaptiveSieve.parentChunkTotal_185` | — | theorem | 2762 | propext, Classical.choice, Quot.sound |
| 427 | `CollatzAdaptiveSieve.parentChunkTotal_186` | — | theorem | 2764 | propext, Classical.choice, Quot.sound |
| 428 | `CollatzAdaptiveSieve.parentChunkTotal_187` | — | theorem | 2766 | propext, Classical.choice, Quot.sound |
| 429 | `CollatzAdaptiveSieve.parentChunkTotal_188` | — | theorem | 2768 | propext, Classical.choice, Quot.sound |
| 430 | `CollatzAdaptiveSieve.parentChunkTotal_189` | — | theorem | 2770 | propext, Classical.choice, Quot.sound |
| 431 | `CollatzAdaptiveSieve.parentChunkTotal_190` | — | theorem | 2772 | propext, Classical.choice, Quot.sound |
| 432 | `CollatzAdaptiveSieve.parentChunkTotal_191` | — | theorem | 2774 | propext, Classical.choice, Quot.sound |
| 433 | `CollatzAdaptiveSieve.parentChunkTotal_192` | — | theorem | 2776 | propext, Classical.choice, Quot.sound |
| 434 | `CollatzAdaptiveSieve.parentChunkTotal_193` | — | theorem | 2778 | propext, Classical.choice, Quot.sound |
| 435 | `CollatzAdaptiveSieve.parentChunkTotal_194` | — | theorem | 2780 | propext, Classical.choice, Quot.sound |
| 436 | `CollatzAdaptiveSieve.parentChunkTotal_195` | — | theorem | 2782 | propext, Classical.choice, Quot.sound |
| 437 | `CollatzAdaptiveSieve.parentChunkTotal_196` | — | theorem | 2784 | propext, Classical.choice, Quot.sound |
| 438 | `CollatzAdaptiveSieve.parentChunkTotal_197` | — | theorem | 2786 | propext, Classical.choice, Quot.sound |
| 439 | `CollatzAdaptiveSieve.parentChunkTotal_198` | — | theorem | 2788 | propext, Classical.choice, Quot.sound |
| 440 | `CollatzAdaptiveSieve.parentChunkTotal_199` | — | theorem | 2790 | propext, Classical.choice, Quot.sound |
| 441 | `CollatzAdaptiveSieve.parentChunkTotal_200` | — | theorem | 2792 | propext, Classical.choice, Quot.sound |
| 442 | `CollatzAdaptiveSieve.parentChunkTotal_201` | — | theorem | 2794 | propext, Classical.choice, Quot.sound |
| 443 | `CollatzAdaptiveSieve.parentChunkTotal_202` | — | theorem | 2796 | propext, Classical.choice, Quot.sound |
| 444 | `CollatzAdaptiveSieve.parentChunkTotal_203` | — | theorem | 2798 | propext, Classical.choice, Quot.sound |
| 445 | `CollatzAdaptiveSieve.parentChunkTotal_204` | — | theorem | 2800 | propext, Classical.choice, Quot.sound |
| 446 | `CollatzAdaptiveSieve.parentChunkTotal_205` | — | theorem | 2802 | propext, Classical.choice, Quot.sound |
| 447 | `CollatzAdaptiveSieve.parentChunkTotal_206` | — | theorem | 2804 | propext, Classical.choice, Quot.sound |
| 448 | `CollatzAdaptiveSieve.parentChunkTotal_207` | — | theorem | 2806 | propext, Classical.choice, Quot.sound |
| 449 | `CollatzAdaptiveSieve.parentChunkTotal_208` | — | theorem | 2808 | propext, Classical.choice, Quot.sound |
| 450 | `CollatzAdaptiveSieve.parentChunkTotal_209` | — | theorem | 2810 | propext, Classical.choice, Quot.sound |
| 451 | `CollatzAdaptiveSieve.parentChunkTotal_210` | — | theorem | 2812 | propext, Classical.choice, Quot.sound |
| 452 | `CollatzAdaptiveSieve.parentChunkTotal_211` | — | theorem | 2814 | propext, Classical.choice, Quot.sound |
| 453 | `CollatzAdaptiveSieve.parentChunkTotal_212` | — | theorem | 2816 | propext, Classical.choice, Quot.sound |
| 454 | `CollatzAdaptiveSieve.parentChunkTotal_213` | — | theorem | 2818 | propext, Classical.choice, Quot.sound |
| 455 | `CollatzAdaptiveSieve.parentChunkTotal_214` | — | theorem | 2820 | propext, Classical.choice, Quot.sound |
| 456 | `CollatzAdaptiveSieve.parentChunkTotal_215` | — | theorem | 2822 | propext, Classical.choice, Quot.sound |
| 457 | `CollatzAdaptiveSieve.parentChunkTotal_216` | — | theorem | 2824 | propext, Classical.choice, Quot.sound |
| 458 | `CollatzAdaptiveSieve.parentChunkTotal_217` | — | theorem | 2826 | propext, Classical.choice, Quot.sound |
| 459 | `CollatzAdaptiveSieve.parentChunkTotal_218` | — | theorem | 2828 | propext, Classical.choice, Quot.sound |
| 460 | `CollatzAdaptiveSieve.parentChunkTotal_219` | — | theorem | 2830 | propext, Classical.choice, Quot.sound |
| 461 | `CollatzAdaptiveSieve.parentChunkTotal_220` | — | theorem | 2832 | propext, Classical.choice, Quot.sound |
| 462 | `CollatzAdaptiveSieve.parentChunkTotal_221` | — | theorem | 2834 | propext, Classical.choice, Quot.sound |
| 463 | `CollatzAdaptiveSieve.parentChunkTotal_222` | — | theorem | 2836 | propext, Classical.choice, Quot.sound |
| 464 | `CollatzAdaptiveSieve.parentChunkTotal_223` | — | theorem | 2838 | propext, Classical.choice, Quot.sound |
| 465 | `CollatzAdaptiveSieve.parentChunkTotal_224` | — | theorem | 2840 | propext, Classical.choice, Quot.sound |
| 466 | `CollatzAdaptiveSieve.parentChunkTotal_225` | — | theorem | 2842 | propext, Classical.choice, Quot.sound |
| 467 | `CollatzAdaptiveSieve.parentChunkTotal_226` | — | theorem | 2844 | propext, Classical.choice, Quot.sound |
| 468 | `CollatzAdaptiveSieve.parentChunkTotal_227` | — | theorem | 2846 | propext, Classical.choice, Quot.sound |
| 469 | `CollatzAdaptiveSieve.parentChunkTotal_228` | — | theorem | 2848 | propext, Classical.choice, Quot.sound |
| 470 | `CollatzAdaptiveSieve.parentChunkTotal_229` | — | theorem | 2850 | propext, Classical.choice, Quot.sound |
| 471 | `CollatzAdaptiveSieve.parentChunkTotal_230` | — | theorem | 2852 | propext, Classical.choice, Quot.sound |
| 472 | `CollatzAdaptiveSieve.parentChunkTotal_231` | — | theorem | 2854 | propext, Classical.choice, Quot.sound |
| 473 | `CollatzAdaptiveSieve.parentChunkTotal_232` | — | theorem | 2856 | propext, Classical.choice, Quot.sound |
| 474 | `CollatzAdaptiveSieve.parentChunkTotal_233` | — | theorem | 2858 | propext, Classical.choice, Quot.sound |
| 475 | `CollatzAdaptiveSieve.parentChunkTotal_234` | — | theorem | 2860 | propext, Classical.choice, Quot.sound |
| 476 | `CollatzAdaptiveSieve.parentChunkTotal_235` | — | theorem | 2862 | propext, Classical.choice, Quot.sound |
| 477 | `CollatzAdaptiveSieve.parentChunkTotal_236` | — | theorem | 2864 | propext, Classical.choice, Quot.sound |
| 478 | `CollatzAdaptiveSieve.parentChunkTotal_237` | — | theorem | 2866 | propext, Classical.choice, Quot.sound |
| 479 | `CollatzAdaptiveSieve.parentChunkTotal_238` | — | theorem | 2868 | propext, Classical.choice, Quot.sound |
| 480 | `CollatzAdaptiveSieve.parentChunkTotal_239` | — | theorem | 2870 | propext, Classical.choice, Quot.sound |
| 481 | `CollatzAdaptiveSieve.parentChunkTotal_240` | — | theorem | 2872 | propext, Classical.choice, Quot.sound |
| 482 | `CollatzAdaptiveSieve.parentChunkTotal_241` | — | theorem | 2874 | propext, Classical.choice, Quot.sound |
| 483 | `CollatzAdaptiveSieve.parentChunkTotal_242` | — | theorem | 2876 | propext, Classical.choice, Quot.sound |
| 484 | `CollatzAdaptiveSieve.parentChunkTotal_243` | — | theorem | 2878 | propext, Classical.choice, Quot.sound |
| 485 | `CollatzAdaptiveSieve.parentChunkTotal_244` | — | theorem | 2880 | propext, Classical.choice, Quot.sound |
| 486 | `CollatzAdaptiveSieve.parentChunkTotal_245` | — | theorem | 2882 | propext, Classical.choice, Quot.sound |
| 487 | `CollatzAdaptiveSieve.parentChunkTotal_246` | — | theorem | 2884 | propext, Classical.choice, Quot.sound |
| 488 | `CollatzAdaptiveSieve.parentChunkTotal_247` | — | theorem | 2886 | propext, Classical.choice, Quot.sound |
| 489 | `CollatzAdaptiveSieve.parentChunkTotal_248` | — | theorem | 2888 | propext, Classical.choice, Quot.sound |
| 490 | `CollatzAdaptiveSieve.parentChunkTotal_249` | — | theorem | 2890 | propext, Classical.choice, Quot.sound |
| 491 | `CollatzAdaptiveSieve.parentChunkTotal_250` | — | theorem | 2892 | propext, Classical.choice, Quot.sound |
| 492 | `CollatzAdaptiveSieve.parentChunkTotal_251` | — | theorem | 2894 | propext, Classical.choice, Quot.sound |
| 493 | `CollatzAdaptiveSieve.parentChunkTotal_252` | — | theorem | 2896 | propext, Classical.choice, Quot.sound |
| 494 | `CollatzAdaptiveSieve.parentChunkTotal_253` | — | theorem | 2898 | propext, Classical.choice, Quot.sound |
| 495 | `CollatzAdaptiveSieve.parentChunkTotal_254` | — | theorem | 2900 | propext, Classical.choice, Quot.sound |
| 496 | `CollatzAdaptiveSieve.parentChunkTotal_255` | — | theorem | 2902 | propext, Classical.choice, Quot.sound |
| 497 | `CollatzAdaptiveSieve.parentChunkTotals_sum` | — | theorem | 2905 | propext, Classical.choice, Quot.sound |
| 498 | `CollatzAdaptiveSieve.treeN24_exact` | — | theorem | 2909 | propext, Classical.choice, Quot.sound |
| 499 | `CollatzAdaptiveSieve.treeN24_not_below_three_percent` | — | theorem | 2913 | propext, Classical.choice, Quot.sound |
| 500 | `CollatzAdaptiveSieve.treeN24_three_percent_margin` | — | theorem | 2919 | propext, Classical.choice, Quot.sound |
| 501 | `CollatzAdaptiveSieve.treeN24_below_four_percent` | — | theorem | 2924 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
