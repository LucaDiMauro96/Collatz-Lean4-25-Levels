# Level 17 release status (authoritative m6 snapshot)

## Outcome

**Mathematical source, kernel build, and axiom gates: PASS.**
**Requested whole-process RSS below 5 GB: FAIL, measured honestly.**
**Canonical installation: pending at this snapshot.**

The coordinator compiled

`Collatz/Level17_NonDescentRigidity/work/release/CollatzNonDescentRigidity.lean`

with SHA-256

`c2ba27ce6a868d3a80c8faf650a24637d5e85c6bed65b4420a5dbc05e8554bcc`.

The file has 95,671 bytes and 213 public declarations. The real Lean 4.33.1
invocation exited 0 in 8.50 seconds with zero errors/warnings. All 213 public
`#print axioms` reports are present, with no missing/unexpected reports and only
`propext`, `Classical.choice`, and `Quot.sound`. The source has sole
`import Mathlib`, `warningAsError true`, and none of the forbidden constructs.
These are coordinator build results; m6 did not invoke Lean or Lake.

m6 independently replayed the static/build-log/resource audit read-only. The
result is `checks/coordinator-release-audit.json`: its **only** failure is

```text
maximum RSS 7324958720 bytes is not below 5 GB (decimal)
```

Static source and certificate checks, build exit status, diagnostics, and axiom
checks all pass.

## Resource evidence

| Process | Maximum RSS | Wall time | Below 5 GB? | Below 5 GiB? |
|---|---:|---:|---:|---:|
| Only `import Mathlib` | 6,751,848 KiB = 6,913,892,352 bytes | 2.09 s | No | No |
| Final 213-declaration module | 7,153,280 KiB = 7,324,958,720 bytes | 8.50 s | No | No |

Thus the measured import baseline already violates the requested resource cap.
The final-minus-baseline difference is not a certificate-only peak-RSS
measurement and is not presented as one. The coordinator's evidence is under
`Collatz/Level17_NonDescentRigidity/checks/release/`; m6's report is
`checks/coordinator-release-audit.json`.

At this snapshot, the canonical destination

`Collatz/Level17_NonDescentRigidity/CollatzNonDescentRigidity.lean`

has not yet been installed, and no Level 17 root has been added to
`lakefile.toml`. The verified artifact is the `work/release/` file above. The
coordinator owns installation and any subsequent canonical-path rebuild; m6 has
not modified project sources, the lakefile, or sealed Levels 1–16.

## Compiled mathematical content

### Affine recursion and sharp correction

The final module proves the exact natural identity
`two_pow_mul_orbit_eq_three_pow_mul_add_correction`, the expanded odd-step sum
`cycleCorrection_eq_sum`, positivity precisely when the odd count is positive,
`cycleOdds_le`, the scaled/additive bounds, and the requested
`cycleCorrection_bound`. Equality uses the explicit `OddSuffix` condition in
`cycleCorrection_bound_eq_of_oddSuffix`; odd count alone is separately shown
not to characterize equality. The bound holds at `k=0` and `S=0`, with natural
subtraction handled only through proved rearrangements.

### Parity-word/residue rigidity

The compiled results include:

* `parity_word_fixes_residue_mod_pow2` and `parityWord_eq_iff_mod`, giving both
  directions of the word/mod-`2^k` equivalence;
* `non_descent_class_uniqueness` for two realizations of a prescribed word;
* `cycleOdds_and_cycleCorrection_eq_of_parityWord_eq` and
  `affine_data_eq_of_parityWord_eq` for shared affine data;
* `two_pow_dvd_three_pow_mul_add_correction` and the combined uniqueness/
  divisibility theorem.

The empty-word/modulus-one case is included in the induction.

### Non-descent, criterion, and strictness

`nonDescent_two_pow_mul_le` proves the unconditional non-strict natural lower
bound. `nonDescent_gap_mul_le` and `nonDescent_gap_mul_le_int` provide natural
and integer subtraction forms. The criterion
`exists_descent_of_two_mul_le_of_correction_lt` supplies a positive `j≤k` from
`2*3^S≤2^k` and `C<3^S*n`.

For `n>0`, `nonDescent_correction_ratio_le` is the valid rational conclusion.
`correction_ratio_lt_iff` identifies the strict form with strict endpoint
growth. Strict theorems require either explicit growth
(`correction_ratio_lt_of_orbit_lt`) or non-descent plus non-return
(`correction_ratio_lt_of_nonDescent_ne`). Equality is exactly a return in
`correction_ratio_eq_iff`, with periodicity proved separately.

The `k=0` strict literal is kernel-refuted by
`EdgeCases.strict_factored_rat_counterexample_k_zero`; the trivial-cycle
obstruction and zero-denominator/typed-division counterexamples are also
compiled. The positive-time universal strict assertion for every `n≥3`
non-descent prefix remains **OPEN** and is not asserted. No global Collatz,
no-global-cycle, or global-drift claim is present.

### Finite certificate and corrected extremal profile

The kernel certificate has exactly 16 ordinary-`decide` chunks, covering every
one of the 4093 inputs in `3≤n<4096` exactly once. Fifteen chunks contain 256
inputs and the last contains 253; none exceeds 256. A balanced logical union,
not a monolithic enumeration, proves finite coverage.

Compiled results include first descent for every input within
`12*Nat.size n`, exact earliest times 59 at 27 and 81 at 703/1407, maximum 81
and its complete maximizer classification, and the explicit refutation
`Finite.firstDescent_27_not_unique_maximum`. Therefore `firstDrop 27=59` is
true, while the requested unique-maximum clause is false. Extremal affine
identities, correction bounds, and fully evaluated numerical identities at
27/703/1407 are included.

m6's exact-Python spot audit checked 386 named prefixes for the affine
identity, additive/subtractive correction bounds, and positivity. Its
cross-check with D/G agrees on five final census rows and all 224 prefixes for
27/703/1407. See `checks/extremal-spot-check.log`,
`checks/extremal-prefixes.json`, and `checks/crosscheck-named.log`. G's full
independent audit is in `.ultramath/smy0fiec6/m8/AUDIT.md`; D's generated source
and census are in `.ultramath/smy0fiec6/m4/generated/`.

## Remaining actions

1. Treat the proof artifact as compiled and integration-ready, not as a
   sub-5GB artifact. Any accepted release must state this resource exception.
2. The coordinator may install the verified source at the canonical Level 17
   path and register the new root without touching sealed levels; rerun the
   direct canonical-path build and axiom/source audit afterward.
3. Preserve the OPEN positive-time strict literal and the REFUTED 27-maximum
   clause as distinct statuses. Do not replace either with a stronger claimed
   theorem.
