# Reading check of entry 6 (`terras_density`)

Kind: `model` — the coordinator did not write the submitted proof.

Read the clean statement and proof in `6-proof.md`, then compared every step
with `work/components/Density.lean` and the integrated declaration.

- The quantifier is `∀ k ≤ N`, including `k=0`; at `k=0` it is tautological.
  Only `n ≥ 2` is included, so positivity and the `7/4` estimate have their
  required hypotheses.
- Even and odd cases are both handled. At odd `x ≥ 2`,
  `(3x+1)/2 ≤ 7x/4`; at even `x`, the cast of natural division is exact.
- No-descent is restricted before each induction step, giving `x ≥ 2` for the
  next step. The logarithm comparison uses positive inputs throughout.
- The constant is correct: `7^11=1,977,326,743 < 2,147,483,648=2^31`.
  Negating the logarithmic bound when the average is `≤11/20` gives a genuine
  contradiction with no-descent.
- The strong law supplies the exact average used by `symbolicAverage`.
  `tendstoInMeasure_of_tendsto_ae` requires finite measure; `bernMeasure` is a
  probability measure. The high event has distance at least `1/20` from `1/2`.
- The high event is a finite disjoint union of cylinders. No uncountable sum or
  unproved measurability is used. Each residue fibre has cardinality one, so
  counting high words counts exactly the high residues.
- `N=0` and `N=1` only affect a finite initial segment. For `N≥2`, the actual
  denominator is `2^N-2 > 0`, and the estimate by twice the ratio over `2^N`
  is in the correct direction.
- The conclusion is only the finite-prefix density limit. It does not imply a
  pointwise descent, a finite cycle, boundedness of every orbit, or Collatz.

No gap found in this statement or in the cited library applications.
