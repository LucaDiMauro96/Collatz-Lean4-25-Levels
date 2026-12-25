# Direction E verification

## Result

`CollatzSublinearEntropy.lean` is autonomous (`import Mathlib` only) and proves
the quantitative sublinear Korec estimate on every dyadic box.  In particular:

- `badBlockFraction_le_exp`: for `thetaKorec < theta`, every `k` satisfies
  `badBlockFraction theta k <= (k+1) * exp (-korecDelta theta hθ * k)`.
- `badBlockFraction_le_chernoff_exp_of_k0_le`: after the explicit
  `korecK0 theta hθ = ceil (tilt theta hθ)`, the unreduced positive rate
  `chernoffDelta0` suffices.
- `korec_dyadic_exp`: the same bound with the actual cardinality of
  `Ico (2^k) (2^(k+1))` as denominator.
- `BoxQuantDyadic`, `BoxAsDyadic`, `tendsto_badBlockFraction`, and
  `tendsto_goodBlockFraction`: quantitative, zero-limit, and complementary
  density-one corollaries.
- `mem_goodBlock_iff`: good membership is exactly the existence of a descent
  time in `Icc 1 k`; no global Collatz statement is made.

The explicit rates are `delta0 = -log q`, where
`q = (1+t)/(2*t^(theta*log 2/log 3))`, and
`korecDelta = min delta0 (log 2 / t)`.  The second term handles small `k`
using the trivial fraction bound, so the displayed estimate needs no
eventually qualifier.  `badBlockFraction_zero` computes the `k=0` fraction to
be exactly `1`.

## Threshold audit

The failed-descent argument forces the odd-count threshold
`beta theta = theta*log 2/log 3 > 1/2`; this is the tail used by the proof.
At the critical exponent, `beta_thetaKorec` proves `beta = 1/2`, so no strict
Chernoff gap is claimed there.

The brief's proposed rare upper tail `j >= cTheta theta * k` with
`cTheta theta = (1-theta)*log 2/log 3 < 1/2` is not exponentially small for a
fair binomial variable.  The file proves `cTheta_mem_Ioo` but does not assert
that false tail estimate.  It documents this distinction prominently.  The
valid rare upper tail at `beta > 1/2` is used instead.

## Build and audits

Run from `.ultramath/smxx8hn2y/m5/`:

```sh
lean CollatzSublinearEntropy.lean > .scratch/final-audit.log 2>&1
```

The final run exited `0` with zero errors/warnings.  The mechanical comparison
in `.scratch/mechanical-check.log` reports:

- 50/50 public theorems and lemmas have `#print axioms` commands;
- 53 reports (including `tilt`, `korecDelta`, and `korecK0`) contain only
  `propext`, `Classical.choice`, and `Quot.sound`;
- no `sorry`, `admit`, `native_decide`, or custom `axiom` tokens;
- no errors or warnings in the final Lean log.

The finite residue and Chernoff arguments were adapted from Apache-2.0
`azadveersingh/korec-lean`, commit
`b3ebb745f4d2380c095a05e54d73d9b38e415c64`, then checked and extended here
under Lean 4.33.1.  No main repository file was changed.
