# Direction E: dyadic/modal transfer

`CollatzLevel3Modal.lean` is an autonomous Lean 4.33.1/Mathlib module. It does
not import or modify the Level 1/2 files. Its `dyadicBlock`, `BoxQuantDyadic`,
`BoxAsDyadic`, and `BoxAsDyadicFamily` signatures reproduce the Level 2
conventions. `BoxPointwise P` means `∀ n, 1 ≤ n → P n`.

## Checked results

* Pointwise truth implies asymptotic dyadic density one.
* Both quantitative and asymptotic density are monotone in the predicate.
* A family bound implies density of the fixed existential predicate.
* A positive quantitative proportion gives an actual witness in that block;
  consequently `BoxAsDyadic P` gives witnesses in every sufficiently large
  block.
* Arbitrary inverse transfer is kept behind `BoxPointwiseTransferHypothesis`.
* A non-tautological inverse theorem is proved from
  `DyadicFailureDensityHypothesis`: every pointwise failure must force a
  uniform positive eventual density of failures. Good and bad fractions sum to
  one exactly; choosing `p = 1 - δ/2` yields the contradiction.
* `NoDivergentOrbitHypothesis` literally says every positive accelerated orbit
  is bounded.
* `P n := n ≠ 2` has dyadic density one (use `k₀ = 2`) but fails pointwise at
  `n = 2`. This remains a counterexample when no-divergence is assumed. Thus
  boundedness cannot supply inverse transfer for arbitrary predicates.

No theorem here asserts Collatz convergence or excludes a nontrivial cycle.

## Verification

From this directory:

```sh
lean -DwarningAsError=true CollatzLevel3Modal.lean > lean.log 2>&1
```

`lean.log` is the successful log. The `#print axioms` commands report only
`propext`, `Classical.choice`, and `Quot.sound`; there are no warnings,
`sorryAx`, custom axioms, `sorry`, `admit`, `native_decide`, or `opaque`
declarations.
