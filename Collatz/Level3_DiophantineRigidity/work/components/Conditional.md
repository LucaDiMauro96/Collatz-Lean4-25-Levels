# Direction D: bounded orbits and effective Diophantine rigidity

`DiophantineRigidity.lean` is autonomous (`import Mathlib`) and sets
`warningAsError true`.  It uses the accelerated-map convention of Levels 1/2
and does not import or modify their files.

## Bounded deterministic orbits

`NoDivergentOrbitHypothesis` means exactly

```
∀ n : ℕ, 0 < n → BoundedOrbit acceleratedStep n.
```

`OnlyTrivialPositiveCycles T` says that every positive point with some
positive period equals `1` or `2`.  For an arbitrary deterministic `T : ℕ → ℕ`,
the module proves:

* a bounded orbit has two equal iterates at ordered times;
* consequently it meets a positive-period point;
* positivity preservation, `OnlyTrivialPositiveCycles T`, and `T 2 = 1`
  imply that a bounded positive orbit reaches `1`;
* reaching a point with a bounded orbit implies boundedness of the whole
  orbit, including its finite prefix.

For accelerated Collatz, both `1` and `2` are explicitly proved to be positive
periodic points.  The theorem `noDivergent_iff_reachesOne` proves the exact
equivalence, assuming `OnlyTrivialPositiveCycles acceleratedStep`, between
boundedness of every positive orbit and reaching `1` from every positive input.

## Exact logarithmic obstruction

`CycleEquation n k S c` is the addition-only Nat equation

```
2^k * n = 3^S * n + c.
```

No truncated subtraction occurs in its derivation or use.  For `n > 0` and
`c > 0`, the module proves `3^S < 2^k`, `k > 0`, and

```
0 < k*log 2 - S*log 3 < c / (n*3^S).
```

The strict upper bound is `Real.log_lt_sub_one_of_pos` applied to
`x = 2^k/3^S > 1`, using `x - 1 = c/(n*3^S)`.  Thus it is valid for every
Lambda, including `2, 3, 4`; neither `S ≤ k` nor a small-Lambda case split is
assumed.

`BakerEffectiveGapHypothesis C D` is the explicit quantitative bound

```
0 < C ∧
∀ k S, 0 < k → 2^k ≠ 3^S →
  C / (max k S + 1)^D ≤ |k*log 2 - S*log 3|.
```

Here the denominator is a real natural power.  The theorem
`baker_rigidity_of_cycleEquation` derives the denominator-free strict
obstruction

```
C*n*3^S < c*(max k S + 1)^D.
```

Equivalently, `baker_upper_bound_of_cycleEquation` gives the **upper** bound

```
n < c*(max k S + 1)^D / (C*3^S).
```

The definition does not assert numerical Baker constants or claim that this
logarithmic lower bound alone proves Collatz.

## Conditional no-cycle and global convergence

`CycleEquationWitness n` packages chosen `k,S,c`, positivity of `c`, and the
exact equation.  `NontrivialCycleEquationExtraction T` returns such a witness
for every positive periodic point `x > 2`.

`NontrivialCycleExclusionBound C D hextract` states the reverse quantitative
inequality for the **same witness returned by `hextract`**:

```
c*(max k S + 1)^D ≤ C*x*3^S.
```

This explicit inequality contradicts Baker rigidity.  Consequently
`onlyTrivialPositiveCycles_of_baker` gives the no-nontrivial-cycle conclusion,
and `reachesOne_of_noDivergent_and_baker` combines it with no-divergence to
prove that every positive input reaches `1`.

For direction-A integration, the canonical extractor uses the supplied
positive period as `k`, `cycleOdds x k` as `S`, and `cycleCorrection x k` as
`c`.  Direction A's `cycle_eq_add` gives the equation.  Its
`cycleOdds_pos_of_cycle`, the strictness of the power gap for positive `k`,
and `cycleCorrection_pos_iff_gap_pos` give correction positivity.  The adapter
itself is not duplicated in this autonomous component.

## Counterexample audit

The restriction to actual extracted witnesses is essential.  The theorem
`cycleEquation_scaled` proves that **every** `n` satisfies the abstract
integer equation with `(k,S,c) = (2,1,n)`:

```
2^2*n = 3^1*n + n.
```

Therefore even a universal exclusion bound restricted to `n > 2` is invalid:
`baker_incompatible_with_universal_nontrivial_exclusion` uses `n = 3` to
contradict it.  This is why the bound is witness-dependent rather than a
quantification over arbitrary integer solutions.

Both genuine `S = 1` representatives are included:

* `cycleEquation_one`: `(n,k,S,c) = (1,2,1,1)`;
* `cycleEquation_two`: `(n,k,S,c) = (2,2,1,2)`.

The symbol `c` here is the correction, not a small-period parameter.  No
`c ≤ 1` assumption is used for global convergence; the second representative
shows that such an assumption would be invalid for all trivial-cycle starts.

## Verification

From this directory:

```
lean DiophantineRigidity.lean
```

`DiophantineRigidity.log` records Lean 4.33.1, an additional command-line
`-DwarningAsError=true` build, exit status 0, and 19 `#print axioms` reports.
Every report uses only `propext`, `Classical.choice`, and `Quot.sound` (the
scaled counterexample omits `Classical.choice`).  There are no `sorry`,
`admit`, `native_decide`, `opaque`, or custom axiom declarations.

No-divergence, effective Baker constants, the extracted-cycle correction
bound, and the final adapter to direction A remain explicit inputs.  This
module does not claim an unconditional proof of Collatz.
