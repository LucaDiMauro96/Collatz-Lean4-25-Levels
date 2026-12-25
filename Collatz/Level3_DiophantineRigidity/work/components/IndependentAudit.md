# Level 3 integration and independent audit

## Deliverables

* **`CanonicalIntegration.lean`** — one autonomous `import Mathlib` module
  integrating the current A, B, C, D and E components.  It contains the exact
  accelerated orbit/correction recursion, one-odd-step classification, explicit
  correction bounds, real logarithmic reduction, bounded-orbit convergence,
  canonical effective-Diophantine interfaces, and dyadic modal transfer.
* **`Audit.lean`** — independent kernel-checked counterexamples to invalid
  formulations, including an arithmetic-only exclusion bound proved
  uninhabited for every choice of its constants.
* **`verification.log`** — actual output of `./verify.sh` under Lean 4.33.1.
  Both files compile with `-DwarningAsError=true`; the script also rejects
  forbidden proof/declaration tokens and any `sorryAx` in the logs.

Run from this directory:

```bash
./verify.sh
```

Only `propext`, `Classical.choice`, and `Quot.sound` occur in the axiom reports;
the modal no-divergence equivalence is axiom-free.  There are no custom axioms,
unfinished proofs, `native_decide`, or `opaque` declarations.

## Integration results

### Exact arithmetic and correction bounds

Direction A derives the equation over `ℤ` before introducing any Nat
subtraction.  The bridge `cycle_log_gap_of_closed_orbit` composes A and C
directly: every positive-length closed orbit has the strict logarithmic gap

```text
0 < k*log 2 - S*log 3 < cycleCorrection/(n*3^S).
```

The new lemma `cycleCorrection_pos_of_cycle` proves positivity of the
correction from positivity of the starting point and period.  The Boolean
parity bridge between B and A proves both

```text
2^S * (C + 2^k) ≤ 3^S * 2^k
C + 2^k ≤ 3^S * 2^(k-S)
```

for the actual accelerated orbit.  The required `S ≤ k` is proved, not assumed.
Both `S = 1` representatives `(1,2,0)` and `(2,2,1)` are retained.

### Canonical effective Diophantine interface

`canonicalCycleEquationExtraction` constructs D's `Type`-valued chosen witness:
it selects a positive period supplied by the periodicity proof and packages the
corresponding `cycleOdds`, `cycleCorrection`, positivity proof, and exact
equation from A.  The exclusion bound therefore refers to **the same realized
witness** as Baker rigidity.

Both the accepted Nat-exponent interface and a real-exponent interface are
available.  The latter uses `Real.rpow` in

```text
C / (max k S + 1)^D ≤ |k*log 2 - S*log 3|,  D : ℝ.
```

`baker_rigidity_real_of_cycleEquation` derives the explicit numerical
obstruction.  `onlyTrivialPositiveCycles_of_baker_real_canonical` and
`reachesOne_of_noDivergent_and_baker_real_canonical` give conditional no-cycle
and global-convergence conclusions.  Nat-exponent hypotheses embed into the
real-exponent versions by `Real.rpow_natCast`.

No numerical Baker constants, no-divergence, or canonical exclusion inequality
is asserted.  These remain explicit hypotheses, and no unconditional Collatz
claim is made.

### Modal transfer

The E component proves forward transfer, monotonicity, positive-density
witness extraction, and the valid inverse transfer under the explicit
`DyadicFailureDensityHypothesis`.  The integration also proves that E's and D's
`NoDivergentOrbitHypothesis` are exactly equivalent.

## Independent counterexample audit

`Audit.lean` records the following countermodels.

1. **Arbitrary inverse modal transfer is false.**  The identity dynamics has
   every positive orbit bounded.  The predicate `P n := n ≠ 1` has full density
   in every dyadic block with `k ≥ 1`, but fails at the positive integer `1`.
   Thus even global no-divergence cannot make `BoxAsDyadic P` imply
   `BoxPointwise P` for arbitrary `P`.
2. **Small-period exclusion is not global exclusion.**  A concrete map has no
   positive fixed point but has the cycle `3 → 4 → 5 → 3`.  It satisfies
   `OnlyTrivialCyclesUpTo ... 1` and `HasNontrivialPositiveCycle` simultaneously.
3. **The one-odd-step equation does not force `n = 1`.**  Both `(1,2,0)` and
   `(2,2,1)` are proved.  Oddness of the starting point is needed to select the
   first representative.
4. **The naive logarithmic estimate is false at every small case flagged in the
   brief:** `log x < x/3` fails at `x = 2,3,4`.  The correct uniform estimate is
   `log x < x - 1` for `x > 1`; no small-Lambda case split is needed.
5. **The zero-period edge is degenerate.**  At `k = S = C = 0`, the equation is
   a tautology and the strict logarithmic gap becomes `0 < 0`.
6. **Arithmetic-only exclusion is unsatisfiable.**  Every `n` satisfies the
   abstract equation `(n,k,S,c) = (n,2,1,n)`, so arithmetic solutions need not
   be realized cycles.  More strongly,
   `legacyNontrivialCycleExclusionBound_uninhabited` uses
   `(3,N,0,3*(2^N-1))` with `N > max C 0`.  Its would-be inequality implies
   `3*(2^N-1) ≤ 3*C`, contradicting `C < N` and `N+1 ≤ 2^N`.  Hence any
   universal arithmetic formulation is vacuous; exclusion must be tied to an
   actual extracted orbit witness.
