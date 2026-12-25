# Level 3 — Diophantine rigidity, cycles, and pointwise modality

The module [`CollatzDiophantineRigidity.lean`](CollatzDiophantineRigidity.lean)
is standalone (`import Mathlib`) and distinguishes unconditional arithmetic `[P]`,
conditional consequences `[C]`, and open hypotheses `[H]`. It does not contain an
unconditional proof of the Collatz conjecture.

## Scope $\Delta_{\mathrm{ZFC}}$ and $\Delta_{\mathrm{MK}}$

All statements belong to the internal arithmetic fragment
**$\Delta_{\mathrm{ZFC}}$—Ergodic and Diophantine Logic ($\Delta_{\mathbb{N}}$)**.
Mechanical verification reports only `propext`, `Classical.choice`, and
`Quot.sound`, or subsets thereof. No assumption from the
$\Delta_{\mathrm{MK}}$ meta-theory is used or imported.

## Complete table of the main results

Legend: `def` = definition; `[P]` = proved unconditionally;
`[C]` = implication proved with explicit premises; `[H]` = open
interface, not a theorem.

| Declaration | Status | Content |
|---|:---:|---|
| `acceleratedStep`, `acceleratedOrbit` | def | Accelerated map and its iterates, equivalent to the definition using `Even`. |
| `cycleOdds`, `oddCount` | def | Number of odd steps in the prefix; `oddCount` is the public alias. |
| `cycleCorrection`, `cycleCorrectionZ` | def | Recursive correction in `ℕ` and `ℤ`: even `C'=C`, odd at time `i`: `C'=3C+2^i`. |
| `two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ` | [P] | Exact prefix identity, first in `ℤ`. |
| `cycle_eq_subZ`, `cycle_eq_sub`, `cycle_eq_sub_real` | [P] | Cycle equation in `ℤ`, `ℕ`, and `ℝ`, without circular natural subtraction. |
| `three_pow_le_two_pow_of_cycle` | [P] | For a positive cycle, `3^S≤2^k`. |
| `cycleCorrection_pos_of_cycleOdds_pos` | [P] | `S≥1` implies `C>0`. |
| `diophantineLambda_pos` | [P] | With `S≥1`, `Λ(k,S)=2^k-3^S≥1` in `ℤ`. |
| `cycleOdds_pos_of_cycle` | [P] | A cycle with `n,k≥1` cannot have `S=0`. |
| `trivial_cycle_from_one` | [P] | `T²(1)=1`, `S=1`, `C=1`. |
| `trivial_cycle_from_two` | [P] | `T²(2)=2`, `S=1`, `C=2`. |
| `single_odd_cycle_values` | [P] | `S=1` gives only `(n,k,i)=(1,2,0)` or `(2,2,1)`. |
| `single_odd_cycle_eq_one_of_odd` | [P] | If `n` is odd, `S=1` forces `n=1`. |
| `cycleCorrection_scaled_bound` | [P] | `2^S(C+2^k)≤3^S2^k`, without subtraction. |
| `cycleCorrection_bound` | [P] | `C+2^k≤3^S2^(k-S)`, with `S≤k` proved. |
| `cycle_le_sharp_correction_ratio` | [P] | `n≤3^S2^(k-S)/(2^k-3^S)` in `ℝ`, for cycles with `S≥1`. |
| `cycleCorrection_le` | [P] | Simple recursive bound `C≤(3^S-1)2^k`. |
| `LogReduction.cycle_log_gap_int` | [P] | `0<k log2-S log3<C/(n3^S)`. |
| `Conditional.logGap_lt_of_cycleEquation` | [P] | The same reduction in addition-only form. |
| `LogReduction.naive_log_lt_div_three_false` | [P] | Counterexample to the distinct naive estimate `log x<x/3`. |
| `NoDivergentOrbitHypothesis` | def/[H] | Every positive orbit is bounded above; this is not a theorem. |
| `BakerEffectiveGapHypothesis` | def/[H] | Effective bound `C/(max k S+1)^κ ≤ |k log2-S log3|`, with `C,κ∈ℝ`. |
| `NontrivialCycleExclusionBound` | def/[H] | Inverse bound on the correction of the same canonical witness. |
| `canonicalCycleEquationExtraction` | def | Extracts period, `cycleOdds`, and `cycleCorrection` from every periodic point `x>2`. |
| `no_nontrivial_cycle_of_diophantine_gap` | [C] | Effective gap + exclusion bound ⇒ every positive periodic point is `1` or `2`. |
| `collatz_global_convergence_of_rigidity` | [C] | No-divergence + gap + exclusion bound ⇒ every `n≥1` reaches `1`. |
| `Conditional.noDivergent_iff_reachesOne` | [C] | Under classification of the only cycles as `{1,2}`, boundedness and reaches-one are equivalent. |
| `BoxPointwise` | def | `∀ n≥1, P n`. |
| `boxAsDyadic_of_boxPointwise` | [P] | `BoxPointwise P → BoxAsDyadic P`. |
| `BoxPointwiseTransferHypothesis` | def/[H] | Explicit interface for the converse `BoxAsDyadic P → BoxPointwise P`. |
| `Modal.not_universal_boxPointwise_transfer` | [P] | The universal converse is false: `P n := n≠2` is a counterexample. |
| `Modal.boxPointwise_of_boxAsDyadic_of_failureDensity` | [C] | Converse conditional on a uniform positive density of failures. |

The conditional contribution does not claim that numerical Baker constants have
been proved. Correction exclusion is required for the same witness extracted from
the dynamics: quantifying over every abstract integer solution would include
spurious dilations of `2²n=3n+n`.

## Euler–Gauss–Böhm–Sontacchi method

1. **Euler.** The recursion `C'=3C+2^i` accounts exactly for the `+1` of
   every odd step. The first identity is additive and integral; the difference is
   deduced only afterwards in `ℕ` and `ℝ`.
2. **Gauss.** For `S=1`, `C=2^i`. The odd factor `2^k-3` divides a power
   of two and therefore equals `1`; it follows that `k=2`. Two representatives
   of the same accelerated cycle remain, not only `n=1`. The hypothesis `Odd n`
   selects the first one.
3. **Bounds.** The scaled inequality is proved by induction and is exact
   on the all-odd prefix. The form `C+2^k≤3^S2^(k-S)` yields the constraint on `n`
   through the positive Diophantine denominator.
4. **Logarithms.** With `x=2^k/3^S>1`, the rigorous estimate `log x<x-1` is
   exactly equivalent to `k log2-S log3<C/(n3^S)`. Neither the false shortcut
   `log x<x/3` nor a case distinction `Λ=2,3,4` is needed.
5. **Rigidity.** The effective gap produces a strict inequality. Only the
   witness-specific inverse bound contradicts it. Hence, under [H], there are
   no periodic points outside `{1,2}`.
6. **Convergence.** A bounded natural orbit repeats a value and therefore enters
   a periodic point. If every positive periodic point is `1` or `2`, the orbit
   reaches `1`. Boundedness and reaches-one are therefore equivalent under the
   classification.
7. **Modal operators.** The pointwise→dyadic direction is immediate. The general
   converse is false because a property can have density one and fail on a
   nonempty exceptional set, even if all orbits are bounded.

## Verification

From the project root:

```bash
lake build Collatz
lake env lean Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean
python3 Collatz/Level3_DiophantineRigidity/verify.py
python3 Collatz/Level3_DiophantineRigidity/checks/recompute.py
```

Result: **0 errors, 0 warnings, 116/116 standard axiom reports**.
`lake build Collatz` completes 8,709 jobs; the full project build completes 8,721.
Exhaustive tests cover 270 prefixes and 38 closed prefixes.

- [Actual axiom table](VERIFICATION.md)
- [Account of the three levels](proof.md)
- [Lean log](checks/build.log)
- [Lake log](checks/lake-build.log)
- [Finite tests](checks/recompute.log)

To regenerate the module from the verified components:

```bash
python3 Collatz/Level3_DiophantineRigidity/work/assemble.py
python3 Collatz/Level3_DiophantineRigidity/verify.py
```

## Synthesis of the three levels

- **Level 1:** prefix bijection, Euler product, Bernoulli measure, and
  `terras_density` (159/159).
- **Level 2:** entropy, binomial tails, and sublinear Korec decay
  with an entropy gap (156/156).
- **Level 3:** exact cycle equation, logarithmic reduction, and the
  conditional chain from rigidity to convergence (116/116).
