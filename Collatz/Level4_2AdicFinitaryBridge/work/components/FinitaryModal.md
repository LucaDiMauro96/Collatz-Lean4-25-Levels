# Direction D — verification and scope

## Build

Working directory: `.ultramath/smxxc14uh/m3/`.

```text
lean FinitaryModal.lean > FinitaryModal.log 2>&1
```

Result: **exit status 0**, with `set_option warningAsError true` and
`set_option autoImplicit false` in the source. The complete, unabridged output
is in `FinitaryModal.log`. It contains 28 `#print axioms` reports and no
warnings or errors. Every reported dependency is a subset of
`{propext, Classical.choice, Quot.sound}`; the generic modal adapter reports no
axioms at all. There is no `sorry`, `admit`, `native_decide`, `opaque`, custom
axiom declaration, or `sorryAx` in the component.

## Proved components

| Declaration | Status | Content |
|---|---|---|
| `testBit_prefixCode` | [P] | Carry-free bitwise union codes an exact finite binary prefix. |
| `isFinitaryProgram_bitProgram` | [P] | `Nat.size` bounds the support of every natural bit stream. |
| `isFinitaryProgram_iff_exists_bitProgram` | [P] | Full finite-support/natural-image equivalence. |
| `bitProgram_injective` | [P] | Equality of all binary digits gives equality of naturals. |
| `isPositiveFinitaryProgram_iff_exists_bitProgram` | [P] | Positive natural-image characterization, with zero handled explicitly. |
| `boxFinitary_iff_boxPointwise` | [P] | Positive finitary-box and pointwise modalities are equivalent. |
| `boxFinitary_iff_boxPointwise_of_natImage` | [P] | Generic adapter for the coherent-2-adic natural-image theorem. |
| `all_finitary_box_is_stronger_than_positive_pointwise` | [P] | Concrete zero counterexample showing why the positive restriction matters. |
| `trueCount_eventually_constant_of_finitary` | [P] | Finite support makes the prefix-one count eventually constant. |
| `cesaroFrequency_eventually_eq` | [P] | Eventually the frequency is exactly `C / N`. |
| `tendsto_cesaroFrequency_of_finitary` | [P] | Finitary Cesàro frequency tends to zero. |
| `limsup_cesaroFrequency_of_finitary` | [P] | Closed upper-frequency formula: the limsup is zero. |
| `hasUpperFrequencyBelow_of_finitary` | [P] | Every positive threshold is met by a finitary stream. |
| `not_isErgodicTypicalAt_of_finitary` | [P] | No finitary stream is typical at a nonzero frequency. |
| `finitaryCarryObstruction` | [P] | Exact fair-frequency `FinitaryCarryObstruction`. |
| `trueCount_alternatingProgram` | [P] | Exact count `N / 2 + N % 2` for the alternating stream. |
| `tendsto_nat_div_two` | [P] | The floor-half ratio tends to `1 / 2`. |
| `alternating_isErgodicTypical` | [P] | The alternating stream is a genuine fair-typical witness. |
| `alternating_not_isFinitaryProgram` | [P] | That witness is not finitary. |
| `not_universal_carry_to_pointwiseThresholdDescent` | [P] | The universal carry-to-descent assertion fails. |
| `carryObstruction_and_countermodel_to_universal_descent` | [P] | The proved carry obstruction coexists with the identity-map countermodel. |

The small supporting lemmas `prefixCode_zero`, `bitProgram_zero`,
`bitProgram_eq_zero_iff`, `trueCount_eq_of_tail_false`,
`cesaroFrequency_eventually_eq`, and `trueCount_succ` also have explicit axiom
reports in the log.

## Deliberate boundaries

* `Program = ℕ → Bool`, and `IsFinitaryProgram` means finite support. This is
  the binary-program notion, not a redefinition of direction B's coherent-state
  tail-residue predicate. The generic modal adapter is the integration point.
* `BoxPointwise P` here means `∀ n > 0, P (bitProgram n)` for a predicate on
  programs. Thus the equivalence is for the corresponding lifted predicate;
  it is not an arbitrary inverse `BoxAsDyadic → BoxPointwise` theorem.
* The carry result proves a frequency obstruction only. It does **not** prove
  `LyapunovDescentHypothesis`, boundedness, exclusion of nontrivial cycles, or
  reaches-one for Collatz. Direction E must assume the separate descent input.
* The identity map with observable `bitProgram` is a countermodel to a
  universal dynamical bridge. It is not presented as a counterexample to a
  Collatz-specific implication.
* No main Level 1/2/3 file was imported or modified; the component is
  autonomous with `import Mathlib` only.
