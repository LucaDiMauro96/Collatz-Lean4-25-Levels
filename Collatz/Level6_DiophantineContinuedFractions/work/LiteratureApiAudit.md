# Level 6 literature and API audit (direction G)

## Outcome and boundaries

The requested unit-numerator estimate is **not** a consequence of Level 3's
sharp correction bound. It is valid with an independent estimate such as
`C ≤ 3^S`, or from the classical cycle estimate when the base point is the
global minimum **and** the cycle has only one local minimum (`m = 1`). For a
general `m`-cycle, the classical numerator is `m`, not `1`.

No nontrivial Collatz cycle is asserted or excluded here. The compiled file
`LiteratureApiAudit.lean` checks the installed Legendre API and proves an
actual **trivial-cycle** counterexample to “global minimum alone implies the
unit-numerator estimate.” It uses only `import Mathlib`, has
`warningAsError`, and has no `sorry`, `admit`, `native_decide`, `opaque`, or
custom axioms.

## Exact installed API

Lean 4.33.1 reports:

```lean
Real.exists_convs_eq_rat {ξ : ℝ} {q : ℚ}
  (h : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2)) :
  ∃ n, (GenContFract.of ξ).convs n = (q : ℝ)

Real.convs_eq_convergent (ξ : ℝ) (n : ℕ) :
  (GenContFract.of ξ).convs n = (ξ.convergent n : ℝ)
```

The installed source is
`/opt/mathlib/Mathlib/NumberTheory/DiophantineApproximation/ContinuedFractions.lean`,
lines 38–43 and 56–59. The alias
`CollatzLevel6LiteratureAudit.legendre_of_exact_hypothesis` applies the first
theorem directly. The old name
`ContinuedFraction.exists_convergent_of_abs_sub_lt` is neither needed nor
used.

When packaging `q = (S : ℚ) / k` with `k > 0`, note that `q.den = k` requires
a coprimality/normalization hypothesis. Without it, `q.den = k / gcd S k`.
Proving the stronger inequality with `k²` is still sufficient because
`q.den ≤ k`; alternatively, expose `q.den` explicitly as in direction H.

Primary API documentation:
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/DiophantineApproximation/ContinuedFractions.html>

## What Level 3 proves

Write

```text
θ = log 2 / log 3,   Δ = k log 2 − S log 3.
```

From the exact integer cycle equation, Level 3's
`LogReduction.cycle_log_gap_int` (source line 654) proves

```text
0 < Δ < C / (n 3^S).
```

Consequently, for `k,n > 0`,

```text
0 < θ − S/k = Δ/(k log 3) < C/(n k 3^S log 3).
```

The sign `3^S < 2^k` and `S/k < θ` are included. More informatively,
Level 3's `cycle_exp_ratio` says that the correction quotient is the exact
relative exponential excess:

```text
2^k / 3^S = 1 + C/(n 3^S),   Δ = log(1 + C/(n 3^S)).
```

This does **not** say `C ≤ 3^S`, nor does it bound that relative excess by
`1/n`.

The sharp correction theorem `cycleCorrection_bound` (source line 596) gives

```text
C + 2^k ≤ B,   B = 3^S 2^(k−S).
```

Used without dropping the `2^k` term, it yields the corrected estimate

```text
θ − S/k < (B − 2^k)/(n k 3^S log 3)
         = (2^(k−S) − 2^k/3^S)/(n k log 3)
         ≤ 2^(k−S)/(n k log 3).
```

All subtractions in these real formulas are justified by the displayed Nat
inequality; no truncated Nat subtraction is needed. In particular, replacing
`B − 2^k` by `3^S` is invalid.

For `q.den = k`, sufficient Legendre hypotheses are therefore

```text
2 k (B − 2^k) < n 3^S log 3,                         (sharp correction route)
2 k 2^(k−S) < n log 3,                               (coarser correction route)
2 k A < n log 3,        if C/3^S ≤ A independently. (certified numerator route)
```

The last line with `A = 1` is the requested `n > 2k/log 3` rule. Without the
independent numerator estimate, the general correction threshold contains
`C`, `B − 2^k`, or a certified upper bound on one of them.

## Classical minimum-of-cycle estimate: the missing `m`

Simons–de Weger, *Theoretical and computational bounds for `m`-cycles of the
`3n+1` problem*, Lemma 4 and Corollary 5, prove for a periodic orbit with
`m` local minima `x_i`:

```text
0 < Λ < ∑_{i=1}^m 1/x_i,   0 < Λ < m/x_min.
```

Here `Λ = (K+L) log 2 − K log 3`, `K` is the total number of odd entries,
`L` the total number of even entries, and `m` is **neither** the period `K+L`
**nor** the odd count `K`. Translate `(k,S,m) = (K+L,K,m)` to obtain

```text
Δ < m/x_min,
θ − S/k < m/(x_min k log 3).
```

Thus `x_min > 2mk/log 3` is a sufficient Legendre threshold (with the same
reduced-denominator caveat as above). The requested numerator-one bound and
`x_min > 2k/log 3` threshold follow only when `m = 1`, or from some separate
proof that `∑ 1/x_i ≤ 1/x_min`.

If the starting `n` is arbitrary, one cannot replace `x_min` by `n`. One may
rotate a periodic orbit to its global minimum, but the correction `C` and the
parity-word representative then rotate too; they must not be mixed with data
from the original representative.

The paper's §2 historical discussion explicitly records Steiner's 1-cycle
inequality `0 < (k+l)log2 − klog3 < 1/x_min`. Its generalization to two local
minima has numerator `1/x_0 + 1/x_1`, explaining why the numerator-one
convergent argument does not extend unchanged.

Primary sources:

* Author version 1.44 (2010), §§1.2, 2, 3.2:
  <https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf>
* Published Acta Arithmetica version (2005), DOI `10.4064/aa117-1-3`:
  <https://www.impan.pl/shop/publication/transaction/download/product/82263>

### Compiled counterexample to minimality alone

The fourfold trivial closed orbit has

```text
n = 1 = x_min,   k = 8,   S = 4,   C = 175,
2^8 = 3^4 + 175,   C + 2^8 = 431 ≤ 1296 = 3^4 2^(8−4).
```

The orbit prefix consists only of `1` and `2`, so the starting point really
is the global minimum. Nevertheless `C = 175 > 81 = 3^S` and, using
Mathlib's rigorous decimal log bounds,

```text
Δ = 8 log2 − 4 log3 > 1 = 1/n,
θ − 4/8 > 1/(1 · 8 · log3).
```

This is a counterexample to the general closed-orbit inference “minimum alone
=> numerator one.” It is not claimed to be a nontrivial (`n ≥ 3`) cycle.
For the nontrivial case, the precise audit conclusion is that the classical
minimum hypothesis supplies only `m/x_min`; it supplies `1/x_min` after the
additional `m = 1` hypothesis. Also, `C ≤ 3^S` and `Δ < 1/n` should remain
separate residual hypotheses: the former is sufficient for the latter, but
is not the statement proved by the classical `m = 1` estimate.

## Continued-fraction orientation and list

Simons–de Weger use `δ = log3/log2`, with

```text
δ = [1,1,1,2,2,3,1,5,2,23,2,2,1,1,55,…].
```

For Level 6's reciprocal `θ = log2/log3`, prepend zero:

```text
θ = [0,1,1,1,2,2,3,1,5,2,23,…].
```

The convergents at indices `0,…,10` are respectively

```text
0/1, 1/1, 1/2, 2/3, 5/8, 12/19,
41/65, 53/84, 306/485, 665/1054, 15601/24727.
```

After the initial `0/1`, these are reciprocals of the corresponding
`δ`-convergents. The requested list is therefore consistent with the primary
source's partial quotients. This source check is not a replacement for
Direction B's kernel-certified evaluation of `GenContFract.of θ`.

Version boundaries: published Simons–de Weger (2005) excludes nontrivial
`m ≤ 68`; author version 1.44 (2010) extends this to `m ≤ 75`. Hercher v3
(2023) proves `m ≥ 92` (equivalently, no nontrivial `m ≤ 91`). These results
concern local-minimum counts, not accelerated periods or small heights.
Hercher primary page: <https://arxiv.org/abs/2201.00406>.

## Tau Ceti style check

The Tau Ceti roadmap specification says that the Markdown roadmap is the
specification and Lean prototypes are aids. Sections carry explicit `Needs:`
dependencies; Checks must be true and test something; a condition that cannot
be stated must not be hidden behind a `Prop`-typed field. This supports keeping
`m = 1`, `C/3^S ≤ A`, reduced-denominator, small-height, and nonconvergent
residuals explicit rather than using vacuous `Prop` fields.
Source: <https://raw.githubusercontent.com/TauCetiProject/TauCetiRoadmap/main/README.md>.

## Verification

Command run in this directory:

```bash
lean LiteratureApiAudit.lean > LiteratureApiAudit.log 2>&1
```

Exit status: 0, with no warnings. `#print axioms` for every principal theorem
is in the log and reports only `propext`, `Classical.choice`, and `Quot.sound`
(the integer equation uses only `propext`). `fourfold_trivial_cycle_data`,
`one_le_fourfold_trivial_prefix`, `fourfold_trivial_gap_gt_one`,
`fourfold_trivial_scaled_error_gt_unit`,
`fourfold_trivial_integer_equation`, and
`fourfold_trivial_correction_bound` are all kernel-checked.
