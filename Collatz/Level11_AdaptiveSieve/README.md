# Level 11 — Adaptive Sieve

Autonomous Lean 4.33.1/Mathlib development for the three-stage accelerated-Collatz sieve, adaptive odd runs, and the formal refutation of the literal linear-window proposition. **This module does not prove Collatz unconditionally.** The delivered source is `Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.lean` and has sole `import Mathlib`. Levels 1–10 were not modified.

## Status conventions

- **[P]**: proved in ZFC with no open residual premise.
- **[C]**: a conditional implication; every global convergence conclusion has an explicit hypothesis.
- **[H]**: a named residual proposition, not inhabited here.
- **[X]**: a counterexample or refuted formulation.

## Correction to the requested density bound

The exact count is

$$TreeN24=Nat.count\ TreeSurvives24\ 16777216=559690.$$

Consequently the proposed `TreeN24 * 100 < 3 * 16777216` is **false**:

$$55969000>50331648,\qquad 55969000-50331648=5637352.$$

The exact density is $3.336012363433838\%$. Lean proves the negation of the $3\%$ claim and the true strict $4\%$ bound. No false inequality is asserted.

## Eleven levels

| Level | Actual content | Frontier |
|---|---|---|
| 1 — Terras Density | Dyadic parity prefixes, Euler product, density | [P]; no pointwise global convergence |
| 2 — Sublinear Entropy | Binomial entropy and Korec-type sublinear contraction | [P]; not a pointwise proof |
| 3 — Diophantine Rigidity | Böhm–Sontacchi formulas, logarithmic gaps, cycle rigidity | [P]/[C]/[H] distinguished |
| 4 — 2-adic Finitary Bridge | Coherent 2-adic states and finitary programs | Conditional bridges, not global convergence |
| 5 — Frontier Architecture | Constructive reductions and `Nat.size` dynamics | Residual frontier remains explicit |
| 6 — Diophantine Continued Fractions | Affine correction, continued fractions, small periods, carries | Open inputs are not inhabited |
| 7 — Penultimate Bridge | Sharp bounds, certificates through period 19 | Carry remains conditional |
| 8 — Master/Bit-Run Sieve | Canonical equivalences and finite descent/arrival certificates | No unconditional global claim |
| 9 — Residue Sieve 256 | 37 survivors among 256 classes; thresholds 130 and 26 | Closure only from an explicit residual |
| 10 — Survivor Tree 16 | 4127 tree parents among 65536 classes; thresholds 573 and 3 | Conditional residual closure |
| 11 — Adaptive Sieve | Three-stage tree, exact 24-bit count, adaptive runs, linear-window refutation | This module; [X] acquired at `n=27` |

## Density comparison

| Stage | Exact numerator/denominator | Exact percentage |
|---|---:|---:|
| 8-bit Level-9 parents | $37/256$ | $14.453125\%$ |
| Literal 16-bit survivors | $6885/65536$ | $10.50567626953125\%$ |
| Correct 16-bit tree | $4127/65536$ | $6.29730224609375\%$ |
| Correct 24-bit tree | $559690/16777216$ | $3.336012363433838\%$ |

The count uses the 4127 parents and their 256-lift fibers, never a blind $2^{24}$ kernel enumeration. A second parity-word computation gives parent multiplicities $(2184,1302,504,120,16,1)$ for first-block odd counts $11,\ldots,16$, suffix counts $(93,163,219,247,255,256)$, and the same total $559690$.

## Main proved interfaces

- `treeSurvives24_of_not_descent_3019` and `treeSurvives24_of_not_descent`: joint 8/16/24 non-descent puts the input in the exact tree, with least global cutoff 3.
- `survives24_of_not_descent_3019`: sharp unrestricted 24-step reduction. The extremal residue is 16776704, with correction 7329863168 and gap $2^{24}-3^{15}=2428309$; 3018 cannot replace 3019.
- `small_value_descent`: every $3\le n<3019$ descends numerically within 81 accelerated steps, using chunked ordinary-kernel certificates.
- `treeN24_exact`, `treeN24_not_below_three_percent`, and `treeN24_below_four_percent`: exact count and corrected density statements.
- `mersenne_oddPrefix`, `exists_even_orbit_le_size`, `exists_maximalOddRun`: fixed-horizon obstruction and adaptive odd-run decomposition.
- `size_orbit_add_k_le` and `size_orbit_lt_of_two_mul_odds_lt`: positive-start bit balance and strict size descent when $2S_k<k$.
- `two_mul_cycleOdds_27_ge` and `not_linearBitWindowCollatzConjecture`: [X] at `n=27`, every time satisfies `k ≤ 2*cycleOdds 27 k`, so the literal global linear-window proposition is false. All conditional closures depending on that proposition have been removed; the definition is retained only to state the refutation.

The optional prefix-restricted numerical audit also gives a uniform staged ratio threshold 130 (stage leaders 130, 75, 65). This is distinct from 3019, the sharp unrestricted 24-step ratio threshold, and from 3, the exact global cutoff after finite checks.

## Reproduction

From the project root:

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
(cd Collatz/Level11_AdaptiveSieve && sha256sum -c checks/SHA256SUMS)
```

The delivered direct build and the complete `lake build` have zero errors and zero warnings. The structural repair requires no Lake configuration change and preserves the valid finite, dynamical, and bit-balance interfaces.

The Siege gate is **PROVED #17**, checked by `lean` and `model`, with an additional passing `compute` check. See `VERIFICATION.md` for the complete real axiom table and `proof.md` for the mathematical argument and gate record. Ultramath swarm `smxyx5ov1` ended solved with six accepted components; every accepted component and the final integrated source were replayed by the coordinator.
