# Terras density prototype

`Density.lean` is a self-contained Lean 4.33.1/Mathlib proof. It imports only
`Mathlib`; the needed parity-prefix and fair-Bernoulli components are included
in the file, so it has no project-local imports.

## Main result

`CollatzDeltaErgodic.terras_density` proves

```lean
Tendsto (fun N : ℕ =>
  (((Finset.Ico 2 (2 ^ N)).filter (fun n =>
    ∀ k ≤ N, n ≤ acceleratedOrbit n k)).card : ℝ) /
  ((Finset.Ico 2 (2 ^ N)).card : ℝ)) atTop (𝓝 0)
```

where `acceleratedOrbit n k = acceleratedStep^[k] n`, and
`acceleratedStep n = n / 2` for even `n`, `(3 * n + 1) / 2` for odd `n`.
The denominator is the actual cardinality of `[2, 2^N)`. This is only a
finite-prefix density theorem; no pointwise or global Collatz descent is
assumed or asserted.

## Proof structure

1. For `n ≥ 2`, an odd accelerated step is at most `(7/4) * n`; an even step
   halves `n`. The logarithmic estimate is summed telescopically.
2. `(7/2)^11 < 2^20` (equivalently `7^11 < 2^31`) gives
   `(11/20) * log(7/2) - log 2 < 0`. Consequently a no-descent prefix of
   positive length has odd-bit frequency strictly greater than `11/20`.
3. Etemadi's strong law (already proved in the included Bernoulli component)
   gives almost-sure convergence of coordinate averages to `1/2`. On the
   probability space this yields convergence in measure. Taking distance
   `1/20` shows that the real measure of the high-average event tends to zero.
4. The Terras prefix bijection counts high words among residues modulo `2^N`.
   Fibres of the symbolic prefix are cylinders, each of mass `(1/2)^N`; thus
   the high-event measure is exactly `card(highWords) * (1/2)^N`.
5. The no-descent residues are a subset of the residues with high prefixes.
   Their ratio to `2^N` therefore tends to zero. For `N ≥ 2`,
   `2^N / 2 ≤ 2^N - 2`, so the fraction normalized by `card [2,2^N)` is at
   most twice that ratio, and also tends to zero. Small `N` are irrelevant to
   `atTop` (and real division by a zero denominator is defined as zero).

## Verification

Run from this directory:

```sh
lean --version
lean Density.lean > verification.log 2>&1
rg -n '\b(sorry|admit|native_decide|axiom)\b' Density.lean
```

The final command produces no matches. `verification.log` records a successful
build (only non-fatal linter warnings) and these effective `#print axioms`
results:

```text
'CollatzDeltaErgodic.terras_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzDeltaErgodic.high_average_of_noEarlyDescent' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzDeltaErgodic.tendsto_measureReal_symbolicHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzDeltaErgodic.measureReal_symbolicHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzDeltaErgodic.tendsto_badFraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no custom axioms, `sorry`, `admit`, or `native_decide` uses.
