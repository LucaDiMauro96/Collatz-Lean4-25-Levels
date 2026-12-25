# Level 13 — Cycle Exclusion

Standalone Lean 4.33.1/Mathlib development for Diophantine cycle equations and numerical descent. Levels 1–12 are unchanged; the only Lake change is the new root `Collatz.Level13_CycleExclusion.CollatzCycleExclusion`.

## Status: strong results, but the general goal is not closed

The module does **not** prove one-peak exclusion for every `r`. It unconditionally proves exclusion for `r ≤ 64`, while keeping Steiner's frontier for `r > 64` explicit. Global Collatz convergence is not inhabited.

The main theorems are:

- `one_peak_cycle_diophantine`: one-peak return if and only if
  $(2^(r+e)-3^r)m = 2^e-1$, with `3^r < 2^(r+e)`;
- `no_nontrivial_one_peak_cycle_of_r_le_64`: unconditional exclusion for `r ≤ 64`;
- `cycle_start_eq_correction_div_gap`: exact identity `n = C/(2^K-3^S)` on a cycle, with `C > 0` and `3^S < 2^K`;
- `acceleratedOrbit_ne_of_le_32`: no nontrivial return for `1 ≤ K ≤ 32`;
- `accelerated_descent_below_65536`: for every `3 ≤ n < 65536`, there exists `1 ≤ k ≤ 15 * Nat.size n` with `acceleratedOrbit n k < n`.

## Why `r ≤ 64` is insufficient for Steiner's result

From the equation `(2^(r+e)-3^r)m = 2^e-1`, the window

$$2^(r+e-1) < 3^r < 2^(r+e),$$

follows, determining a unique `e = Nat.size(3^r)-r`. The gap `2^e ≤ 2^(r+e)-3^r` and non-divisibility are certified for `2 ≤ r ≤ 64`, excluding every nontrivial solution in that interval. The lemma `onePeak_parameters_trivial_of_forall_gap` shows only which hypothesis would close the general case; it is not a proof for every `r`.

## Bound for `K ≤ 32`

The sharp estimate `C + 2^K ≤ 3^S 2^(K-S)` implies, on every cycle,

$$n \le \frac{3^S2^(K-S)-2^K}{2^K-3^S}.$$

The maximum is `132105309184/5077565 = 26017.453...`, at `(K,S) = (27,17)`. The module uses the wider bound `n < 32768` and 128 chunks of 256 inputs to exclude every return with `1 ≤ K ≤ 32` for `n ≥ 3`, including non-minimal periods and fixed points (zero is the only fixed point).

## Actual descent through 65,535

All 65,533 inputs have a witness within `15 * Nat.size n`, certified by 256 balanced chunks and by a linear search with an inductive proof of correctness and minimality.

- At 27: first witness `k = 59`, value 23; `k = 70` is another witness with value 1.
- Maximum `k/size` ratio: `59/5 = 11.8`, unique to 27.
- Maximum time: 135, unique to 35655.
- The least integer numerical constant is 12; 11 fails only at 27 and 31. The Lean theorem retains the requested constant 15.

## Overview of the thirteen levels

| Level | Actual content | Frontier |
|---|---|---|
| 1 — Terras Density | Dyadic prefixes, Euler product, density | [P]; no global pointwise convergence |
| 2 — Sublinear Entropy | Binomial entropy and sublinear Korec contraction | [P]; does not imply pointwise truth |
| 3 — Diophantine Rigidity | Cycle equations, logarithmic gaps, and rigidity | [P]/[C]/[H] distinguished |
| 4 — 2-adic Finitary Bridge | Coherent 2-adic states and finitary programs | Conditional bridges |
| 5 — Frontier Architecture | Constructive reductions and `Nat.size` | Explicit frontier |
| 6 — Diophantine Continued Fractions | Correction, Legendre, small periods, and carries | Open inputs not inhabited |
| 7 — Penultimate Bridge | Sharp bounds and certificates through period 19 | Conditional Carry |
| 8 — Master/Bit-Run Sieve | Canonical equivalences and finite certificates | No global proof |
| 9 — Residue Sieve 256 | 37 survivors out of 256; thresholds 130 and 26 | Closure only from [H] |
| 10 — Survivor Tree 16 | 4,127 parents out of 65,536; thresholds 573 and 3 | Conditional closure |
| 11 — Adaptive Sieve | Three-stage tree, 559690 classes, adaptive runs | Linear window not inhabited |
| 12 — Bit Entropy Potential | Hamming, zeroBits, binary runs, and potential | Linear window refuted; conditional drift |
| 13 — Cycle Exclusion | Unimodal/multi-peak equations, `K ≤ 32`, descent through 65,535 | `r ≤ 64`; general one-peak case not closed |

## For a possible Level 14

It is insufficient to state `S ≤ 68` or `t ≤ 5`: `S` does not count the local minima `t`, `3^S < 2^K` does not bound `K`, and the Legendre condition `2K(2^K-3^S) ≤ 3^S log 3` requires an independent proof. The trivial return `(1,8,4,175)` fails it. Moreover, an abstract affine family can satisfy the equation and sharp bound without being a realizable parity word.

Descent instead supplies a direct result: a nontrivial cycle has minimum at least 65,536. Every future exclusion must combine block decomposition, effective bounds, integrality and divisibility, and actual realization of parity words.

## Verification and documents

- `lake env lean Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean`: zero errors or warnings.
- `lake build Collatz`: 8,720 jobs; `lake build`: 8,732 jobs.
- **571/571** `#print axioms` reports, only `propext`, `Classical.choice`, and `Quot.sound`.
- 17 `simp` attributes, zero apostrophes, zero private declarations.
- Four fail-closed tests and complete independent recomputations.
- `VERIFICATION.md`: complete actual table and explicit limitations.
- `proof.md`: proofs and open frontier; `checks/SHA256SUMS`: verified-file manifest.

The original status remains **NOT YET** for the general one-peak theorem alone; it is not presented as a `PROVED` gate.
