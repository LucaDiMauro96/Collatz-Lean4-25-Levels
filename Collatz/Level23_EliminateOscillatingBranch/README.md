# Level 23 — Eliminate Oscillating Branch

## Status: `PROVED #11`; FSNT and NoCompWindow OPEN

`CollatzEliminateOscillating.lean` is installed in the `Collatz` library, imports only `Mathlib`, and builds with zero errors or warnings. All **450/450 declarations** have actual `#print axioms` reports containing only `propext`, `Classical.choice`, and `Quot.sound`.

The final closure is:

$$\text{FiniteSupportNonTrapping}\to\text{NoCompensatedDropWindow}\to
\forall n\ge1,\ \mathrm{ReachesOne}(n).$$

Both premises remain explicit and open. This is not an unconditional proof of Collatz.

## Euler's formula

With $S_k=cycleOdds(n,k)$, the correction is the chronological sum

$$\mathrm{cycleCorrection}(n,k) = \sum_{j \lt k,\; T^j(n)\ \mathrm{odd}} 3^{S_k - 1 - S_j} 2^j.$$

If $j<k$ is odd, the step itself gives $S_j<S_k$: the exponent increase in the induction is therefore exact even with natural subtraction. A new odd step triples the old terms and adds $2^k$; an even step leaves everything unchanged.

The following bounds are also proved:

$$C_k2^{S_k}\le(3^{S_k}-2^{S_k})2^k,$$
$$C_k\le(3^{S_k}-2^{S_k})2^{k-S_k},$$

together with the lower bound $2^{k-1}\le C_k$ when the final input is odd.

## Freezing on even tails

If steps $k,\dots,k+m-1$ are even, then $S_{k+m}=S_k$ and $C_{k+m}=C_k$. Hence

$$2^{k+m}T^{k+m}(n)=3^{S_k}n+C_k.$$

The numerator remains frozen; no factor $2^m$ is added to the right-hand side. For a minimal counterexample, non-descent rules out the opposite strict inequality, including the boundary case $k+m=0$.

`NoCompensatedDropWindow` requires, for every minimal counterexample $n\ge4097$ and every $k\ge1$ with $3^{S_k}<2^k$, the inequality $C_k<(2^k-3^{S_k})n$. The compensated oscillating branch instead supplies the opposite lower bound, yielding `OscillatingNonCompensation`. The Level 22 closure connects this reduction to FSNT while keeping both frontiers open.

## Certified windows for $3\le n\le4096$

The 16 fuel certificates from Level 22 provide a time $k\le150$ at which the orbit equals 1. For $n\ge3$, this time is positive and $1<n$. The additive descent equivalence first gives $3^{S_k}<2^k$ and then

$$C_k<(2^k-3^{S_k})n.$$

Thus every integer in the interval has an explicit non-compensated descent window. No new monolithic scan is performed.

## Critical threshold and non-rebel maxima

For a non-rebel word, with gap $g=2^k-3^S>0$:

$$n_{\mathrm{crit}}=C/g+1,\qquad
n_{\mathrm{crit}}\le n\iff C<g\,n.$$

The proof uses `Nat.div_lt_iff_lt_mul` without approximations. `boolWords` enumerates every word of the given length, and `mem_boolWords_iff` certifies completeness.

A single fold per depth computes $(\max C,\max n_{\mathrm{crit}})$ together, discarding rebel words:

| $k$ | Pair | $k$ | Pair |
|---:|---:|---:|---:|
| 0 | (0,0) | 7 | (520,12) |
| 1 | (0,1) | 8 | (1688,130) |
| 2 | (2,3) | 9 | (3376,13) |
| 3 | (4,1) | 10 | (10640,37) |
| 4 | (20,3) | 11 | (21280,17) |
| 5 | (76,16) | 12 | (65888,35) |
| 6 | (152,5) | | |

The value 527345, the maximum over **all** words, is not used: the target requires only non-rebel words. The joint version avoids two traversals and reduced the preview peak from 12.744 GB to 11.139 GB.

## Cyclotomic engine for Level 24

For $A=a^e$ with $a$ odd, if $A\equiv1\pmod{2^k}$, then $2\mid A+1$ and

$$(1-A)(A+1)=1-A^2.$$

It follows that $A^2\equiv1\pmod{2^{k+1}}$. By induction:

$$3^{2^{k-2}}\equiv1\pmod{2^k}\qquad(k\ge3).$$

The case $k=2$ is explicitly refuted. The exponent is not claimed to be the exact order. `wordCorrection_snoc` provides the chronological update used by the engine.

## Overview of the 23 levels

| Level | Actual content |
|---|---|
| 1 — Terras Density | Dyadic prefixes and density reductions |
| 2 — Sublinear Entropy | Binomial entropy and sublinear estimates |
| 3 — Diophantine Rigidity | Cycle equations and Diophantine rigidity |
| 4 — 2-adic Finitary Bridge | 2-adic states and finitary bridges |
| 5 — Frontier Architecture | Constructive reductions at the frontier |
| 6 — Continued Fractions | Correction, continued fractions, and small periods |
| 7 — Penultimate Bridge | Period bounds and the penultimate bridge |
| 8 — Master/Bit-Run Sieve | Architecture and finite sieves |
| 9 — Residue Sieve 256 | Exceptional classes over 256 states |
| 10 — Survivor Tree 16 | Survivor tree and descent |
| 11 — Adaptive Sieve | Adaptive sieves and the refuted linear window |
| 12 — Bit Entropy Potential | Binary potential and conditional drift |
| 13 — Cycle Exclusion | Cycle equations and finite cases |
| 14 — Carry Barrier Isolation | Carry barriers and islands |
| 15 — Multi-Step Dynamics | Multi-step dynamics and barriers |
| 16 — Island/Zero Compensation | Island and zero compensation |
| 17 — Non-Descent Rigidity | Affine identity, words modulo $2^k$, and first descent |
| 18 — Transfer Operator | Preimages, duality, and mixing for $K=4,6$ |
| 19 — Weighted Transfer | Generating function, Chernoff bounds, rank one, and contraction |
| 20 — Finite Support | Truncation, rings, quasi-rebels, and the minimal counterexample |
| 21 — Minimal Counterexample Bridge | Gauss reconstruction, divergence of odd counts, and NonTrapping implications |
| 22 — Contradiction Closure | Dichotomy, double elimination, and conditional closure |
| 23 — Eliminate Oscillating Branch | Euler's formula, even tails, critical thresholds, and the cyclotomic engine |

No row should be read as an unconditional proof of the conjecture.

## Verification

- Source: 3,108 lines, 132,108 bytes; SHA-256 `b6da40eb744a344f7e4c3ac5abca8ed4a8a072f19620dade9e18bb6d26900215`.
- Direct build: **57.35 s**, zero errors or warnings.
- `lake env lean`: **57.05 s**, zero errors or warnings.
- `lake build Collatz`: **8,730 jobs**, **1:00.88**, zero errors or warnings.
- Axioms: **450/450** standard reports, no `sorryAx`.
- Public checks: **50/50**.
- Independent m8 review: **no gap** on the sealed prefix and the 67 new declarations.
- Maximum peak: **11,574,628,352 bytes**, below 13 GB.
- Gate: `proof.md`, `checks/siege-gate.log`.
- Complete table: `VERIFICATION.md`.
- Deterministic manifest: `checks/SHA256SUMS`.
