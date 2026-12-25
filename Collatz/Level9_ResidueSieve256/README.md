# Level 9 — Residue Sieve 256

Standalone Lean 4/Mathlib module for the affine sieve modulo $2^8$, complete classification of residue classes, and LSB–MSB coupling. **It does not prove the Collatz conjecture unconditionally.** The sources of Levels 1–8 were not modified.

## Main files

- `CollatzResidueSieve256.lean`: complete module, with only `import Mathlib`.
- `proof.md`: Siege status, statements, argument, and limitations.
- `VERIFICATION.md`: build, audits, and complete actual `#print axioms` table.
- `checks/25-proof.md`: clean copy of the verified argument.
- `work/independent_checks.py`: independent arithmetic audit.
- `work/residue_table.csv`: all 256 profiles, not only survivors.
- `checks/SHA256SUMS`: manifest of verified files.

## Status conventions

- **[P]**: result proved in ZFC, with no undischarged open premises.
- **[C]**: conditional implication or equivalence, with every premise visible.
- **[H]**: open residual proposition; no inhabitant is constructed.
- **[X]**: counterexample delimiting an invalid inference.

## Overview of the nine levels

| Level | Actual content | Frontier |
|---|---|---|
| **1 — Terras Density** | Accelerated dynamics, parity prefixes modulo $2^k$, Euler product, and density results | [P]; no global pointwise convergence |
| **2 — Sublinear Entropy** | Binomial entropy, Korec contraction, and sublinear decay | [P]; does not imply pointwise truth |
| **3 — Diophantine Rigidity** | Böhm–Sontacchi formulas, logarithmic gaps, and cycle rigidity | [P]/[C]/[H] distinguished |
| **4 — 2-adic Finitary Bridge** | 2-adic tower, coherent states, finitary programs, and rational cycles | [P]/[C]; closures subject to explicit hypotheses |
| **5 — Frontier Architecture** | Constructive reductions, `Nat.size` dynamics, countermodels, and subsequent packages | [P] for reductions; [H] for the frontier |
| **6 — Diophantine Continued Fractions** | Affine correction, Legendre and convergents, small periods, and carry balance | [P]/[C]; open inputs not inhabited |
| **7 — Penultimate Bridge** | Sharp bounds, certificates through period 19, and conditional bridge to Level 8 | [P]/[C]; Carry remains explicit |
| **8 — Master Architecture and BitRunSieve** | Canonical equivalences, master architecture, and finite descent/arrival certificates | [P]/[C]; no unconditional global proof |
| **9 — Residue Sieve 256** | Affine sieve modulo 256, 37/219 classes, thresholds 505/130/26, LSB–MSB cage, and explicit residuals | This module; closure only conditional on [H] |

This chain is an architecture of reductions and certificates: it does not turn the [H] hypotheses of earlier levels into proved results.

## Main Level 9 results

### Affine form and invariance

For $T^k(n)$ and odd-step count $S$, the module proves

$$2^kT^k(n)=3^Sn+C.$$

The parity word, $S$, and $C$ depend only on $n\bmod 2^k$. Moreover, for $j\le k$,

$$T^j(n)\equiv T^j(r)\pmod {2^{k-j}},$$

and exact transport holds:

$$T^k(n)=T^k(n\bmod 2^k)+3^S\lfloor n/2^k\rfloor.$$

The theorem `modular_descent_of_small_odd_count` deduces $T^k(n)<n$ from $3^S<2^k$ and $C<(2^k-3^S)n$. The sharp bound is

$$C\le 2^{k-S}(3^S-2^S).$$

### The three thresholds

| Bound | Meaning |
|---|---|
| **505** | Sufficient, as requested, from the coarse bound $C<3^8$ and gap at least 13; not optimal. |
| **130** | Uniform sharp bound from the ratio $C/(256-3^S)$; maximum $1688/13$ at residue 248. |
| **26** | Least global threshold after finite checking from 26 through 129; at 25, $T^8(25)=26$. |

For $n\ge26$, and hence for $n\ge505$, failure to descend in eight steps implies `Survives8 (n % 256)`. The complete characterization of non-descent uses the 37 residues or the eight exceptions $\{0,1,2,7,9,18,19,25\}$.

### The 37 surviving residues

`Survives8 r` means at least six odd steps out of eight. The following table gives, for every surviving residue, $S$, correction $C$, and $T^8(r)$. All 256 profiles and parity words are in `work/residue_table.csv`.

| # | $r$ | $S$ | $C$ | $T^8(r)$ |
|---:|---:|---:|---:|---:|
| 1 | 27 | 7 | 2903 | 242 |
| 2 | 31 | 6 | 697 | 91 |
| 3 | 41 | 6 | 1087 | 121 |
| 4 | 47 | 6 | 809 | 137 |
| 5 | 54 | 6 | 1850 | 161 |
| 6 | 55 | 6 | 1121 | 161 |
| 7 | 62 | 6 | 1394 | 182 |
| 8 | 63 | 6 | 665 | 182 |
| 9 | 71 | 6 | 977 | 206 |
| 10 | 82 | 6 | 2174 | 242 |
| 11 | 83 | 6 | 1445 | 242 |
| 12 | 91 | 6 | 989 | 263 |
| 13 | 103 | 7 | 2579 | 890 |
| 14 | 111 | 6 | 745 | 319 |
| 15 | 121 | 6 | 1391 | 350 |
| 16 | 126 | 6 | 1330 | 364 |
| 17 | 127 | 7 | 2059 | 1093 |
| 18 | 137 | 6 | 1247 | 395 |
| 19 | 155 | 6 | 925 | 445 |
| 20 | 159 | 7 | 2219 | 1367 |
| 21 | 167 | 6 | 881 | 479 |
| 22 | 169 | 7 | 3389 | 1457 |
| 23 | 191 | 7 | 2123 | 1640 |
| 24 | 206 | 6 | 1634 | 593 |
| 25 | 207 | 6 | 905 | 593 |
| 26 | 222 | 6 | 1490 | 638 |
| 27 | 223 | 6 | 761 | 638 |
| 28 | 225 | 6 | 1607 | 647 |
| 29 | 231 | 6 | 817 | 661 |
| 30 | 233 | 6 | 1151 | 668 |
| 31 | 235 | 6 | 1229 | 674 |
| 32 | 239 | 7 | 2363 | 2051 |
| 33 | 251 | 6 | 1085 | 719 |
| 34 | 252 | 6 | 2660 | 728 |
| 35 | 253 | 6 | 1931 | 728 |
| 36 | 254 | 7 | 4118 | 2186 |
| 37 | 255 | 8 | 6305 | 6560 |

The counts are certified in the kernel both on explicit lists and on `Finset.range 256`: **37 survivors and 219 good classes**. The histogram for $S=0,\ldots,8$ is $1,8,28,56,70,56,28,8,1$.

## LSB–MSB cage

For $s\ge1$, $Nat.size\ x=s$ is equivalent to $2^{s-1}\le x<2^s$. If $x'<x$ remains in the same band, the distance from the lower boundary strictly decreases. The general lemma requires the size-or-value certificate at **every** value in the band: strong induction restarts from the smaller value and produces a positive drop in `Nat.size`, even with intermediate steps that increase size.

`value_descent_chain_forces_size_drop` exposes the numerical-descent-only case. The bounded-gap version gives

$$k\le B\left(n-2^{s-1}+1\right);$$

for one-step descent, `oneStep_value_descent_chain_forces_size_drop` uses $n<2^s=2\cdot2^{s-1}$ and directly obtains $k\le2^{s-1}$.

The $4\leftrightarrow5$ model shows that good events and mere persistence in the band are insufficient: cumulative numerical control is required.

## Residuals and conditional closure

The minimal [H] form requires positive critical descent from every large input whose class survives. It implies `CarryOverflowNonPersistence`; accelerated convergence follows from Carry by well-founded induction. Convergence in turn implies the residual, which therefore has exactly Collatz strength.

The earlier strengthened good-visit/non-growth form is instead **refuted** and is no longer exposed as a hypothesis: at `n=505`, the first step gives `758`, with `Nat.size 505=9` and `Nat.size 758=10`, violating non-growth at time `1`. The theorem `highOddVisitNonGrowth_residue256_refuted` retains only this negative result, with the legacy formula expanded; the four vacuous bridges were removed. `HighOddDensityResidue256Conjecture` remains the module's only open residual frontier.

## Verification

- Direct build and complete `lake build`: zero errors and zero warnings.
- **338/338** public `#print axioms` reports, plus 15 private declarations covered by the build.
- Only `propext`, `Classical.choice`, and `Quot.sound`; 16 `simp` attributes and 3 apostrophes included.
- Independent audit of all 256 profiles, 502 small cases, and counterexamples.
- Siege gate: **PROVED #25**, checked by `lean`, `model`, and `compute`.
