# Level 10 — Survivor Tree 16

Standalone Lean 4/Mathlib module for two-block algebra, fiber lifting, and the 16-step hierarchical sieve. **It does not prove the Collatz conjecture unconditionally.** The sources of Levels 1–9 were not modified.

## Main files

- `CollatzSurvivorTree16.lean`: complete module, with only `import Mathlib`.
- `proof.md`: Siege status, statements, argument, and corrections.
- `VERIFICATION.md`: build, audits, and actual `#print axioms` table.
- `checks/26-proof.md`: clean copy of the verified argument.
- `work/independent_checks.py`: independent arithmetic audit.
- `work/full_survivor16_table.csv`: all 6,885 literal classes, with two block counts, correction, terminal value, and parity word.
- `work/survivor_tree16_table.csv`: the 4,127 classes of the correct subtree.
- `work/parent_fiber_counts.csv`: the 37 parents and exact number of children per fiber.
- `checks/SHA256SUMS`: manifest of verified files.

## Status conventions

- **[P]**: result proved in ZFC, with no undischarged open premises.
- **[C]**: conditional implication or equivalence, with explicit premises.
- **[H]**: open residual proposition, not inhabited.
- **[X]**: counterexample delimiting an invalid inference.

## Overview of the ten levels

| Level | Actual content | Frontier |
|---|---|---|
| **1 — Terras Density** | Parity prefixes modulo $2^k$, Euler product, and density | [P]; no global pointwise convergence |
| **2 — Sublinear Entropy** | Binomial entropy and sublinear Korec contraction | [P]; does not imply pointwise truth |
| **3 — Diophantine Rigidity** | Böhm–Sontacchi formulas, logarithmic gaps, and cycle rigidity | [P]/[C]/[H] distinguished |
| **4 — 2-adic Finitary Bridge** | 2-adic tower, coherent states, finitary programs, and rational cycles | [P]/[C]; closures with explicit hypotheses |
| **5 — Frontier Architecture** | Constructive reductions, `Nat.size` dynamics, and countermodels | [P] for reductions; [H] for the frontier |
| **6 — Diophantine Continued Fractions** | Affine correction, Legendre and convergents, small periods, and carries | [P]/[C]; open inputs not inhabited |
| **7 — Penultimate Bridge** | Sharp bounds, certificates through period 19, and conditional bridge | [P]/[C]; Carry remains explicit |
| **8 — Master Architecture and BitRunSieve** | Canonical equivalences and finite descent/arrival certificates | [P]/[C]; no global proof |
| **9 — Residue Sieve 256** | 37/219 classes, thresholds 505/130/26, LSB–MSB cage, and explicit residuals | [P]/[C]; closure only from [H] |
| **10 — Survivor Tree 16** | Two-block algebra, 6,885 literal classes, corrected tree 4,127, thresholds 573/3 | This module; closure only from [H] |

The chain is an architecture of reductions and certificates, not a cumulative proof of the [H] hypotheses.

## Two mandatory corrections

### The literal hierarchy is false

`Survives16 x := 11 ≤ cycleOdds x 16` does not imply `Survives8 (x % 256)`. The kernel counterexample is

$$x=73,\qquad S_8=5,\quad S_{16}=11,\quad T^8(73)=71,\quad T^{16}(73)=206.$$

There are **2,758** classes of this kind. Hence reduction over only $37\times256$ fibers cannot describe all 6,885 literal classes.

### The raw count exceeds 9%

$$N_{16}=6885,\qquad \frac{6885}{65536}=10.50567626953125\%.$$

The histogram for $S=0,\ldots,16$ is the binomial sequence

$$1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1.$$

The correct predicate is

$$\mathrm{TreeSurvives16}(x):=\mathrm{Survives8}(x\bmod256)\wedge\mathrm{Survives16}(x),$$

with **4,127** classes, equal to **6.29730224609375%**. The 2,758 differences are exactly the counterexamples to the hierarchy.

## Quantitative sieve comparison

| Stage | Numerator/denominator | Exact percentage |
|---|---:|---:|
| Mod 4 | $1/4$ | $25\%$ |
| Mod $2^8$, Level 9 parents | $37/256$ | $14.453125\%$ |
| Mod $2^{16}$, literal `Survives16` | $6885/65536$ | $10.50567626953125\%$ |
| Mod $2^{16}$, corrected `TreeSurvives16` | $4127/65536$ | $6.29730224609375\%$ |

The subtree reduction is certified over only $37\times256=9472$ fibers. The raw count instead uses 256 chunks of 256 residues: the two sets must not be confused.

## Two-block algebra and fibers

For $T^k(n)$, the module proves

$$\mathrm{cycleOdds}(n,j+k)=\mathrm{cycleOdds}(n,j)+\mathrm{cycleOdds}(T^j n,k),$$

and the composed correction

$$C_{j+k}=3^{S_2}C_j+2^jC_2.$$

On every fiber $n=256q+r$,

$$T^8(256q+r)=3^{S_r}q+T^8(r).$$

The next residue therefore depends on $r$ and $q\bmod256$, namely on $n\bmod65536$. In `ZMod 256`, $3^{64}=1$, and $3^{64-S}$ provides the exact inverse.

## Thresholds and finite base

- **573**: least uniform threshold for the ratio certificate $C/(65536-3^S)$, with maximum $3713600/6487$ at residue 65472; 572 is explicitly insufficient.
- **6636**: coarse bound from $C<3^{16}$ and gap 6487.
- **3**: least threshold for joint non-descent at fixed times `8` and `16`. The only good non-descents at 16 steps are $0,1,2$.
- **2**: least threshold for the different existential `SixteenStepDescentCertificate`. At `n=2`, `k=1` suffices; certificates at `0` and `1` are refuted.

For $n\ge3$, if neither $T^8(n)<n$ nor $T^{16}(n)<n$, then both `Survives8 (n % 256)` and `Survives16 (n % 65536)` hold. This is the subtree, not an implication from `Survives16` alone.

Eight kernel chunks certify every $3\le n<573$ with descent within 64 steps; the maximum first time is 59, at $n=27$.

## The 37 parents and their children

`children` denotes $|\{q \lt 256 \mid \mathrm{Survives16}(256q + r)\}|$.

| # | Parent $r$ | $S_8$ | Children |
|---:|---:|---:|---:|
| 1 | 27 | 7 | 163 |
| 2 | 31 | 6 | 93 |
| 3 | 41 | 6 | 93 |
| 4 | 47 | 6 | 93 |
| 5 | 54 | 6 | 93 |
| 6 | 55 | 6 | 93 |
| 7 | 62 | 6 | 93 |
| 8 | 63 | 6 | 93 |
| 9 | 71 | 6 | 93 |
| 10 | 82 | 6 | 93 |
| 11 | 83 | 6 | 93 |
| 12 | 91 | 6 | 93 |
| 13 | 103 | 7 | 163 |
| 14 | 111 | 6 | 93 |
| 15 | 121 | 6 | 93 |
| 16 | 126 | 6 | 93 |
| 17 | 127 | 7 | 163 |
| 18 | 137 | 6 | 93 |
| 19 | 155 | 6 | 93 |
| 20 | 159 | 7 | 163 |
| 21 | 167 | 6 | 93 |
| 22 | 169 | 7 | 163 |
| 23 | 191 | 7 | 163 |
| 24 | 206 | 6 | 93 |
| 25 | 207 | 6 | 93 |
| 26 | 222 | 6 | 93 |
| 27 | 223 | 6 | 93 |
| 28 | 225 | 6 | 93 |
| 29 | 231 | 6 | 93 |
| 30 | 233 | 6 | 93 |
| 31 | 235 | 6 | 93 |
| 32 | 239 | 7 | 163 |
| 33 | 251 | 6 | 93 |
| 34 | 252 | 6 | 93 |
| 35 | 253 | 6 | 93 |
| 36 | 254 | 7 | 163 |
| 37 | 255 | 8 | 219 |

The total is $28\cdot93+8\cdot163+219=4127$. The transposed-grid proof identifies this sum with `Nat.count TreeSurvives16 65536`, and hence with the actual subtree cardinality.

## Residuals and conditional closure

`HighOddDensityResidue16Conjecture N₀` requires positive critical descent from the current value on the subtree. The literal variant over `Survives16` is exposed separately and restricts to the subtree by projection.

Outside the subtree, the existential certificate at minimum cutoff `2` supplies descent within 16 steps. Inside, [H] applies. With the finite base, this yields `CarryOverflowNonPersistence`, and hence accelerated convergence by well-founded induction. Convergence in turn implies the residual **at every cutoff**, without the former condition `1<N₀`: its logical strength is exactly that of Collatz, without inhabiting the hypothesis. Results valid at cutoff `3` remain available, but are no longer described as the minimum of the existential certificate.

## Verification

- Direct build and complete `lake build`: zero errors and zero warnings.
- **548/548** public `#print axioms` reports; no private declarations.
- Only `propext`, `Classical.choice`, and `Quot.sound`; 8 `simp` attributes and 2 apostrophes included.
- Independent audit of all 65,536 profiles, 9,472 fibers, thresholds, and 570 small cases.
- Siege gate: **PROVED #26**, with `lean`, `model`, and `compute`.
- Swarm `smxyubnc8`: seven accepted solutions; integration completed by the coordinator.
