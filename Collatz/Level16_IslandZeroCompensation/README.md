# Level 16 — Island/Zero Compensation

## Status: literal objective refuted, case B certified

The module `CollatzIslandCompensation.lean` is standalone with only `import Mathlib`. The joint literal objective is **REFUTED**: universal compensation between island growth and zero growth, and the descent/prefix-shortening disjunction, are false. The kernel proves both the refutations and the corrected mathematical replacements, using only `propext`, `Classical.choice`, and `Quot.sound`.

Case A — a global invariant closing drift — **has not been obtained**. Case B is instead certified by finite counterexamples. No global drift is inhabited and unconditional Collatz convergence is not asserted: convergence implications explicitly retain their global premises.

## 1. Structural bounds and internal double zeros

The canonical definitions are

$$zeroBits(n)=Nat.size(n)-Nat.popCount(n),\qquad
I(n)=Nat.popCount(n\mathbin{\mathtt{ XOR }}(n\gg1)).$$

For every natural number, the module proves the sharp forms

$$I(n)+n.bodd.toNat\le 2\,Nat.popCount(n),$$
$$I(n)\le 2\,zeroBits(n)+n.bodd.toNat.$$

Hence $I(n)\le2\,zeroBits(n)+1$, stronger than the requested bound with $+2$. Exact parity `bitIslands_mod_two`, pointwise semantics `testBit_transition`, and sharpness examples 21 and 42 are also included.

The proved pigeonhole is stronger than requested:

$$n\ne0\land zeroBits(n)\ge I(n)\implies
\exists p<Nat.size(n),\ (n/2^p)\%4=0.$$

The version with $zeroBits\ge I+1$ is the corollary `exists_internal_double_zero`. The constraint $p<Nat.size(n)$ excludes implicit zeros beyond the MSB; `double_zero_at_size` separately shows the vacuous external position. Nonzeroness and hypothesis strength are checked by explicit counterexamples.

## 2. Compensation: exact identity, not guaranteed zero growth

All differences are in `Int`. For every pair of naturals:

$$\Delta P=\Delta zeroBits+2\Delta popCount+\Delta I,$$
$$\Delta R_w=w\Delta zeroBits+(w+2)\Delta popCount+\Delta I.$$

These identities are the valid replacement for the claimed compensation; they do not imply that `zeroBits` increases. At $35\to53$, $I:3\to5$, $Z:3\to2$, $P:12\to15$, and $R_3:27\to31$. The other five kernel counterexamples are 67, 71, 131, 135, and 143.

Among the 16 Level 15 GrowthWitness cases, those with $\Delta I=+2$ are exactly $(r,e)=(1,1),(2,3),(3,1)$, with $\Delta Z=0,-3,+1$. The first two also refute the version restricted to GrowthWitness.

### Correction of case $(r,e,m)=(1,4,116507)$

The correct orbit is

$$233013\to349520\to174760\to87380\to43690\to21845.$$

| Quantity | 233013 | 21845 |
|---|---:|---:|
| `Nat.size` | 18 | 15 |
| `Nat.popCount` | 10 | 8 |
| `bitIslands` | 9 | 15 |
| `zeroBits` | 8 | 7 |
| `barrierPotential` | 37 | 38 |
| `regPotential 3` | 83 | 76 |

Thus $\Delta I=+6$, $\Delta Z=-1$, $\Delta P=+1$, and $\Delta R_3=-7$. The previously circulated values $I:7\to17$, $Z:7\to9$, $P:34\to44$, and $R_3:78\to89$ are formally refuted.

## 3. Prefix above the first `00`: erosion of the candidate invariant

`internalDoubleZeroPrefix` returns the bits strictly above the first internal `00` in MSB-first reading. The `Option` type distinguishes absence of a double zero (`none`) from an empty prefix (`some []`). `prefixShortens` requires both prefixes to exist and the second to be strictly shorter.

The disjunction “descent of $R_3$ or prefix shortening” fails exactly at the five GrowthWitness cases

$$(2,1),\ (2,2),\ (3,1),\ (4,1),\ (4,2).$$

At $(2,2,33)$, $131\to74$, potential remains $33\to33$ and prefix `[true]` remains unchanged. The stronger counterexample $79\to202$ gives $R_3:34\to38$, prefix length $1\to2$, and value $1\to3$. Hence erosion does not depend on the `none` convention.

## 4. Even steps and conditional Lyapunov closure

For even `n` with `n/2≠0`:

$$R_w(n/2)+w+(n/2)\%2=R_w(n).$$

The decrease is therefore `w` or `w+1`. For `w≥3`, the weak consequence “at least `w-1≥2`” is proved; exact equality with `w-1` is false, as shown by `n=4,w=3`.

`BoundedPotentialDrop` quantifies over every `n≥3` and requires a positive decrease within `c\,Nat.size(n)`. From this explicit premise, strong induction on potential proves accelerated convergence; simulating every accelerated step with one or two standard steps proves ordinary convergence. No inhabitant of `RegularizedPotentialDriftHypothesis` is constructed.

## 5. Finite certificate for `regPotential 3`

`RegWorks c` means that every `3≤n<65536` admits a strict decrease in `R_3` at a positive time `k≤c\,Nat.size(n)`.

The main module directly contains:

- `finite_reg_c13 : RegWorks 13`;
- `finite_reg_c12_refuted : ¬ RegWorks 12`;
- `finite_reg_c13_isLeast : IsLeast {c | RegWorks c} 13`;
- `reg_n27_first_drop` and `reg_n31_first_drop`.

The certificate uses 256 balanced chunks: 253 witnesses in the first and 256 in each of the other 255, for 65,533 inputs. Every witness uses ordinary `decide`; final dispatch has 256 branches, with neither monolithic enumeration nor `native_decide`.

The independent Python audit establishes that $c=12$ fails exactly at 27 and 31; the first decreases occur at $k=64$ and $k=61$ respectively, both toward 20 with $R_3:26\to23$. The maximum ratio is $64/5=12{,}8$ at 27, and the maximum first time is 132 at 45127. Minimality of all first times in the CSV is external evidence; Lean certifies the full finite bound and minimality of the constant, as well as dedicated earliestness of 27 and 31. None of this implies a global bound or Collatz.

## Overview of the sixteen levels

| Level | Actual content | Frontier |
|---|---|---|
| 1 — Terras Density | Dyadic prefixes, Euler product, density | No global convergence |
| 2 — Sublinear Entropy | Binomial entropy and sublinear contraction | Does not imply pointwise truth |
| 3 — Diophantine Rigidity | Cycle equations and logarithmic gaps | Distinct open hypotheses |
| 4 — 2-adic Finitary Bridge | 2-adic states and finitary programs | Conditional bridges |
| 5 — Frontier Architecture | Constructive reductions and `Nat.size` | Explicit frontier |
| 6 — Continued Fractions | Correction, Legendre, small periods | Open inputs not inhabited |
| 7 — Penultimate Bridge | Sharp bounds and periods through 19 | Conditional Carry |
| 8 — Master/Bit-Run Sieve | Equivalences and finite certificates | No global proof |
| 9 — Residue Sieve 256 | 37 survivors out of 256 | Closure only from explicit hypotheses |
| 10 — Survivor Tree 16 | 4,127 parents out of 65,536 | Conditional closure |
| 11 — Adaptive Sieve | 559690 classes and adaptive runs | Linear window not inhabited |
| 12 — Bit Entropy Potential | Hamming, runs, and potential | Window refuted; conditional drift |
| 13 — Cycle Exclusion | Cycle equations, $K\le32$, descent | General case open |
| 14 — Carry Barrier Isolation | `00` barrier, islands, and finite potential | Global drift not inhabited |
| 15 — Multi-Step Dynamics | Correct laws, blocks, barriers, finite $c=13$ | Literal objective refuted |
| 16 — Island/Zero Compensation | Sharp bounds, prefixes, finite $R_3$ | Case B; no global invariant |

## Verification and reproduction

- Source SHA-256: `fb42f1eb177393325ef2a1396fb86f498005b385c05cdfd586b0f95b62a7ebef`.
- Integrated swarm build: PASS in 1463.63 seconds, zero errors or warnings, 423/423 standard reports.
- Installed direct build: `checks/module-direct.log` and `checks/module-direct.time`.
- Lake build: `lake build Collatz` PASS with 8,723 jobs; `lake build` PASS with 8,735 jobs; zero errors or warnings.
- Installed audit: `checks/release/Axioms.lean`, `checks/release/axioms.log`, and the complete table in `VERIFICATION.md`.
- Certificate/data: `work/integration/`, with assembler, components, CSVs, audits, and original manifest.
- Complete manifest: `checks/SHA256SUMS`, generated twice and verified.
- Mathematical status and gate: `proof.md`, `checks/siege-gate.log`.

The combined compilation requires approximately 14.2 GB peak memory: on this VM it should be run alone, without other concurrent Lean builds.
