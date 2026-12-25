# Level 14 — Carry Barrier Isolation

Standalone Lean 4.33.1/Mathlib development of the positional cut, the `00` barrier, binary-island semantics, finite potential contraction, and conditional closure to drift. Levels 1–13 remain sealed; no work on Levels 15 or 16 has begun.

## Mathematical status

The module `CollatzCarryBarrier.lean` proves in ZFC, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`:

- positional decomposition of `3*n+1` and `carry_p ∈ {0,1,2}`;
- `double_zero_blocks_carry_cascade`, with the exact high-bit formula;
- `bitIslands n = 0 ↔ n = 0` and the correction `bitIslands n+n%2 = 2*maximalOneRuns n`;
- for every `3 ≤ n < 16384`, a time `1 ≤ k ≤ 15*Nat.size n` with strict decrease in
  `barrierPotential n = Nat.size n+Nat.popCount n+bitIslands n`;
- `collatzConjectures_of_barrierPotentialDrift`, **only** under `UniformNegativeDrift barrierPotential`.

The module does not prove uniform drift, does not prove Collatz, and does not deduce value descent from potential decrease.

## The `00` theorem: meaning and limitation

Let `q=2^p`, `hi=n/q`, `lo=n%q`, `c=(3*lo+1)/q`, and `r=(3*lo+1)%q`. The positional formula is

$$3n+1=(3hi+c)q+r,\qquad c\le2.$$

If `n` is odd, `p≥1`, and `(n/q)%4=0`, writing `hi=4u` yields

$$3n+1=2^{p+2}(3u)+(c2^p+r),\qquad c2^p+r<2^{p+2}.$$

Hence `(3hi+c)/4=3u`, and for every `j≥p+2`,

$$(3n+1).testBit(j)=(3u).testBit(j-(p+2)).$$

The corollary `double_zero_high_testBit_independent` compares two inputs with the same `u`: their high bits coincide even if their low residues differ. This is the precise local meaning of “the carry does not cross the barrier.”

It is not a theorem about the entire accelerated orbit. At `p=2`, 17 and 19 satisfy the premises and have the same high quotient in the first affine step, but at accelerated time two they equal 13 and 44 respectively, with different bit 5. An accelerated odd step also includes division by two and therefore requires new premises at every iteration.

## Islands, transitions, and potential

The local definition required in this toolchain is

```lean
def Nat.popCount (n : Nat) : Nat := n.bits.count true
```

and `bitIslands n := Nat.popCount (n ^^^ (n >>> 1))`. The latter is the weight of the Gray word, namely the number of transitions between adjacent bits, including the transition from the most significant bit to implicit zero. **It does not generally coincide with the number of maximal one-runs.** If `r=maximalOneRuns n`, the theorem proves

$$bitIslands(n)+(n\bmod2)=2r.$$

Thus `t=2r` for even `n` and `t+1=2r` for odd `n`. The pointwise XOR/`testBit` formula, recurrences for `2n` and `2n+1`, `t≤2*popCount n`, and `t≤Nat.size n` are also proved.

The finite potential selected after the audit is `P=size+popCount+bitIslands`. `popCount` alone fails at 4 and `bitIslands` alone fails at 3, for every time, because the initial value is 1 and every positive orbit maintains value at least 1. These obstructions and the `5→8` counterexample are formalized in the independent modules under `work/integration/audits/`; the mandatory `27→31` witness shows in the main module that a decrease in `P` does not imply a decrease in value.

## Finite certificate and mandatory cases

The theorem `finite_barrier_contraction_below_16384` uses 127 consecutive chunks: 125 with 129 witnesses and 2 with 128, for 16,381 inputs in total. Every chunk is checked by the ordinary kernel; neither `native_decide` nor monolithic evaluation of the interval is used. `checkChunk_sound`, `ChunkValid.in_range`, `ChunksValid.in_range`, and `totalLength_allChunks` prove correctness and coverage. Minimality of the times is external audit data, not a premise of the theorem.

| Input | `(size,popCount,bitIslands)` | Initial `P` | First time in audit | Value | New `P` |
|---:|---|---:|---:|---:|---:|
| 19 | `(5,3,3)` | 11 | 4 | 11 | 10 |
| 27 | `(5,4,3)` | 12 | 3 | 31 | 11 |
| 850 | `(10,5,8)` | 23 | 1 | 425 | 21 |

The Lean theorems `test_19`, `test_27`, and `test_850` certify the respective witnesses. The CSVs preserve all 75, 75, and 150 positive candidate times, in addition to time zero. The maximum first time in the audit is 105 at 13449, with `P:29→24`; the maximum value reached across the 3,194,850 records is 13,557,212 at `(n,k)=(9663,26)`.

The conditional closure uses strong induction on the natural value of the potential. An accelerated step is simulated by one standard step if `n` is even and by two standard steps if it is odd; therefore accelerated convergence to 1 implies standard convergence. The finite certificate **does not** provide the global premise `∀n≥3` required by this implication.

## Overview of the fourteen levels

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
| 13 — Cycle Exclusion | Unimodal/multi-peak equations, `K≤32`, descent through 65,535 | `r≤64`; general one-peak case not closed |
| 14 — Carry Barrier Isolation | Cut, `00` barrier, islands, finite contraction, and closure to drift | Global drift not inhabited; no proof of Collatz |

## Verification and documents

- Direct compilation: PASS, 175.28 seconds; `lake build Collatz`: 8,721 jobs; `lake build`: 8,733 jobs; zero errors or warnings.
- Installed audit: **352/352** `#print axioms` reports, standard axioms only; five `simp` attributes, zero private declarations, and zero apostrophes.
- `VERIFICATION.md`: complete actual axiom table, attributes, and source lines.
- `proof.md`: mathematical argument and Siege gate result.
- `checks/SHA256SUMS`: deterministic artifact manifest.
- `work/integration/`: frozen components, hash-pin assembler, data, and standalone replay.
- `work/independent_checks.py`: separate coordinator audit, not Lean-certified.

The bibliographic source consulted only for general context is Jeffrey C. Lagarias, [*The 3x+1 Problem: An Overview*](https://arxiv.org/abs/2111.02635). No external theorem is used in the proof of potential or drift; the module statements are self-contained.
