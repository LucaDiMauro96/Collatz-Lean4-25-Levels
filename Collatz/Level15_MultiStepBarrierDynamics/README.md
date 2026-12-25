# Level 15 — Multi-Step Barrier Dynamics

## Status: literal objective refuted, corrected mathematics proved

The module `CollatzBarrierDynamics.lean` is standalone with only `import Mathlib`. The joint literal objective is **REFUTED**: some requested identities are false. The corrected formulas, refutations, `00` barriers, block classification, and finite certificate are instead proved in ZFC using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

No global drift is inhabited and unconditional Collatz convergence is not asserted. Convergence appears only as a conditional conclusion from explicit hypotheses.

## 1. Even steps: the parity correction

The canonical definitions are `Nat.popCount n := n.bits.count true`, `bitIslands n := Nat.popCount (n ^^^ (n >>> 1))`, and `barrierPotential n := Nat.size n+Nat.popCount n+bitIslands n`.

For `n=2m`, the correct laws are

$$I(n/2)+(m\bmod2)=I(n),\qquad P(n/2)+1+(m\bmod2)=P(n),$$

where the second requires `m≠0`. Hence:

- if `n%4=0`, `I(n/2)=I n` and `P(n/2)+1=P n` (for `n≠0`);
- if `n%4=2`, `I(n/2)+1=I n` and `P(n/2)+2=P n`.

Universal invariance and universal decrease by 1 are false already at `n=2`: `I2=2`, `I1=1`, `P2=5`, and `P1=3`.

For `e≥1`, `2^e∣n`, and nonzero quotient, the correct telescoping is

$$P(n/2^e)+e+(n/2^e\bmod2)=P n.$$

Omitting the parity term is equivalent to requiring the final quotient to be even. If it is odd, the decrease is `e+1`. The minimal counterexample is `n=2,e=1`.

## 2. Odd runs and blocks

For `r≥1` and `Odd m`, the first added 1 bit creates a transition; subsequent bits extend the same run. Hence

$$I(2^rm-1)=I(m-1)+1,$$

not `+2`. The module also proves `popCount(2^rm-1)=popCount(m-1)+r`, `size(2^rm-1)=size(m-1)+r`, and

$$P(2^rm-1)=P(m-1)+2r+1.$$

The requested `+2` law is refuted for every admissible pair; in particular, `I(2^r-1)=1`.

For every `r,m`, even without `Odd m`, the orbit satisfies `acceleratedOrbit(2^r*m-1) r=3^r*m-1`. If `2^e∣3^r*m-1`, the next block gives

$$acceleratedOrbit(2^rm-1,r+e)=(3^rm-1)/2^e.$$

Block potential again uses the parity of the quotient:

$$P(N/2^e)+e+(N/2^e\bmod2)=P(N),\qquad N=3^rm-1.$$

The actual difference `blockPotentialChange` is in `Int`, without truncated natural subtraction:

$$\Delta P=P(N)-P(m-1)-(2r+e+1+(N/2^e\bmod2)).$$

`blockPotentialChange_sign` provides the exact growth/zero/decrease test.

### The sixteen blocks `1≤r,e≤4`

| r | e=1 | e=2 | e=3 | e=4 |
|---|---:|---:|---:|---:|
| 1 | 1 | 3 | 3 | 11 |
| 2 | 1 | 1 | 1 | 9 |
| 3 | 1 | 3 | 3 | 3 |
| 4 | 1 | 1 | 1 | 1 |

For `m>0`, these are the unique residues modulo `2^e` giving the required divisibility. **They do not determine the sign of `ΔP`:** 48 kernel witnesses show that every residue admits growth, equality, and decrease. The correct replacement is the threshold test, not a partition by residue. The `m=0` case explicitly preserves the truncated-subtraction anomaly.

## 3. `00` barriers

`hasDoubleZeroAt n p := (n/2^p)%4=0`. For every `n`,

$$hasDoubleZeroAt(n/2,p)\iff hasDoubleZeroAt(n,p+1),$$

so halving shifts the barrier and the `Even n` hypothesis is redundant. Moreover, `n%8=0` is equivalent to having barriers at cuts 0 and 1.

The module distinguishes internal zeros from implicit zeros beyond the most significant bit: divisibility by `2^(p+2)` is sufficient but not necessary. Persistence at the same position and monotonicity are refuted at `n=4,p=0`; only exact shift laws are asserted.

## 4. Finite certificate: `c=12` is false, `c=13` is optimal on the interval

At `n=31`, `size=5`, and `P=11`: no `1≤k≤61` decreases `P`, while `acceleratedOrbit 31 62=10` and `P(10)=10`. Hence `12*size 31=60` is insufficient.

The main module directly contains:

- `finite_c13`: for every `3≤n<65536`, there exists `k∈[1,13*size n]` with `P(acceleratedOrbit n k)<P n`;
- `finite_c13_isLeast`: every natural constant valid over the entire interval is at least 13.

The proof uses 256 ordinary chunks: the first with 253 witnesses and the others with 256, for 65,533 inputs. Every chunk checks bound and decrease with `decide`; final dispatch on `n/256` is not monolithic global evaluation and does not use `native_decide`.

The Python and C++ audits reproduce every row and externally establish minimality of every supplied time: `c=12` fails only at 31, the maximum ratio is `62/5`, and the maximum first time is 133 at 45127. These data imply neither a global `c=13` bound nor Collatz.

## 5. Drift and conditional closure

`BoundedBarrierPotentialDrop c` quantifies over **all** `n≥3`. From that hypothesis, strong induction on `P` proves accelerated convergence; simulating every accelerated step with one or two standard steps yields ordinary convergence.

The Level 12 predicate is separate: `bitPotential α β n=α*size n+β*popCount n`, without `bitIslands`. Both conjectures also follow conditionally from that weighted drift.

At `27→31` in three steps, `P` decreases 12→11, but size remains 5 and popCount increases 4→5: every Level 12 potential with `β>0` increases by `β`. This refutes direct reuse of the same witness, not every possible global implication. No unproved implication from drift of `P` to the Level 12 predicate is asserted.

## Overview of the fifteen levels

| Level | Actual content | Frontier |
|---|---|---|
| 1 — Terras Density | Dyadic prefixes, Euler product, density | [P]; no global convergence |
| 2 — Sublinear Entropy | Binomial entropy and sublinear contraction | [P]; does not imply pointwise truth |
| 3 — Diophantine Rigidity | Cycle equations, logarithmic gaps | [P]/[C]/[H] distinguished |
| 4 — 2-adic Finitary Bridge | 2-adic states and finitary programs | Conditional bridges |
| 5 — Frontier Architecture | Constructive reductions and `Nat.size` | Explicit frontier |
| 6 — Continued Fractions | Correction, Legendre, small periods | Open inputs not inhabited |
| 7 — Penultimate Bridge | Sharp bounds and periods through 19 | Conditional Carry |
| 8 — Master/Bit-Run Sieve | Equivalences and finite certificates | No global proof |
| 9 — Residue Sieve 256 | 37 survivors out of 256 | Closure only from [H] |
| 10 — Survivor Tree 16 | 4,127 parents out of 65,536 | Conditional closure |
| 11 — Adaptive Sieve | 559690 classes, adaptive runs | Linear window not inhabited |
| 12 — Bit Entropy Potential | Hamming, runs, and potential | Window refuted; conditional drift |
| 13 — Cycle Exclusion | Cycle equations, `K≤32`, descent | `r≤64`; general case open |
| 14 — Carry Barrier Isolation | `00` barrier, islands, `P` through 16383 | Global drift not inhabited |
| 15 — Multi-Step Dynamics | Correct laws, blocks, barriers, `c=13` through 65,535 | Literal objective `REFUTED`; global drift open |

## Verification

- Direct compilation: PASS in 1178.90 seconds; `lake build Collatz`: 8,722 jobs; `lake build`: 8,734 jobs; zero errors or warnings.
- Installed audit: **418/418** `#print axioms` reports with standard axioms only; 15 declarations with attributes, zero apostrophes, and 2 private declarations covered by the build.
- `VERIFICATION.md`: 418 actual `#print axioms` reports, attributes, and source lines.
- `proof.md`: proofs, refutations, and gate status.
- `checks/SHA256SUMS`: deterministic artifact manifest.
- `work/integration/`: frozen components, assembler, data, and standalone replay.

The combined compilation is resource-intensive: the original standalone replay took 1217.07 seconds and peaked at 14.72 GB. On this 15 GiB VM it must be run without other concurrent compilations.
