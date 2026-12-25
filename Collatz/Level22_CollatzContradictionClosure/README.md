# Level 22 — Collatz Contradiction Closure

## Status: `PROVED #9`; conditional closure, two frontiers OPEN

`CollatzContradictionClosure.lean` is installed in the `Collatz` library, imports only `Mathlib`, and builds with zero errors or warnings. All **383/383 declarations** have actual `#print axioms` reports containing only `propext`, `Classical.choice`, and `Quot.sound`.

The master theorem is:

$$\text{FiniteSupportNonTrapping}\to\text{OscillatingNonCompensation}\to
\forall n\ge1,\ \mathrm{ReachesOne}(n).$$

**This is not an unconditional proof of Collatz.** Both premises remain explicit and open. They are neither introduced as axioms, hidden in structures, nor deduced from finite data.

## Dichotomy and branch elimination

For a hypothetical minimal counterexample $n^*$, `minimal_counterexample_dichotomy` unconditionally proves one of two alternatives:

1. `DefinitiveRebelBranch n*`: from a cutoff at least `Nat.size n*`, every parity word is rebel;
2. `CompensatedOscillatingBranch n*`: above every cutoff there is a time with $3^{S_k}<2^k$ and $(2^k-3^{S_k})n^*\le C_k$.

The dichotomy follows from excluded middle and the affine lower bound for the minimal counterexample. It requires neither NonTrapping nor NonCompensation.

If `FiniteSupportNonTrapping` holds, the first branch is impossible: at $k=\max(K_0,K_1)$ the word is rebel, but Gauss reconstruction gives $R(parityWord(n^*,k))=n^*$ in shell $L=Nat.size(n^*)$, exactly the configuration excluded by NonTrapping.

The second branch is excluded by the explicit premise `OscillatingNonCompensation`. Hence no minimal counterexample exists under the two frontiers. For the Collatz closure, a possible non-reaching $n\ge3$ produces a minimal counterexample through `Nat.find`: endpoint 1/2 would imply arrival at 1, while a smaller endpoint ≥3 would be a smaller non-reaching witness. Cases $n=1,2$ are direct; zero is excluded from the final quantifier.

## Kernel certificate for $1\le n\le4096$

The function `reachesOneFuel` traverses each orbit only once. Fuel 150 inspects exactly times $0,\dots,150$; inductive soundness constructs a `ReachesOne` witness, with a variant also supplying $k\le150$.

Sixteen separate certificates, one for each `List.range' start 256` with `start=1,257,\dots,3841`, cover all 4,096 inputs using ordinary `decide` and `List.all_eq_true`. Hence:

$$n^* \ge 4097,\quad Nat.size(n^*) \ge 13.$$

The maximum accelerated time is **150**, uniquely for **3711**, externally confirmed by two algorithms and 24,571 boundary comparisons. The kernel also certifies that fuel 149 fails and fuel 150 succeeds on 3711. The naive scan recomputing every orbit for every time was abandoned after reaching 13 GB; the final version uses fuel and separate blocks.

## Non-vacuous finite compatibility

The effectively certified cutoffs are:

| Shell | Cutoff | Certified exclusion |
|---:|---:|---|
| $L=2$ | $K_1=4$ | $4\le k\le12$ |
| $L=3$ | $K_1=7$ | $7\le k\le12$ |
| $L=4$ | $K_1=8$ | $8\le k\le12$ |

The List/Nat tables and semantic equivalence to `Finset` exclude every rebel word in the indicated shells. For every $5\le L\le12$, `gaussRebelWordSet L 12 ≠ ∅`: hence no cutoff ≤12 empties these shells throughout the window. The independent audit verifies that all 36 pairs $5\le L\le k\le12$ are positive. Cutoff 13 would be vacuous only and is not presented as evidence.

`FiniteSupportCompatibilityThrough12` contains these finite facts. **It is not a proof of global truth or consistency of NonTrapping or NonCompensation.** The second frontier remains asymptotic on large $n$; the small certificate only eliminates minimal counterexamples below 4097.

## Architecture of the 22 levels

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
| 20 — Finite Support | Truncation, shells, quasi-rebels, and the minimal counterexample |
| 21 — Minimal Counterexample Bridge | Gauss, divergence of odd counts, words, and NonTrapping implications |
| 22 — Contradiction Closure | Dichotomy, double elimination, conditional closure, and finite certificates |

No row should be read as an unconditional proof of the conjecture.

## Verification

- Source: 2,509 lines, 105,217 bytes; SHA-256 `f815606575a3eb1107439d7f68a328c744a862bc4dfcb3231c5b4ef4813bef32`.
- Direct build: **46.26 s**, peak **8.846 GB**.
- `lake env lean`: **49.24 s**, peak **8.848 GB**, zero errors or warnings.
- `lake build Collatz`: **8,729 jobs**, **51.18 s**, zero errors or warnings.
- Axioms: **383/383** standard reports, no `sorryAx`.
- Public checks: **40/40**; additional adversarial examples: PASS.
- Independent m8 review: no gap on the clean proof; swarm **8/8** accepted.
- Certificates: **16/16** blocks; Gauss tables **78/78**; finite cutoffs and obstructions included.
- Final maximum peak: **8,847,908,864 bytes**, below 13 GB.
- Gate and argument: `proof.md`, `checks/siege-gate.log`.
- Details and complete table: `VERIFICATION.md`.
- Deterministic manifest: `checks/SHA256SUMS`.
