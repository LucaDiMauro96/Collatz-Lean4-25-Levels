# Level 20 — Finite Support Truncation

## Status: `PROVED #10`

`CollatzFiniteSupportTruncation.lean` is installed and verified with only `import Mathlib`, zero errors or warnings, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` across **286/286 declarations**.

Finite support and shells, quasi-rebel capture, all 78 intersections `FiniteSupportShell L k ∩ RebelSet k` for $1\le L\le k\le12$, shell decomposition, and the conditional minimal counterexample are proved. No hidden residual hypotheses and no global Collatz claim.

## Finite support and shells

For $L\le k$:

$$|\{x \in \mathrm{Fin}(2^k) : x.\mathrm{val} \lt 2^L\}| = 2^L,$$

with equivalence between support and vanishing of bits from $L$ onward. For $L\ge1$, the shell

$$2^{L-1}\le x.val<2^L$$

has cardinality $2^{L-1}$. If `Nat.size n = L`, then $2^{L-1}\le n<2^L$, and the canonical projection belongs to the shell. The case $L=0$ is separate: the shell is empty and does not have cardinality 1.

Positive shells and the zero residue partition `Fin (2^k)`. This provides the decomposition used for `RebelCount`.

## Quasi-rebel capture

Let $S=cycleOdds(n,k)$ and $C=cycleCorrection(n,k)$. The identity is

$$2^kT^k(n)=3^S n+C,\qquad C\le(3^S-2^S)2^{k-S}.$$

If `Nat.size n = L`, $L\ge2$, and $n\le T^k(n)$:

- for $3^S\le2^k$, we obtain $(2^k-3^S)n\le C$ and use $2^{L-1}\le n$;
- for $2^k<3^S$, the inequality follows from nonnegativity.

Therefore

$$2^k2^{L-1}\le3^S2^{L-1}+(3^S-2^S)2^{k-S}.$$

`QuasiRebelSet L k` is defined by exactly this inequality. For $k\ge L$, the residue of $n$ belongs to `FiniteSupportShell L k ∩ QuasiRebelSet L k`.

This is not the same as `RebelSet`: the module also contains the explicit example `quasiRebel_not_rebel_example`. The inequality alone provides neither decay nor cycle exclusion.

## The 78 intersections and decomposition

All 78 pairs are certified individually by the kernel. The external totals are:

| $k$ | RebelCount | $k$ | RebelCount |
|---:|---:|---:|---:|
| 0 | 1 | 7 | 29 |
| 1 | 1 | 8 | 37 |
| 2 | 1 | 9 | 130 |
| 3 | 4 | 10 | 176 |
| 4 | 5 | 11 | 562 |
| 5 | 6 | 12 | 794 |
| 6 | 22 | | |

The 30 empty intersections are:

```text
(1,2)
(1,4), (2,4)
(1,5), (2,5)
(1,6), (2,6)
(1,7), (2,7), (3,7)
(1,8), (2,8), (3,8), (4,8)
(1,9), (2,9), (3,9), (4,9)
(1,10), (2,10), (3,10), (4,10)
(1,11), (2,11), (3,11), (4,11)
(1,12), (2,12), (3,12), (4,12)
```

Direct evaluation of `Fin 4096` exceeded the budget. The final method uses `List.range'` and `List.countP` on natural values. The theorem `shellRebel_inter_card_eq_natCount` proves one general equivalence between that computation and the intersection cardinality, via `List.Nodup.card_eq_countP` and `Finset.card_bij`. All 78 pairs are then transferred to finsets without `native_decide`.

The proved decomposition is

$$R_k = (\text{if } 2^k \le 1 \text{ then } 1 \text{ else } 0) + \sum_{L \in [1,k]} |\mathrm{Shell}_{L,k} \cap \mathrm{RebelSet}_k|.$$

At $k=0$, the exceptional term is 1 and the sum is empty; for $k\ge1$, zero is not rebel.

## Minimal counterexample

`IsMinimalCounterexample n` requires $n\ge3$, no positive descent, and positive descent for every smaller $m\ge3$.

Given an initial `NeverReachesOne n` with $n\ge3$, `Nat.find` produces a minimum `n*`:

- if an endpoint is at least 3, the tail is a smaller non-reaching witness, contradicting minimality;
- if the endpoint is 1 or 2, the initial value reaches 1, a contradiction.

Thus `n*` never descends. For $k\ge Nat.size(n*)$ it belongs to `Shell ∩ QuasiRebelSet`; if moreover $2^k\le3^S$, it belongs to `Shell ∩ RebelSet`. Existence of the minimum is conditional on the initial witness and is not asserted unconditionally.

## Overview of the twenty levels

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

No row should be read as a proof of the Collatz conjecture.

## Verification

- Direct build: PASS, 23.77 s.
- `lake build Collatz`: PASS, **8,727 jobs**, 27.41 s.
- Axioms: **286/286** standard reports.
- Public checks: **25/25** in `checks/KeyStatements.lean`.
- Certified intersections: **78/78**; empty intersections: **30/30**.
- Maximum peak: **8,641,265,664 bytes**, below 12 GB.
- Maximum baseline overhead: **1,728,864,256 bytes**.
- Static audit: `checks/static-audit.json` = PASS.
- Details and complete table: `VERIFICATION.md`.
- Mathematical status and gate: `proof.md` and `checks/siege-gate.log`.
- Deterministic manifest: `checks/SHA256SUMS`.
