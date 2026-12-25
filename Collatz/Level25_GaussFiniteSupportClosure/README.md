# Level 25 — Gauss Finite Support Closure

## Status: `PROVED #11`; dynamic FSNT and NoCompWindow OPEN

`CollatzGaussClosure.lean` is the final standalone module of the tower. It imports only `Mathlib`, uses the namespace `CollatzGaussClosure`, and builds with zero errors or warnings. It contains **644 declarations**, of which **141 are new** after the renamed sealed Level 24 base; all have actual `#print axioms` reports containing only `propext`, `Classical.choice`, and `Quot.sound`.

The master theorem is:

$$\text{FiniteSupportNonTrappingDynamic}\to\text{NoCompensatedDropWindow}\to
\forall n\ge1,\ \mathrm{ReachesOne}(n).$$

Both premises remain explicit and open. `FiniteSupportNonTrappingDynamic` is proved equivalent to Level 24 FSNT, but this equivalence proves neither form. No unconditional proof of Collatz is asserted.

## Prefix coherence [P]

`gaussCanonicalResidue_append_eq_self_iff` characterizes residue stationarity on `w₀ ++ w₁` through the parity word of the orbit translated by `w₀.length` steps. The proof uses reverse induction on the suffix: it first forces prefix stationarity through congruence and canonical bounds, then identifies the last bit with the `snoc_eq_self_iff` law.

The associated toolkit proves `R(parityWord n k)=n % 2^k`, equivalence between equal words and congruence modulo `2^k`, injectivity below `2^k`, additive word decomposition, and affine transport over every lift.

## Uniform suffix escape [P]

The additive cap `cycleCorrection n k + 2^k ≤ 3^k` and the affine identity give

$$2^k(T^kn+1)\le3^k(n+1).$$

A suffix `replicate m true` forces `2^m ∣ T^{k₀}N+1`. If `N<2^L`, then `2^{k₀+m}≤2^{2k₀+L}`, impossible for `m ≥ k₀+L+1`. Hence the residue is at least `2^L`. `uniform_suffix_all_true_escape` obtains the requested threshold `m ≥ 3k₀+L+2` as a corollary.

The strong threshold is optimal: with empty prefix and `m=L`, residue `2^L-1` lies in band `L`. The proof does not use the false inference `R(w₀)=R(w₀++w₁)`, which is explicitly refuted by `w₀=[]` and `w₁=TT`.

## Periodic rigidity [P]

For the four blocks

| Block | Constant `d` |
|---|---:|
| `[true,true]` | 1 |
| `[true,true,false]` | 5 |
| `[true,false,true]` | 7 |
| `[false,true,true]` | 10 |

every prefix of length $k$ satisfies

$$2^k\mid gaussCanonicalResidue(w)+d.$$

The law follows from the correction append formula, additive induction `C(u^t)+d2^{t|u|}=d9^t`, and coprime cancellation. If `d≤2^k`, then `R(w)+d=2^k`; if `2^L+d≤2^k`, then `R(w)≥2^L`, and band `L` is excluded. `periodic_rebel_word_escape_p2_p3` exposes this uniform closure.

Full repetitions are rebel; some partial prefixes are not and are retained as adversarial certificates. The four tables through `k=12` are proved in the kernel with uniform formulas or modular uniqueness and explicit quotients, without `native_decide`.

## FSNT equivalence [P] and OPEN frontiers

`finiteSupportNonTrapping_iff_no_rebel_orbit` proves that FSNT is equivalent to:

$$\forall L\ge13,\ \exists K_1\ge L,\ \forall n\in[2^{L-1},2^L),\
\forall k\ge K_1,\ 3^{cycleOdds(n,k)}<2^k.$$

For `L≥13`, both directions use Gauss reconstruction. For `2≤L<13`, the certificate of reaching 1 through 4096 supplies a time `k₀≤150`; the `1↔2` cycle and symbolic inequality `729^{151}3^r<1024^{151}4^r` provide the uniform cutoff `K₁=1660`.

- **[P]** equivalence between FSNT and its dynamic form;
- **[P]** master theorem and absence of a minimal counterexample **conditional** on dynamic FSNT and NoCompWindow;
- **OPEN** `FiniteSupportNonTrapping`, `FiniteSupportNonTrappingDynamic`, and `NoCompensatedDropWindow`;
- **No unconditional assertion of Collatz.**

## Verification

- Source: 5,595 lines, 243,867 bytes; SHA-256 `795b5fa47a84b5e5d2143ce3b5fe4dc451760417e28eeae1c48acdaa54951ad8`.
- `lake env lean`: zero errors or warnings, 58.87 s, peak 11,147,587,584 bytes.
- `lake build Collatz`: **8,732 jobs**, zero errors or warnings, 1:04.02, peak 11,034,398,720 bytes.
- Axioms: **644/644** standard reports; ten declarations without axioms.
- Public checks: **196/196**.
- Maximum peak: **11,230,347,264 bytes** in the complete axiom audit, below 13 GB.
- Complete table: `VERIFICATION.md`.
- Gate: `PROVED #11. The argument was checked by: lean, model.` (`proof.md`, `checks/siege-gate.log`).
- Independent m6 review: **30/30 checks**, `PASS_NO_GAP` (`checks/12-model.md`).
- Deterministic manifest: `checks/SHA256SUMS`.

## Master index of the 25 levels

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
| 21 — Minimal Counterexample Bridge | Gauss, divergence of odd counts, and NonTrapping implications |
| 22 — Contradiction Closure | Dichotomy, double elimination, and conditional closure |
| 23 — Eliminate Oscillating Branch | Euler's formula, even tails, critical thresholds, and the cyclotomic engine |
| 24 — Cyclotomic Gauss–Euler Assault | Maximal order, Gauss snoc, all-true, and uniform band |
| 25 — Gauss Finite Support Closure | Prefixes, all-true suffixes, periodic rigidity, and FSNT equivalence |

No row should be read as an unconditional proof of the conjecture.

## Verification

- Source: 3,828 lines, 164,006 bytes; SHA-256 `63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf`.
- Direct build: **71.21 s**, zero errors or warnings.
- `lake env lean`: **1:12.27**, zero errors or warnings.
- `lake build Collatz`: **8,731 jobs**, **1:21.93**, zero errors or warnings.
- Axioms: **503/503** standard reports, no `sorryAx`.
- Public checks: **55/55**.
- Independent m5 review: **26/26 statements**, 503 axiom reports, and 55 checks; final outcome `PASS_PINNED_NO_GAP` after correction of RSS metadata (`checks/12-model.md`).
- Maximum peak: **11,357,663,232 bytes** (`work/IntegrationFull.lean`, byte-identical to the installed module), below 13 GB.
- Gate: `proof.md`, `checks/siege-gate.log`.
- Complete table: `VERIFICATION.md`.
- Deterministic manifest: `checks/SHA256SUMS`.
