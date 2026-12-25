# Level 24 — Cyclotomic Gauss–Euler Assault

## Status: `PROVED #11`; FSNT and NoCompWindow OPEN

`CollatzGaussEulerAssault.lean` is installed in the `Collatz` library, imports only `Mathlib`, and builds with zero errors or warnings. All **503/503 declarations** have actual `#print axioms` reports containing only `propext`, `Classical.choice`, and `Quot.sound`.

The master theorem is:

$$\text{FiniteSupportNonTrapping}\to\text{NoCompensatedDropWindow}\to
\forall n\ge1,\ \mathrm{ReachesOne}(n).$$

Both premises remain explicit and open. This is not an unconditional proof of Collatz.

## Critical exponent and maximal order

For every $k\ge4$:

$$3^{2^{k-3}}\equiv1+2^{k-1}\pmod{2^k},\qquad
3^{2^{k-3}}\not\equiv1\pmod{2^k}.$$

The originally requested case $k=3$ is false: $3\not\equiv5\pmod8$, and this is retained as an explicit certificate. The complete Level 23 formula, $3^{2^{k-2}}\equiv1\pmod{2^k}$ for $k\ge3$, together with the critical form for $k\ge4$, rules out smaller periods. This yields maximal order $2^{k-2}$ and injectivity of powers $3^j$ for $0\le j<2^{k-2}$.

The direct route treats $k=3$ separately and then distinguishes low/high indices with coprime cancellation. A second independent route, verified without duplicating the API, uses `orderOf` and `pow_injOn_Iio_orderOf`.

## Evolution of the Gauss residue

For every word $w$ and its next bit $b$, modular reduction and canonical bounds leave only two possibilities: $R(w++[b])=R(w)$ or $R(w)+2^{|w|}$. The `parityWord` reconstruction selects the correct lift: the residue remains unchanged exactly when the next orbit bit is $b$.

This yields:

- `gaussCanonicalResidue_snoc_false`, adding $2^{|w|}$ if the next input is odd;
- `gaussCanonicalResidue_snoc_true_congr`, the affine congruence with correction $3C+2^{|w|}$;
- stationarity `gaussCanonicalResidue_snoc_true_eq_self_iff`, exactly on odd inputs.

## Escape of all-true blocks

Induction gives $T^j(2^{j+r}-1)=3^j2^r-1$, hence

$$R(\mathrm{replicate}(k,\mathrm{true}))=2^k-1.$$

If `Nat.size n = L` and `parityWord n k = replicate k true`, then $n=2^k-1$. But $n<2^L$, while $k\ge L+1$ gives $2^{L+1}\le2^k$, and therefore $2^L\le2^k-1$: a contradiction. The case $k=L$ is not strengthened: $n=3$, $L=k=2$ realizes `[true,true]`.

## Euler drop and compensation band

If $C<(2^k-3^S)2^{L-1}$ and $2^{L-1}\le n$, then $C<(2^k-3^S)n$, so the orbit descends. Minimal non-descent rules this out.

For every $L\ge13$, non-descent, the size lower bound, and the cross-multiplied cap give

$$(2^k-3^S)2^{L-1+S}\le(3^S-2^S)2^k.$$

On an even tail of length $m$, $S$ and $C$ remain frozen and the form becomes

$$(2^{k+m}-3^S)2^{L-1+S}\le(3^S-2^S)2^k,$$

retaining the cap at time $k$. These proofs are uniform in $L$ and $k$, without finite tables.

## Small certificate and final closure

The 16 fuel blocks certify every $1\le n\le4096$ with time at most 150, hence $n^*\ge4097$ and $Nat.size(n^*)\ge13$. The final closure reuses exactly the Level 23 bridge under FSNT and NoCompWindow. The uniform laws are not turned into additional premises or into a proof of the frontiers.

## Final balance [P] / OPEN

- **[P]** Euler formula and cap, even freezing, oscillating reduction, 4096 certificate, and size≥13.
- **[P]** Critical formula for $k\ge4$, maximal order and injectivity for $k\ge3$, with the explicit $k=3$ counterexample.
- **[P]** Gauss snoc, all-true, Euler drop, and uniform band for $L\ge13$, including the even tail.
- **[P]** Master theorem **conditional** on FSNT and NoCompWindow.
- **OPEN** `FiniteSupportNonTrapping`, `NoCompensatedDropWindow`, and `OscillatingNonCompensation` as arithmetic frontiers.
- **No unconditional assertion of Collatz.**

## General index of the 24 levels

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
