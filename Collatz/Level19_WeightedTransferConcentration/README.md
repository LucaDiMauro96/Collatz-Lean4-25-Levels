# Level 19 — Weighted Transfer and Concentration

## Status

The corrected module `CollatzWeightedTransfer.lean` is installed and verified with only `import Mathlib`, zero errors or warnings, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` across **321/321 declarations**.

The joint literal formulation is **`REFUTED #12`**: normalization $2/(1+\lambda)$ produces an idempotent projection, not a strict global contraction; the Chernoff ratio without denominator 2 is incorrect; and global reduction of survivors to rebel classes remains open. The corrected results A–D are instead proved without hidden hypotheses.

## Generating function and mass

The operator is

$$W_{K,\lambda}\mu(r)=\frac12\left(\mu(e_K(r))+\lambda\mu(o_K(r))\right),$$

where $e_K,o_K$ are residues of the two complete preimages of the accelerated step. The fiber bijection gives, for every $\lambda\in\mathbb Q$ and every $k$:

$$\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{cycleOdds(n,k)}=(1+\lambda)^k.$$

Every word with $S$ odd steps corresponds to exactly one class modulo $2^k$; hence the sum is $\sum_{S=0}^k\binom{k}{S}\lambda^S$. For $k\le K$, `weightedTransfer_iterate_one` computes the mass after $k$ iterations from constant density 1 as

$$2^{K-k}\sum_{n\in\mathrm{Fin}(2^k)}\lambda^{cycleOdds(n,k)}=2^{K-k}(1+\lambda)^k.$$

## Chernoff and decay

If $m_k$ is the least integer with $2^k\le3^{m_k}$ and $R_k$ counts residues with $2^k\le3^{S(n,k)}$, pointwise dominance for $\lambda\ge1$ gives

$$R_k\lambda^{m_k}\le(1+\lambda)^k.$$

From $3^5<2^8$ follows $5k\le8m_k$. An eighth-power rational certificate produces, for $\lambda=2$ and $\lambda=3/2$, the uniform bound

$$\frac{R_k}{2^k}\le\left(\frac{39}{40}\right)^k,$$

valid for every $k$, including zero. The rate is not claimed to be optimal, nor does $\lambda=1$ supply a strict factor. The correct Chernoff comparison base contains denominator 2; writing $(1+\lambda)/\lambda^\theta<1$ without that denominator is false for every $\lambda\ge1$.

## Rank one and contraction

For every $K$ and rational $\lambda$, not only the requested cases:

$$W_{K,\lambda}^K\delta_x(r)=2^{-K}\lambda^{cycleOdds(x,K)}.$$

Hence $W_{K,\lambda}^K=2^{-K}\mathbf1\otimes v_\lambda$, with $v_\lambda(x)=\lambda^{cycleOdds(x,K)}$. The binomial identity gives right and left eigenvectors with eigenvalue $((1+\lambda)/2)^K$:

| $K$ | $\lambda=3/2$ | $\lambda=2$ |
|---:|---:|---:|
| 4 | $625/256$ | $81/16$ |
| 6 | $15625/4096$ | $729/64$ |

Normalization $2/(1+\lambda)$ turns the power into a projection with probability rows. It fixes the constant vector and is therefore not a global contraction; it annihilates exactly the kernel of the weighted pairing.

Global contraction requires the additional factor $(1+\lambda)^{-1}W_{K,\lambda}$. Its $K$-power is $2^{-K}$ times the projection, and for $K>0$, $\lambda>0$, and every $\mu\ne0$:

$$\left\|\left((1+\lambda)^{-1}W_{K,\lambda}\right)^K\mu\right\|_\infty<\|\mu\|_\infty.$$

## Affine bridge

Word/residue rigidity and identity $2^k x_k=3^S n+C$ are local to the module. In the regime $3^S\le2^k$:

$$x_k<n\quad\Longleftrightarrow\quad C<(2^k-3^S)n.$$

This is the correct bridge. The integral form without truncated natural subtraction, descent criteria, and counterexamples to overly strong readings are also formalized. Neither a global measure of survivors nor exclusion of nontrivial cycles is claimed.

## Overview of the nineteen levels

| Level | Actual content |
|---|---|
| 1 — Terras Density | Dyadic prefixes and density reductions, without global convergence |
| 2 — Sublinear Entropy | Binomial entropy and sublinear estimates |
| 3 — Diophantine Rigidity | Cycle equations and conditional Diophantine rigidity |
| 4 — 2-adic Finitary Bridge | 2-adic states and finitary bridges |
| 5 — Frontier Architecture | Constructive reductions at the frontier |
| 6 — Continued Fractions | Correction, continued fractions, and small periods |
| 7 — Penultimate Bridge | Period bounds and the penultimate bridge |
| 8 — Master/Bit-Run Sieve | Architecture and finite sieves, no global proof |
| 9 — Residue Sieve 256 | Exceptional classes over 256 states and the density frontier |
| 10 — Survivor Tree 16 | Survivor tree and descent certificates |
| 11 — Adaptive Sieve | Adaptive sieves and refutation of the linear window |
| 12 — Bit Entropy Potential | Binary potential and conditional drift frontier |
| 13 — Cycle Exclusion | Cycle equations and finite cases, not general exclusion |
| 14 — Carry Barrier Isolation | Carry barriers and finite islands |
| 15 — Multi-Step Dynamics | Multi-step dynamics and certified barriers |
| 16 — Island/Zero Compensation | Island-zero compensation and finite cases |
| 17 — Non-Descent Rigidity | Affine identity, words modulo $2^k$, and first-descent certificates |
| 18 — Transfer Operator | Preimages, duality, and exact mixing for $K=4,6$ |
| 19 — Weighted Transfer | Generating function, Chernoff bounds, general rank one, and normalized contraction |

No row should be read as a proof of the Collatz conjecture.

## Verification

- Direct build: PASS, 4.10 s.
- `lake build Collatz`: PASS, **8,726 jobs**, 6.95 s.
- Axioms: **321/321** standard reports; 3 declarations without axioms.
- Public checks: **41/41** in `checks/KeyStatements.lean`.
- Maximum peak: **7,165,771,776 bytes**; maximum baseline overhead **254,066,688 bytes**.
- Static audit: `checks/static-audit.json` = PASS.
- Details and complete table: `VERIFICATION.md`.
- Mathematical status and gate: `proof.md` and `checks/siege-gate.log`.
- Deterministic manifest: `checks/SHA256SUMS`.
