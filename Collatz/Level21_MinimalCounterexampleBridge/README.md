# Level 21 — Minimal Counterexample Bridge

## Status: `PROVED #8`; `FiniteSupportNonTrapping` OPEN

`CollatzMinimalBridge.lean` is installed in the `Collatz` library and verified with only `import Mathlib`, zero errors or warnings, and only standard axioms across **298/298 declarations**. It contains no global proof of Collatz and does not inhabit `FiniteSupportNonTrapping`: only its conditional logical consequences are proved.

## Proved results

### Affine descent and divergence of odd counts

With $S_k=cycleOdds(n,k)$ and $C_k=cycleCorrection(n,k)$, the module proves

$$2^kT^k(n)=3^{S_k}n+C_k,$$

the exact additive descent equivalence and, when $3^{S_k}\le2^k$, the subtractive one. For a minimal counterexample it obtains

$$(2^k-3^{S_k})n\le C_k\le(3^{S_k}-2^{S_k})2^{k-S_k},$$

together with the cap/shell exclusion derived from $2^{L-1}\le n$.

If odd counts are bounded, monotonicity makes them eventually constant; the correction and affine numerator stabilize as well. For $n\ge1$, a sufficiently large time then forces descent. Consequently, on every positive orbit without descent, `cycleOdds` tends to infinity. The false assertion that $C_k/2^k$ decreases with $S_k$ is not used.

### Gauss residue and parity words

For a word $w$, with $a=3^{\#true(w)}$ and $m=2^{|w|}$, the residue is the canonical representative of

$$R(w)=-\mathrm{gcdA}(a,m)C(w)\pmod m.$$

The module proves $aR(w)+C(w)\equiv0\pmod m$, $0\le R(w)<m$, and uniqueness of the canonical representative. The affine identity gives

$$R(\mathrm{parityWord}(n,k))=n\qquad(\mathrm{Nat.size}(n)\le k),$$

with shell and high bits zero for the minimal counterexample.

### All words and finite certificates

The parity-vector map is injective between finite types of the same cardinality and therefore surjective. Hence **every** Boolean list of length $k$ is a parity word, and

$$\mathrm{parityWord}(R(w),|w|)=w.$$

Counts are therefore not restricted to an uncharacterized subset of realized words.

For every $1\le L\le k\le12$, the module certifies the 78 cardinalities of rebel words with residue in shell $L$, transferred from natural counts to Finsets. Thirty pairs also have an explicit theorem of equality with `∅`. Values by row, with $L=1,\dots,k$, are:

| $k$ | Counts |
|---:|---|
| 1 | 1 |
| 2 | 0, 1 |
| 3 | 1, 1, 2 |
| 4 | 0, 0, 1, 4 |
| 5 | 0, 0, 1, 2, 3 |
| 6 | 0, 0, 1, 3, 5, 13 |
| 7 | 0, 0, 0, 1, 2, 7, 19 |
| 8 | 0, 0, 0, 0, 2, 6, 9, 20 |
| 9 | 0, 0, 0, 0, 2, 6, 19, 34, 69 |
| 10 | 0, 0, 0, 0, 2, 6, 15, 22, 45, 86 |
| 11 | 0, 0, 0, 0, 2, 7, 20, 46, 71, 139, 277 |
| 12 | 0, 0, 0, 0, 2, 6, 19, 32, 51, 98, 199, 387 |

The empty pairs are `(1,2)`; `(1,4),(2,4)`; `(1,5),(2,5)`; `(1,6),(2,6)`; `(1,7),(2,7),(3,7)`; and `(1,k),(2,k),(3,k),(4,k)` for $8\le k\le12$.

The computation uses `List.range'`, `List.countP`, `List.Nodup.card_eq_countP`, and `Finset.card_bij`. It does not use `Fin.univ`, `native_decide`, or monolithic filtering over `Fin 4096`.

## NonTrapping frontier

Under the explicit hypothesis `FiniteSupportNonTrapping`, every sufficiently long parity word of a minimal counterexample is non-rebel. Hence rebel times are finite, and positive non-rebel times also satisfying the lower bound are infinite.

**The truth of the predicate remains OPEN.** Certificates reach only $k=12$, and numerical audits are not extrapolated. No density or mixing estimate is presented as a proof of this frontier.

## Verification

- Direct build: PASS, 21.83 s, peak **8,832,933,888 bytes**.
- `lake build Collatz`: PASS, **8,728 jobs**, 24.17 s, zero errors or warnings.
- Axioms: **298/298** actual reports, only `propext`, `Classical.choice`, and `Quot.sound`.
- Public checks: **36/36** in `checks/KeyStatements.lean`.
- Certificates: **78/78** natural counts, **78/78** word counts, and **30/30** empty Finsets.
- Independent audit: 8,191 words and complete residue lists; NonTrapping remains OPEN.
- Previous seal: **94/94** Level 20 manifest entries verified.
- Independent m8 model audit: no gap on the installed source and clean proof; swarm **8/8** accepted.
- Gate: `proof.md` and `checks/siege-gate.log`.
- Complete table and commands: `VERIFICATION.md`.
- Deterministic manifest: `checks/SHA256SUMS`.
