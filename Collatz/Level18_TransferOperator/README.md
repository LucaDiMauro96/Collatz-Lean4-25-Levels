# Level 18 — Transfer Operator

## Status

`CollatzTransferOperator.lean` is installed and verified with only `import Mathlib`, zero errors or warnings, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` across **212/212 declarations**.

The result is not the identity of the periodic operator: that formulation is **refuted**. The correct content is **exact finite mixing at time $K$** for $K=4,6$, together with mass, positivity, duality, first moment $k/2$, and finite support.

## Concrete operator

For every state $r$ there are two preimages at the next level: `evenPreimage K r = 2*r` and `oddPreimage K r`, obtained from the congruence $3x+1\equiv2r\pmod{2^{K+1}}$. After periodic extension:

$$T_K\mu(r)=\frac12\left(\mu(e_K(r)\bmod2^K)+\mu(o_K(r)\bmod2^K)\right).$$

Since in general $2r\not\equiv r\pmod{2^K}$, `truncTransfer` is not the identity. `transferOp_koopmanOp` is instead the valid identity, distinct from periodic extension.

## Main results

- **Preimages:** completeness, existence and uniqueness by parity, bounds, and accelerated-step coherence.
- **Duality:** $\sum_x K f(x)\rho(x)=2\sum_r f(r)T\rho(r)$; invariance of the constant density 1.
- **Mass:** periodic extension doubles mass, transfer halves it, and their composite preserves it. Nonnegativity and strict positivity are preserved.
- **Mixing:** $T_K^K=2^{-K}J$ and $T_K^{K-1}\ne2^{-K}J$ for $K=4,6$. Hence every $\mu$ converges in exactly $K$ iterations to `mass μ • uniformProb K`; a stationary state necessarily has this form, and zero-mass vectors are annihilated at time $K$.
- **No immediate contraction:** for $K=4,6$, a nonzero zero-mass witness preserves sup norm 1 at the first step. This is compatible with later mixing.
- **Moment:** the uniform average of `cycleOdds` over `Fin (2^k)` is $k/2$ in $\mathbb Q$.
- **Support:** for $n>0$ and `Nat.size n ≤ K`, there exists a unique canonical representative in `Fin (2^K)` with the required bits zero.

## How mixing is certified

The natural matrix counts the two preimages. Sparse iteration avoids both dense-power explosion and blocking `decide` on rationals. Basis-vector certificates give $N_K^K=J$; casting and rescaling produce $T_K^K=2^{-K}J$. For $K=6$, the 64 rows are proved in separate declarations to contain the memory peak.

No `sorry`, `admit`, `native_decide`, `opaque`, custom axioms, or kernel bypasses are used.

## Verification

- Direct build: PASS, 78.93 s.
- `lake build Collatz`: PASS, **8,725 jobs**, 79.92 s.
- Axioms: **212/212** standard reports; 2 declarations depend on no axioms.
- Public checks: **31/31** in `checks/KeyStatements.lean`.
- Mathlib baseline: 6,911,750,144 bytes.
- Maximum peak: **7,770,009,600 bytes**; maximum overhead: **858,259,456 bytes**. Both requested limits are satisfied.
- Static audit: `checks/static-audit.json` = PASS.
- Details and complete table: `VERIFICATION.md`.
- Mathematical status and Siege gate: `proof.md` and `checks/siege-gate.log`.
- Manifest: `checks/SHA256SUMS`.

Mixing is proved in Lean for $K=4,6$; the other cases $K\le6$ are covered only by external audits. Neither a proof of Collatz nor a global result on drift or cycles is asserted.
