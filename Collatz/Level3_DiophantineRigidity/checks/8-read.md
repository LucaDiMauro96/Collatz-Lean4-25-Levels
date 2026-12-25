# Statement-fidelity and proof reading for entry 8

Kind: `model` — the coordinator and an independent audit direction reviewed the
components and their assembled statements.

- The `ℤ` difference precedes `ℕ`; no truncated subtraction is used to infer
  the sign of the gap. Both trivial witnesses are retained, and `Odd n` is the
  hypothesis that selects `n=1`.
- `S≤k` is proved, not assumed. The scaled correction bound is checked on the
  all-odd case, and the ratio bound uses a strictly positive denominator.
- The logarithmic step is exactly `log x<x-1`, not `log x<x/3`. The latter is
  separately refuted and is never used.
- Baker and exclusion are hypotheses, not asserted constants. The exclusion
  uses the same extracted witness as the equation. The scaled abstract
  equation shows why a universal version would be invalid.
- No-divergence means boundedness of every positive orbit. Global convergence
  is only [C], while the arithmetic identities and modal forward implication
  are [P]. `BoxAsDyadic P` is not claimed to imply `BoxPointwise P` for every
  predicate, even with no-divergence.

No gap found in the assembled theorem statements or in their source
correspondence. Corrections relative to the informal brief are explicit in
README: two `S=1` witnesses, witness-specific exclusion and no universal
inverse modal transfer.
