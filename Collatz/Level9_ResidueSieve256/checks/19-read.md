# Model reading of claim #19

I read the clean argument and the public Lean statements, including the added canonical adapters.

- The affine identity counts times `0,...,k-1`; the correction update at an odd step is exactly `3*C+2^k`. No off-by-one use of the terminal parity occurs.
- `modular_descent_of_small_odd_count` is correctly proved for any exact affine representation; it does not silently identify arbitrary `S,C` with the executable recursion.
- Residue invariance uses the full modulus `2^k`, and the orbit congruence retains `2^(k-j)`. The `MOD 2^0` statement is isolated as trivial.
- The 37/219 list memberships require `r<256`; the `Finset` cardinalities use the canonical survivor predicate. The survivor list and histogram match independent computation.
- Thresholds are not conflated: 505 is sufficient, 130 is the sharp uniform class-ratio bound, and 26 is the least global cutoff after the finite check. The converse survivor non-descent and all eight exceptions are present.
- The cage quantifies over every band value so induction can restart. It does not assume consecutive orbit decreases, one-step descent, or size non-increase. The lower-edge subtraction lemma has the necessary positive-size hypothesis. The separate one-step corollary uses `n<2^s=2*2^(s-1)` to obtain the explicit `k≤2^(s-1)` bound.
- The minimal residual asks for critical descent from the original survivor input, not just a later good block. The strengthened residual includes both `acceleratedOrbit n m≤n` and the size-prefix condition; the proof splits `x<n` from `x=n` and appends eight steps correctly.
- The small base, the finite eight-step certificate, and the Carry-to-convergence induction are all discharged. Neither residual is inhabited.

No gap found. Lean compilation, full axiom coverage, independent computation, and the other-model audit are recorded separately.
