# Statement-fidelity and proof reading check for entry 7

Kind: `model` — the coordinator checked the assembled proof and its components,
including a separate independent Korec development.

- The bad predicate is exactly the negation of the existence of `m∈Icc 1 k`
  with `T^m(n)<n^θ`; `mem_goodBlock_iff` checks the complementary existential
  form. The denominator is exactly the block cardinality `2^k`.
- `thetaKorec<theta<1` and `k≥k₀` are explicit hypotheses. No statement at the
  critical endpoint or a global Collatz claim is used.
- The useful odd-frequency threshold is `β=θlog2/log3>1/2`, and `c` lies
  strictly between `1/2` and `β`. The `+1` loss is absorbed exactly by
  `k≥ceil((β-c)⁻¹)`. The complementary auxiliary cutoff is not substituted.
- The binomial proof covers `k=0`, `j=0`, `j=k` and indices outside the row.
  Entropy monotonicity is used only on the correct interval `[c,1]`, `c>1/2`.
- The sublinear theorem quantifies all `m∈Icc 1 k`; the start `n` is handled
  by `n^θ≤n` for `θ≤1`, and all other prefix points by the no-descent premise.
- The tail sum conversion uses `Nat.ceil`; no floor or parity of `k` is lost.
  The final denominator is converted explicitly between real powers and the
  natural cardinality.
- `BoxAsDyadic` retains the fixed-predicate signature in the brief. Since the
  finite-horizon predicate depends on `k`, a separate family form is used for
  the literal `Icc 1 k` statement; no ill-formed free variable is hidden.

No gap found in the assembled statement. The independent public/Chernoff
route confirms the quantitative conclusion, while the entropy-tail route
provides the requested `γ(c)` rate.
