# Lean check of entry #9

The exact installed source was checked serially, with resource records preserved.

- Source: 2,509 lines, 105,217 bytes; SHA-256 `f815606575a3eb1107439d7f68a328c744a862bc4dfcb3231c5b4ef4813bef32`.
- Direct `lean`: exit 0, zero errors/warnings, 46.26 s, peak 8,846,381,056 bytes.
- `lake env lean Collatz/Level22_CollatzContradictionClosure/CollatzContradictionClosure.lean`: exit 0, zero errors/warnings, 49.24 s, peak 8,847,908,864 bytes.
- `lake build Collatz`: exit 0, 8,729 jobs, zero errors/warnings, 51.18 s, peak 8,799,268,864 bytes.
- Exact source plus 383 `#print axioms`: exit 0, zero errors/warnings, 49.20 s, peak 8,780,849,152 bytes.
- Axiom coverage is exactly 383/383 declarations in source order. Every report uses only a subset of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` occurs. Three declarations require no axioms, which is allowed.
- `checks/KeyStatements.lean`: 40/40 public checks pass in 2.45 s.
- `checks/AdversarialStatements.lean`: Gauss signs/chronology, low/high cutoff boundaries, fuel boundaries, zero exclusion and final bridge type pass in 15.95 s, peak 8,381,349,888 bytes.
- Mathlib baseline: 6,913,314,816 bytes. Maximum final overhead: 1,934,594,048 bytes.

The statement audit checked the exact quantifiers of both master theorems and confirmed that `FiniteSupportNonTrapping` and `OscillatingNonCompensation` are explicit premises only. It also checked the 16 distinct chunk certificates, the all-words shell semantics, the positive-time premise in the final Collatz theorem, and the non-vacuous finite cutoffs.

The naive time-indexed search was rejected after being killed at 13 GB. The final fused-fuel, 16-chunk implementation is the one covered by all final logs. Four optional direct-`decide` Gauss examples were replaced by semantic reconstruction proofs, not by `native_decide` or any bypass.

The original Level 21 manifest now has one expected mismatch, `lakefile.toml`, because the Level 22 root was added. Its other 63 entries pass separately 63/63; the sealed Level 21 source hash remains `675986d3e3faf5a6dcfb13c79b92f816b2d99b7143151b05a83d23b35f492885`.
