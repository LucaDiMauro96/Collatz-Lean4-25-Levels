# Structural repair — independent computation

PASS. `work/independent_checks.py` passed again, confirming all 256 profiles, the 37/219 partition, cutoffs, 502 small cases, fiber invariance and the value/size distinction at 505.

The refutation was checked independently by exact computation: `acceleratedOrbit 505 1 = 758`, `Nat.size 505 = 9`, `Nat.size 758 = 10`. Thus the legacy prefix condition at `j=1` would require `10 ≤ 9`. The final Lean theorem uses ordinary `decide`, not an external assertion.
