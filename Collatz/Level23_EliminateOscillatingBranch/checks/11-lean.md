# Lean check of entry #11

The exact installed source was compiled serially with resource records.

- Source: 3,108 lines, 132,108 bytes; SHA-256 `b6da40eb744a344f7e4c3ac5abca8ed4a8a072f19620dade9e18bb6d26900215`.
- Direct `lean`: exit 0, zero errors/warnings, 57.35 s, peak 11,373,711,360 bytes.
- `lake env lean Collatz/Level23_EliminateOscillatingBranch/CollatzEliminateOscillating.lean`: exit 0, zero errors/warnings, 57.05 s, peak 11,574,628,352 bytes.
- `lake build Collatz`: exit 0, 8,730 jobs, zero errors/warnings, 1:00.88, peak 10,962,788,352 bytes.
- Exact source plus 450 `#print axioms`: exit 0, zero errors/warnings, 56.44 s, peak 11,177,881,600 bytes.
- Axiom coverage is exactly 450/450 declarations in source order, with only subsets of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. Six declarations need no axioms, which is allowed.
- `checks/KeyStatements.lean`: 50/50 public checks pass in 2.43 s.
- Mathlib baseline: 6,908,932,096 bytes; maximum final overhead: 4,665,696,256 bytes.

The statement audit checked the exact weighted exponent update, the frozen affine numerator at even-tail endpoints, the two explicit bridge premises, the positive-time and gap hypotheses, and the non-rebel scope of both maxima. The literal even-tail theorem is used, without an incorrect extra factor in its right-hand numerator.

The joint pair-fold implementation is the final one: its preview peaked at 11.139 GB, replacing the more expensive 26-certificate/two-pass version that reached 12.744 GB. The complete installed module remains below 13 GB in every final build.

The original Level 22 manifest has one expected mismatch, `lakefile.toml`, because the Level 23 root was added. Its other 88 entries pass separately 88/88; the sealed Level 22 source hash remains `f815606575a3eb1107439d7f68a328c744a862bc4dfcb3231c5b4ef4813bef32`.
