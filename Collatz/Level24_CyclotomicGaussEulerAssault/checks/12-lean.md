# Lean check of entry #12

The exact installed source was compiled serially with resource records.

- Source: 3,828 lines, 164,006 bytes; SHA-256 `63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf`.
- Direct `lean`: exit 0, zero errors/warnings, 71.21 s, peak 10,875,764,736 bytes.
- Direct `lean` on the byte-identical `work/IntegrationFull.lean`: exit 0, zero errors/warnings, 69.67 s, peak **11,357,663,232 bytes**.
- `lake env lean Collatz/Level24_CyclotomicGaussEulerAssault/CollatzGaussEulerAssault.lean`: exit 0, zero errors/warnings, 1:12.27, peak 11,077,050,368 bytes.
- `lake build Collatz`: exit 0, 8,731 jobs, zero errors/warnings, 1:21.93, peak 10,984,914,944 bytes.
- Exact source plus 503 `#print axioms`: exit 0, zero errors/warnings, 72.59 s, peak 11,013,644,288 bytes.
- Axiom coverage is exactly 503/503 declarations in source order, only subsets of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. Six declarations need no axioms, which is allowed.
- `checks/KeyStatements.lean`: 55/55 public checks pass in 2.74 s.
- Mathlib baseline: 6,908,813,312 bytes; maximum final overhead: **4,448,849,920 bytes**, from the byte-identical `IntegrationFull` build. Every observed peak is below 13,000,000,000 bytes.

The statement audit checked the corrected `k ≥ 4` domain and explicit `k = 3` counterexample, both high/low induction routes, the two canonical lifts for Gauss snoc, the all-true boundary `k ≥ L+1`, and the exact non-drop/cap hypotheses in the compensation bands. The alternative `orderOf` route was also compiled independently and uses only the standard axioms.

The original Level 23 manifest has one expected mismatch, `lakefile.toml`, because the Level 24 root was added. Its other 86 entries pass separately 86/86; the sealed Level 23 source hash remains `b6da40eb744a344f7e4c3ac5abca8ed4a8a072f19620dade9e18bb6d26900215`.
