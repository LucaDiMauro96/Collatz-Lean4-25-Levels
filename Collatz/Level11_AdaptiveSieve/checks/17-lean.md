# Structural repair — Lean check

PASS. Removed all seven conditional closures from the false linear-window proposition. Added a standalone proof of `not_linearBitWindowCollatzConjecture`: `orbit_27_tail`, `cycleOdds_27_tail`, `two_mul_cycleOdds_27_ge`, and the final negation. The definition remains only to state this refutation.

Preserved `OrbitBitBalance`, `orbitBitBalance`, generic carry/descent results, `WindowedBitLengthDescent`, `size_lt_of_bitBalance`, `carryOverflowNonPersistence_of_windowed`, the standard/accelerated equivalence, and all finite sieve/count certificates. The three valid generic helpers were not deleted as optional cleanup.

Verification:

- direct module elaboration — exit 0 in 1:39.91, zero warnings;
- final full `lake build` — 8731 jobs, exit 0 in 1:46.27;
- regenerated public audit and replay — 501/501 reports each, only `propext`, `Classical.choice`, `Quot.sound`;
- `checks/KeyStatements.lean` recompiled against the new API.

No `sorry`, `admit`, `native_decide`, custom axiom, or `sorryAx`.
