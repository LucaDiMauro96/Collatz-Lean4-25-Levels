# Structural repair — Lean check

PASS. `work/ApiExtra.lean` no longer declares `HighOddVisitNonGrowthResidue256Conjecture` or its four vacuous bridges. `highOddVisitNonGrowth_residue256_refuted` proves the negation of the legacy formula at 505, while `HighOddDensityResidue256Conjecture` and all valid canonical bridges remain.

Executed from the project root:

- `python3 Collatz/Level9_ResidueSieve256/work/assemble_release.py`;
- `lake env lean Collatz/Level9_ResidueSieve256/CollatzResidueSieve256.lean` — exit 0, zero warnings;
- full `lake build` — 8731 jobs, exit 0 in 1:46.27;
- regenerated `checks/release/Axioms.lean` — 338/338 public reports, only `propext`, `Classical.choice`, `Quot.sound`;
- independent reviewer `Level9FullAudit.lean` replayed by the coordinator — 338/338 standard-only reports.

No `sorry`, `admit`, `native_decide`, custom axiom, or `sorryAx` was introduced.
