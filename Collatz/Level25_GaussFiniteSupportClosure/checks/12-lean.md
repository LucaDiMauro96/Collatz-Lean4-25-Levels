# Lean check of entry #12

The exact installed source was compiled serially with `warningAsError = true` and a 13,000,000,000-byte RSS limit.

- Source: 5,595 lines, 243,867 bytes; SHA-256 `795b5fa47a84b5e5d2143ce3b5fe4dc451760417e28eeae1c48acdaa54951ad8`.
- Direct `lean` on the full mathematical module: exit 0, zero diagnostics, 58.88 s, peak 11,134,410,752 bytes.
- `lake env lean Collatz/Level25_GaussFiniteSupportClosure/CollatzGaussClosure.lean`: exit 0, zero diagnostics, 58.87 s, peak 11,147,587,584 bytes.
- `lake build Collatz`: exit 0, **8,732 jobs**, zero errors/warnings, 1:04.02, peak 11,034,398,720 bytes.
- Exact source plus 644 `#print axioms`: exit 0, zero diagnostics, 60.14 s, peak **11,230,347,264 bytes**.
- Axiom coverage: **644/644** declarations in source order, only subsets of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. Ten declarations require no axioms, which is permitted.
- `checks/KeyStatements.lean`: **196/196** checks pass in 2.55 s, peak 6,925,496,320 bytes. The checks use `(name : _)`, so Lean prints the real types without duplicated-binder warnings.
- Mathlib baseline: 6,906,777,600 bytes; maximum overhead over baseline: **4,323,569,664 bytes**.

The statement review checked the exact corrected quantifiers: arbitrary suffix length in prefix coherence, the stronger sharp cutoff `m ≥ k0+L+1` and its requested weakening, all four periodic blocks and all prefixes, full repetitions versus non-rebel partial prefixes, high and low shells in the FSNT equivalence, and both explicit premises in the canonical master.

The autonomous base is byte-identical to the sealed Level24 source after only the namespace substitution `CollatzGaussEulerAssault → CollatzGaussClosure`; the sealed Level24 source hash remains `63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf`. No Level1–24 source was modified.
