# Lean check of entry 6

Kind: `lean`.

Commands executed from the project root:

```bash
python3 Collatz/Level1_TerrasDensity/verify.py
lake build Collatz
```

Both exited 0. The standalone check elaborated the exact `terras_density`
statement and the whole integrated module with 0 errors and 0 warnings.
`#print axioms CollatzDeltaErgodic.terras_density` reports exactly
`[propext, Classical.choice, Quot.sound]`; the same allow-list was checked for
all 159 public theorem/lemma reports. There is no `sorryAx`, custom axiom,
`sorry`, `admit`, or `native_decide`.

The Lake target also completed successfully (8707 jobs). The logs are
`build.log`, `verify-output.txt`, and `lake-build.log` in this directory.
Statement fidelity was checked separately in `6-read.md`: this is the
finite-prefix density theorem, not pointwise Lyapunov descent.
