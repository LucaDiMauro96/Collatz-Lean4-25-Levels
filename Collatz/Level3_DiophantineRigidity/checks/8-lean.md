# Lean verification for entry 8

Kind: `lean`.

Commands:

```bash
lake env lean Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean
lake build Collatz
lake build
python3 Collatz/Level3_DiophantineRigidity/verify.py
```

All exited 0 with zero errors and zero warnings. `lake build Collatz` completed
8709 jobs; the full build completed 8721 jobs. The verification script found
116/116 public axiom reports and only `propext`, `Classical.choice`,
`Quot.sound` or subsets. No `sorryAx`, custom axiom, `sorry`, `admit`,
`native_decide`, or `opaque` occurs. Logs: `build.log`, `lake-build.log`,
`lake-build-all.log`, and `verify-output.log`.
