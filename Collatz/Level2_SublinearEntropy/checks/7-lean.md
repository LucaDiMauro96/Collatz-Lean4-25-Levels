# Lean verification for entry 7

Kind: `lean`.

Commands:

```bash
lake env lean Collatz/Level2_SublinearEntropy/CollatzSublinearEntropy.lean
lake build Collatz
python3 Collatz/Level2_SublinearEntropy/verify.py
```

All exited 0 with zero errors and zero warnings. The verification script found
156/156 public axiom reports and only `propext`, `Classical.choice`,
`Quot.sound` or subsets. No `sorryAx`, custom axiom, `sorry`, `admit`,
`native_decide`, or `opaque` occurs. `lake build Collatz` completed 8708 jobs.
The full outputs are `build.log`, `lake-build.log`, and `verify-output.log`.
