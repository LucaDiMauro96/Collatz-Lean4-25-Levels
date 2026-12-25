# Lean check of entry #8

The exact installed source `CollatzMinimalBridge.lean` was elaborated directly and through Lake, serially.

```bash
python3 .scratch/level21/run_bounded.py \
  Collatz/Level21_MinimalCounterexampleBridge/CollatzMinimalBridge.lean \
  Collatz/Level21_MinimalCounterexampleBridge/checks/direct-build.log \
  Collatz/Level21_MinimalCounterexampleBridge/checks/direct-build.json 11500000000
/usr/bin/time -v -o Collatz/Level21_MinimalCounterexampleBridge/checks/lake-collatz.time \
  lake build Collatz > Collatz/Level21_MinimalCounterexampleBridge/checks/lake-collatz.log 2>&1
/usr/bin/time -v -o Collatz/Level21_MinimalCounterexampleBridge/checks/key-statements.time \
  lake env lean Collatz/Level21_MinimalCounterexampleBridge/checks/KeyStatements.lean \
  > Collatz/Level21_MinimalCounterexampleBridge/checks/key-statements.log 2>&1
```

Results:

- direct Lean: exit 0, zero errors/warnings, 21.83 s, peak 8,832,933,888 bytes;
- `lake build Collatz`: exit 0, 8,728 jobs, zero errors/warnings, 24.17 s, peak 8,719,454,208 bytes;
- exact source plus all declaration audits: exit 0, zero errors/warnings, 22.38 s, peak 8,808,869,888 bytes;
- 298 declarations in `work/axiom-declarations.json`, exactly 298 corresponding reports in `checks/axioms-build.log`;
- every report uses only a subset of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` occurs;
- 36/36 public `#check` statements pass on the installed module, 2.39 s;
- source identity: 1,742 lines, 73,310 bytes, SHA-256 `675986d3e3faf5a6dcfb13c79b92f816b2d99b7143151b05a83d23b35f492885`.

The statement audit compared quantifiers and premises in the clean proof with the actual declarations. In particular, `FiniteSupportNonTrapping` is a definition occurring as an explicit theorem premise, not a proved assertion; bounded-odds divergence does not use it; all finite certificates are restricted to $1\le L\le k\le12$; both zero-depth edge cases are proved separately.
