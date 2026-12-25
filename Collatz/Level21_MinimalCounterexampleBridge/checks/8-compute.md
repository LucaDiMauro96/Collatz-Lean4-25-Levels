# Recomputation check of entry #8

The independent exact-integer audit was copied to `work/audit_bridge.py` and rerun from the project root:

```bash
python3 Collatz/Level21_MinimalCounterexampleBridge/work/audit_bridge.py \
  > Collatz/Level21_MinimalCounterexampleBridge/checks/direct-bridge-audit.log
```

Exit status was 0. Its JSON output is byte-identical to the independently submitted swarm audit. Coverage:

- all 8,191 Boolean words of lengths $0\le k\le12$;
- 8,191 Gauss residues, congruences, canonical bounds, parity replays and unique modular inverses;
- 8,191 closed-form correction checks and 16,369 high-bit checks;
- all 78 complete sorted shell-residue lists and all 30 empty pairs, checked against both Level 20 TSVs and the sealed Level 20 Lean source;
- 2,688 affine samples, 1,939 strict-gap samples, 10,646 bounded-odds wrapper samples and 1,607 cap exclusions;
- 33 normalized cap rows and explicit wrong-sign/wrong-`gcdA`-orientation counterexamples;
- row totals $1,1,1,4,5,6,22,29,37,130,176,562,794$ for $k=0,\dots,12$;
- Level 20 source SHA-256 `59deda1383fddccaec850203da67d2149d1f7c4f0ce95e8b60fd4c99938bb7a0`, confirming that the sealed source did not change.

The assembler was rerun with `--check` and the installed module was byte-identical to the reviewed `work/IntegrationFull.lean`. Numerical Lean certificates are ordinary `decide` proofs over `List.range'` and `List.countP`; Python does not replace their kernel checks.

The audit also searched fixed starts $1\le n\le1024$ through $k=192$ and periodic base words of periods 1–6 through length 72. These finite searches found no counterexample to NonTrapping, but they are not evidence of a universal proof. The output explicitly records `PASS_FINITE_AUDIT_NONTRAPPING_OPEN`, and entry #7 remains open.
