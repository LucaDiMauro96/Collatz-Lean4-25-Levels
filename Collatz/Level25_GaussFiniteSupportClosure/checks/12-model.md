# Independent model check of entry #12

The final independent review is m6's exact-release audit, pinned to `CollatzGaussClosure.lean` SHA-256 `795b5fa47a84b5e5d2143ce3b5fe4dc451760417e28eeae1c48acdaa54951ad8` (5,595 lines, 243,867 bytes, 644 declarations = 503 sealed base + 141 new). The withdrawn 641-declaration/193-check fixture is not part of this review.

m6's `proof.md` and `reports/actual-independent-audit.json` report **`PASS_NO_GAP`** on **30/30 checks**, with `failures = []`. The review covers:

- exact source identity, sole `import Mathlib`, exact renamed Level24 base and the 80,201-byte additions file SHA-256 `167f01cc0c6b92e11d86826b22bf8b6f525da91b1bd93c49052bacab3499510a`;
- all three public wrappers and the literal FSNT/dynamic equivalence;
- canonical `collatz_master_theorem_25` and `no_minimalCounterexample_25`, both taking `FiniteSupportNonTrappingDynamic` and `NoCompensatedDropWindow` explicitly;
- all 644 ordered axiom reports, with only subsets of `propext`, `Classical.choice`, `Quot.sound`, and no `sorryAx`;
- the actual 196-check key file, unchanged, SHA-256 `2cf636711cc743bfd98fd7eb0c53ed6bb72ed169ab5ef4a6459ba39ca8290ed7`, and its 196 reports;
- 68 exact decision pins (31 embedded, 37 small certificates) with maximum horizon 12, and nine OPEN statement pins;
- direct and 8,732-job Lake evidence, zero diagnostics, successful monitors and the exact maximum 11,230,347,264 bytes with overhead 4,323,569,664 bytes;
- a separate 14-test mutation suite.

The coordinator reran:

```bash
python3 .ultramath/smy1sxyvx/m6/tools/audit_actual_release.py
```

The regenerated JSON is byte-identical to m6's report and is copied to `checks/independent-installed-release.json`; stdout is in `checks/independent-installed-release.log`. Two full artifact-backed runs of m6's independent release checker also produce identical `PASS` reports for direct and Lake evidence. The reviewer did not invoke Lean or Lake; compiler evidence is recorded separately in `12-lean.md`.

No human independent review was performed. `FiniteSupportNonTrapping`, its dynamic equivalent, and `NoCompensatedDropWindow` remain OPEN. The equivalence and conditional master do not assert their truth or unconditional Collatz.
