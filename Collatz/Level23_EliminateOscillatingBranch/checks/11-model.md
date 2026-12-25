# Independent model check of entry #11

The final independent review is m8's `installed-release-audit.json`, pinned to the exact installed source SHA-256 `b6da40eb744a344f7e4c3ac5abca8ed4a8a072f19620dade9e18bb6d26900215`. Its verdict is **`PASS_NO_GAP_FOUND_IN_REVIEWED_SCOPE`** and `manual_statement_review = NO GAP FOUND`.

The review covers the exact sealed Level 22 prefix and all 67 new declarations, including:

- the weighted odd-sum exponent invariant, both cap forms and odd-last lower bound;
- the literal even-tail identity and non-drop implication, with the frozen numerator and zero-time edge case;
- the exact NoCompWindow/ONC reduction and both open premises;
- all 16 fuel chunks and every strict small window from 3 through 4096;
- `mem_boolWords_iff`, the joint pair fold and all 13 non-rebel maxima, including `(65888,35)` and the absence of the rejected all-word value 527345;
- the cyclotomic family and the explicit `k=2` counterexample;
- all 450 axiom reports, 50 public checks and the recorded 11.575 GB peak.

The coordinator reran:

```bash
python3 .ultramath/smy1mb4r2/m8/audit_installed_release.py \
  --root . --out Collatz/Level23_EliminateOscillatingBranch/checks/independent-installed-release.json
```

The resulting JSON is byte-identical to m8's own report. It contains no failures. The reviewer did not invoke Lean; the coordinator's compiler checks are recorded separately in `11-lean.md`.

The rejected integration candidates that had inherited the all-word E table are not part of the release. Both `FiniteSupportNonTrapping` and `NoCompensatedDropWindow` remain OPEN, and `OscillatingNonCompensation` is derived only from the explicit no-window premise.
