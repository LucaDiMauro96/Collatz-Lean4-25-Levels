# Direction C deliverables

## Files for integration

- `Consequences.inc.lean` — the requested `30_Consequences` fragment for H's
  assembler. Header-free, namespace-balanced, with generic arithmetic and
  concrete wrappers around direction A's canonical interface.
- `NonDescentCore.lean` — autonomous sole-`Mathlib` source with
  `warningAsError true`; useful for isolated coordinator checking.
- `make_fragment.py` — reproducibly generates `Consequences.inc.lean` from the
  standalone core and the checked-in concrete-wrapper block.

The fragment exports `NonDescentPrefix`, the natural lower and truncated-gap
bounds, integer and exact natural-division forms, the sufficient descent
criterion, the rational non-strict bound, exact strict/equality equivalences,
and cycle/periodicity consequences. It does **not** assert the open universal
strict non-descent claim.

## Mathematical and source audit

- `NonDescentAnalysis.md` — derivations, exact replacements, the OPEN literal
  subclaim, integration notes, and explicit counterexamples.
- `audit_nondescent.py` — exact-integer and `Fraction` checks plus static source
  and fragment audits.
- `nondescent_audit.json`, `nondescent_audit.log` — machine- and human-readable
  results.
- `SHA256SUMS` — hashes of the final deliverables.

Reproduce without invoking Lean or Lake:

```bash
python3 make_fragment.py
python3 audit_nondescent.py
sha256sum -c SHA256SUMS
```

The hash check covers sources and deterministic JSON data. The `.log` file is
intentionally not pinned because the printed peak RSS may vary between runs.
No Lean/Lake compilation, warning check, kernel axiom report, or Lean RSS
measurement was performed by m7. The coordinator must run those gates serially.
