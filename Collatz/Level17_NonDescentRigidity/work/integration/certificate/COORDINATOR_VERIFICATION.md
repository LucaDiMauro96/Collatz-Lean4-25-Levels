# Coordinator verification report (read-only evidence)

This file records the coordinator/judge artifacts after the initial submission. **m4 did not invoke Lean or Lake.** The commands below are quoted from the coordinator's `.time` files, not commands run by this member.

## Exact repaired source

After applying the disjunction-to-implication repair to `FiniteComponent.template.txt` and regenerating, `cmp` confirmed that `generated/FiniteDescentCertificate.lean` is byte-identical to the coordinator's repaired copy:

`Collatz/Level17_NonDescentRigidity/work/components/FiniteDescentCertificate.lean`

Both have SHA-256:

`8d213498a7f2a3b7c64dfb90a66427f8e33853c2fe6071d82222d64dff5ef016`

The repair first extracts

```lean
have hraw : k ≤ 81 ∧ (¬ k = 81 ∨ n = 703 ∨ n = 1407) := by
  simpa [smallDescentCheck, hk] using h
```

and then constructs the required implication by eliminating `hne hk81` in the impossible branch. This avoids asking `simpa` to produce a syntactically different implication target directly.

## Component build

Coordinator artifacts:

- `Collatz/Level17_NonDescentRigidity/checks/component-D-repaired.log` (empty)
- `Collatz/Level17_NonDescentRigidity/checks/component-D-repaired.time`

The recorded command was:

```text
nice -n 10 lake env lean Collatz/Level17_NonDescentRigidity/work/components/FiniteDescentCertificate.lean
```

Recorded result: **exit status 0**, wall time **7.26 seconds**. With `warningAsError true`, the empty successful log is the coordinator's zero-warning component-build evidence.

Maximum resident set size was **7,024,348 KiB = 6.698940 GiB** (about 7.02 GB decimal). Thus the requested **`<5GB` certificate RSS target was not met** in this build. This is an actual coordinator measurement, not a prediction or a Python-memory claim.

## Key axiom audit

Coordinator artifacts:

- `Collatz/Level17_NonDescentRigidity/checks/component-D-key-axioms.log`
- `Collatz/Level17_NonDescentRigidity/checks/component-D-key-axioms.time`

The axiom-audit command exited 0 in 7.19 seconds and used 7,030,484 KiB maximum RSS. For each of

- `firstDescent_27_not_unique_maximum`,
- `exists_descent_below_4096`,
- `firstDescent_maximum_81`,

the report is exactly `[propext, Classical.choice, Quot.sound]`.

This is a **key-theorem** axiom report, not a claim that every declaration in the eventual integrated Level 17 module has already been audited. It also does not assert a final integrated build. Compilation and axiom status for the final assembled module remain coordinator release gates; the RSS requirement is explicitly unmet by the measured standalone component.
