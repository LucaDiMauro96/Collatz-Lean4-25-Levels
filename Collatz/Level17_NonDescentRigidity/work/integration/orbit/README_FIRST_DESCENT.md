# Direction I: abstract first-descent specification and bounded search

This directory's previous F direction is closed; the coordinator's repaired F copy is outside this component. The new I component does not alter that copy or rebuild the orbit/list API.

## Lean components

- `FirstDescentSearch.lean`: standalone, sole `import Mathlib`, `warningAsError`, `autoImplicit false`.
- `FirstDescentSearch.fragment.lean`: generated header-free equivalent for integration.
- `FirstDescentAccelerated.fragment.lean`: canonical `acceleratedOrbit` instantiation; no import/options and no redefinition of `acceleratedStep` or `acceleratedOrbit`.
- `first_descent_manifest.json`: ordering, prerequisites, hashes, and honest verification status.

For an arbitrary `o : ℕ → ℕ`,

```lean
IsFirstDescent o j :=
  1 ≤ j ∧ o j < o 0 ∧ ∀ i, 1 ≤ i → i < j → ¬(o i < o 0)
```

The generic component proves:

1. `isFirstDescent_unique`: two first-descent times are equal.
2. `exists_isFirstDescent_iff`: existence of a first descent is equivalent to existence of any positive strict descent. The forward minimum is obtained with `Nat.find`.
3. `exists_isFirstDescent_le_of_descent`: the first descent inherits a bound from any descent witness.
4. `searchFrom_sound`: a result of the ascending fuel search lies in the searched interval, descends, and has no skipped descent.
5. `searchFrom_complete`: any descent in the searched interval forces a result.
6. `search_sound`, `search_complete`, and `search_exists_some_iff`: bounded positive-search correctness and exact existence characterization.
7. `search_eq_none_iff`: `search o b = none` exactly means no candidate `1 ≤ d ≤ b` descends.
8. `search_some_eq_of_isFirstDescent`: a bounded result agrees with any supplied global first descent.

The wrapper defines `IsFirstAcceleratedDescent` and `firstAcceleratedDescent` as abbreviations and specializes the unfolded predicate, uniqueness, soundness, existence, `none`, and global-first theorems. These are conditional specifications of finite searches, not assertions that an arbitrary Collatz input eventually descends.

The component complements D's `Finite.descentSearch`: D supplies compiled fused finite certificates, while I supplies generic uniqueness, completeness, bounded existence, and negative-case reasoning. The `FirstDescent` and `Finite` namespaces and declaration names are disjoint.

## Audits

Run:

```bash
python3 audit_first_descent.py
python3 package_first_descent.py
```

`audit_first_descent.py` compares the recursive search with a naive chronological minimum over all 4,096 sequences of length 6 with values in `0..3`, and over accelerated-orbit prefixes for every `0 ≤ n ≤ 1407`. It passed 187,083 checks, including soundness, firstness, completeness, bounds, uniqueness, and the exact `none` case. Edge results are no strict descent for 0 and 1, first descent at time 1 for 2, and the finite anchors 27→59, 703→81, and 1407→81. These numerical checks do not assert a global theorem.

The source audit checks the sole import, header-free wrapper, namespace balance, required declarations, forbidden constructs, and four `Nat.find`/order API declarations. Logs are in `audit_first_descent.log` and `audit_first_descent.json`; checksums are in `SHA256SUMS_FIRST_DESCENT`.

Lean and Lake were not invoked by this member. Kernel elaboration, warning-free integration, axiom inspection, and RSS measurement remain coordinator checks; no such success is claimed here.
