# Direction D: balanced finite-descent certificate

## Outcome and an important correction

The generator covers every `3 ≤ n < 4096`, using exactly **16** consecutive chunks of at most **256** inputs. Every input has an earliest strict value descent within `12 * Nat.size n`.

The requested suggestion that `27` is the unique maximum earliest-descent time is **false** on this range:

| `n` | `Nat.size n` | first `j ≥ 1` with `orbit n j < n` | `orbit n j` | `12 * Nat.size n` |
|---:|---:|---:|---:|---:|
| 27 | 5 | 59 | 23 | 60 |
| 703 | 10 | **81** | 628 | 120 |
| 1407 | 11 | **81** | 1256 | 132 |

The sharp maximum first-descent time is **81**, attained at exactly `703` and `1407`. The distinct true statement about `27` is that it uniquely maximizes `j / Nat.size n`, with ratio `59/5`; it is also the unique input with minimum slack `12 * Nat.size n - j = 1`.

## Files

- `generated/FiniteDescentCertificate.lean`: standalone source with sole `import Mathlib`, `warningAsError`, the two canonical orbit definitions, the finite component, 16 chunk certificates, and logical assembly.
- `generated/FiniteDescentComponent.inc.lean`: integration fragment. It assumes only the canonical `acceleratedStep` and `acceleratedOrbit` in `CollatzNonDescentRigidity`; it does not duplicate them.
- `generated/ExtremalAffineChecks.inc.lean`: optional six affine-identity/correction-bound instances for `27`, `703`, and `1407`, using direction A's generic theorems rather than additional numerical `decide` calls.
- `generate_certificate.py`: deterministic generator and concrete-semantics self-tests. It never invokes Lean or Lake.
- `audit_certificate.py`: manifest, source-shape, census arithmetic, and trajectory recursion audits.
- `generated/first_descent_3_4095.csv`: all 4093 first-descent records, including `S`, `C`, both sides of the affine identity, and the correction upper bound.
- `generated/trajectory_27.csv`, `generated/extremal_703.csv`, `generated/extremal_1407.csv`: every prefix through the first descent (60 + 82 + 82 = 224 rows).
- `generated/summary.json`: deterministic numerical and chunk summary.
- `generated/certificate_manifest.json`: direction H's integration schema: `lower = 3`, `upper = 4096`, and all 16 `{start,length,theorem}` records with fully qualified theorem names.
- `generated/manifest.json`: SHA-256 and byte counts for scripts, template, source, and data.
- `audit.log`, `cross_member_audit.log`, `idempotence.log`, `generation.log`: successful checks and honest runtime measurements.
- `COORDINATOR_VERIFICATION.md`: exact-source comparison, coordinator build/axiom evidence, and the measured RSS overage.

## Lean interface

`IsFirstDescent n k` means:

```lean
1 ≤ k ∧ acceleratedOrbit n k < n ∧
  ∀ j, 1 ≤ j → j < k → ¬ acceleratedOrbit n j < n
```

The main exported statements are:

- `exists_descent_below_4096`: for `3 ≤ n < 4096`, some `k` satisfies `1 ≤ k`, `k ≤ 12 * Nat.size n`, and `acceleratedOrbit n k < n`.
- `smallDescent_below_4096`: the same result with firstness, `k ≤ 81`, and `k = 81 → n = 703 ∨ n = 1407`.
- `firstDescent_maximum_81`: earliest descent 81 at both maximizers and the complete maximum classification on the range.
- `firstDescent_27`, `isFirstDescent_27`, `descent_27_value`: exact earliest time 59 and descended value 23 at `27`.
- `firstDescent_27_not_unique_maximum`: an explicit witness refuting the requested uniqueness suggestion.

Each `descent_chunk_XXX` is an ordinary `by decide` proof of a Boolean `List.range` check. The 15 full chunks have 256 inputs and the last has 253. `descentCertified_3_4093` is a balanced tree of 15 proved interval unions, not a monolithic finite enumeration. The fused `descentSearch` carries the current orbit value, avoiding quadratic bounded-existential or repeated-orbit evaluation in kernel reduction.

### Integration

Use direction A's canonical parent-namespace definitions and close that namespace before inserting `FiniteDescentComponent.inc.lean`; the fragment opens `CollatzNonDescentRigidity.Finite`. Do not also paste the standalone wrapper's duplicate definitions. Preserve suitable `maxRecDepth` / `maxHeartbeats` options. The coordinator confirmed that the repaired standalone source compiles with these settings; the final integrated module must still be rechecked.

Insert `ExtremalAffineChecks.inc.lean` only after direction A's `cycleOdds`, `cycleCorrection`, `two_pow_mul_orbit_eq_three_pow_mul_add_correction`, and `cycleCorrection_bound` are available. It is optional: the generic theorems already imply all six statements.

## Reproduction and checks

From this directory:

```bash
python3 generate_certificate.py
python3 audit_certificate.py
```

The audits verify:

- exactly 16 contiguous chunks covering `3..4095`, no larger than 256 inputs;
- sole `Mathlib` import, `warningAsError`, and absence of forbidden source tokens;
- no `decide` in the assembly theorem;
- all 4093 size bounds and stored affine/correction arithmetic;
- maximum 81 at exactly `[703, 1407]`, first descent 59 at `27`, minimum slack 1 and maximum ratio `59/5` only at `27`;
- every orbit, odd-count, recursive correction, odd-step sum, affine identity, and correction bound on the 224 stored trajectory prefixes;
- every manifest hash and byte count.

A separate read-only comparison with direction G's independent data passed for all 4093 census rows and all 224 trajectory prefixes; see `cross_member_audit.log`. Regeneration was byte-identical for every generated file; see `idempotence.log`.

## Verification limits and resources

No Lean or Lake process was run by this member, as required by the swarm. After the initial judge rejection, the `smallDescentCheck_sound` proof was repaired by explicitly converting the simplified disjunction `¬ k = 81 ∨ n = 703 ∨ n = 1407` into the required implication. The regenerated standalone source is byte-identical to the coordinator's repaired copy.

The coordinator's read-only logs record that this exact source compiled with exit status 0 in 7.26 seconds with an empty log. Its key axiom report for `firstDescent_27_not_unique_maximum`, `exists_descent_below_4096`, and `firstDescent_maximum_81` contains only `propext`, `Classical.choice`, and `Quot.sound`. See `COORDINATOR_VERIFICATION.md` for hashes and exact log paths. This is component evidence, not a final integrated-Level-17 or all-declaration audit.

The same coordinator timing file measured **7,024,348 KiB = 6.698940 GiB maximum RSS**. Therefore the requested **`<5GB` certificate RSS target was not met** by the standalone component build. `/usr/bin/time -v` separately measured the final Python generator at 0.04 seconds and 22,804 KiB maximum RSS; that Python number is not a Lean resource claim.

The read-only proof-pattern source was sealed Level 13 `CollatzCycleExclusion.lean`, especially its fused `descentSearch`, soundness/firstness lemmas, and interval union assembly. No sealed source was imported or modified. No global Collatz convergence or drift statement is made.
