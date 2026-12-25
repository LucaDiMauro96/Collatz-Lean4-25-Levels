# SIEGE — adversarial verification and release gate

## Replay

Run from `.ultramath/smy0ap7pj/m7/`:

```bash
./verify.sh
```

The script performs deterministic assembly twice and compares hashes, then runs
**exactly one** targeted command:

```bash
/usr/bin/time -v nice -n 10 lean \
  Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean \
  > checks/build.log 2> checks/build.time
```

It never invokes Lake and never builds the project or sealed Levels 1–15. After
the Lean check it runs the source/axiom gate, certificate/data gate, and
exact-integer numerical replays. `checks/build.time` is the authoritative wall
time and maximum-RSS record for the integrated build.

The final replay exited 0 in **24:23.63** with **14,172,684 KiB** maximum RSS.
It produced 423/423 standard-only public axiom reports, zero errors/warnings,
14 recorded attributes, and zero public-name apostrophes.
`checks/release-gate.json` contains `"pass": true`, and the finite structure
report contains `"status": "PASS"`.

To freeze a completed replay, run `python3 make_manifest.py`. This writes
`checks/SHA256SUMS` and `checks/release-manifest.json`, including the active
Lean version and source/data/log hashes.

## Gate matrix

| Attack | Checked resolution |
|---|---|
| Leading zeroes accidentally counted as internal | `zeroBits` uses unpadded `Nat.size`; internal witnesses require `p < size`; `double_zero_at_size`, zero/one edge theorems expose the vacuous external position. |
| Requested structural bound merely tested, not proved | Binary-recurrence proofs establish sharper parity forms for every `n`; alternating 21/42 certify sharpness. One million independent Python rows replay semantics and bounds. |
| Pigeonhole proved only with an unnecessarily strong premise | Kernel proof uses `n ≠ 0` and `zeroBits ≥ bitIslands`; the requested `+1` statement is a corollary. Separate examples show nonzeroness and premise sharpness. |
| Natural subtraction hides negative changes | Every potential/statistic difference is cast to `Int` before subtraction; exact `ring`/`linear_combination` decompositions are public theorems. |
| `+2` islands forces a new zero | Refuted at `35 → 53` and five further one-step examples. Valid replacement is the signed zero/popcount/island identity. |
| GrowthWitness restriction rescues compensation | Exact 16-row classification: `+2` only at `(1,1),(2,3),(3,1)`, with zero changes `0,-3,+1`; the first two fail. |
| Named GrowthWitness arithmetic accepted from the coordinator | Independent Lean and multiple Python audits refute it. Actual `I,Z,P,R3` are `(9,8,37,83) → (15,7,38,76)`, not the supplied values. Level 15's `ΔP=+1` is preserved. |
| “Prefix above first 00” is undefined or conflates absence with empty | Structural recursion on MSB-first bits returns `Option (List Bool)` strictly above the highest internal `00`; length/value and shortening have explicit semantics. |
| Prefix invariant is forced into Case A | Case B is kernel-proved: five GrowthWitness failures, equal-potential/equal-prefix counterexample at `(2,2,33)`, and strict growth plus strict lengthening at `(4,1,5)`. |
| Initial prefix formalization failure is hidden | `checks/prefix-initial-failure.log` preserves the missing-`Decidable` build. The final explicit instance compiles; the corrected mathematical assertion is then refuted rather than weakened. |
| Intermediate integration error is hidden | `checks/build-core.failed.log` preserves the superfluous `rfl` after the closing rewrite in `double_zero_at_size`. The redundant tactic was removed; `checks/build-core.log` and the final full build then passed. |
| Even-step drop is asserted as exactly `w-1` | Exact recurrence retains quotient parity and nonzero premise. Drop is `w` or `w+1`; only the valid at-least-`w-1≥2` inequality is proved. Explicit 0,2,4 counterexamples are included. |
| Conditional closure is presented as Collatz | `BoundedPotentialDrop Φ c` remains a global premise. No drift interface is inhabited. Standard convergence uses exact one/two-step simulation. |
| Finite scan becomes one monolithic kernel evaluation | 65,533 witnesses are divided into 253 + 255×256 entries. Each uses ordinary `decide`; final coverage is a separate 256-way quotient dispatch. Structure and all CSV witnesses are independently compared. |
| Python earliestness is exaggerated into an unsupported Lean claim | Full-table earliestness is external only. Lean proves finite witness existence and least constant 13 via the checked `n=31` obstruction; only the special 27/31 earliestness statements are also finite kernel decisions. |
| Hidden axioms/unsafe evaluation | Complete public `#print axioms` reports allow only `propext`, `Classical.choice`, `Quot.sound`. Static scans reject `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, custom axioms, implementation overrides, and kernel-skip options. |

## Numerical integrity anchors

The independently regenerated files have these deterministic SHA-256 values:

```text
38d22de24de5a72f5a09ad1d8d9931badc62ec7898a378601d7d3305aeefa4b7  data/reg_audit/first_drops.csv
89c0be1c9042b662732c2744230f9ea0881fb4538ee200043abd16d13f708001  data/StructuralAudit.json
122f3cd53a1b6afef7be47020627cd8d0a5210bb0a84e4047c75adc319343418  data/prefix_growth_audit.json
```

`data/audit.json` uses independent direct-integer and repeated-divmod bit
implementations for all `n < 65536`, all sixteen block orbits (80 intermediate
transitions), exact recurrences, and two different prefix conventions. The
regularized audit independently checks every earlier non-drop in its CSV.

## Scope and non-claims

The only universal convergence results are conditional on an explicitly
quantified global bounded-drop premise. Finite `c=13` evidence applies only to
`3≤n<65536`. Neither result supplies global drift, a global time bound, or
unconditional Collatz convergence. The literal combined objective is REFUTED;
the unmodified global objective remains NOT_YET.
