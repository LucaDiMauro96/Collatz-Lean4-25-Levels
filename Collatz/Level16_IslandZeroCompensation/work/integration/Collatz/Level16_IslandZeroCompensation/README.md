# Level 16 — Island/zero compensation and regularized potential

## Status: the literal combined objective is REFUTED

This directory contains the standalone, checked Lean 4.33.1/Mathlib release in
`CollatzIslandCompensation.lean`. It does **not** assert global drift or
Collatz convergence. The false requested claims are retained as explicit
propositions and kernel-checked refutations; they are not silently replaced by
a preferred Case A narrative.

The following literal claims are false:

- universal `+2`-islands `⇒ +1`-zero compensation, both for one accelerated
  step and for block endpoints;
- the same assertion restricted to the sixteen Level 15 GrowthWitness rows;
- regularized descent or shortening of the precisely defined internal-`00`
  prefix, even when restricted to those sixteen rows;
- the exact even-step drop of `w - 1`, and the recurrence without its nonzero
  quotient premise;
- finite `c = 12` for `regPotential 3` on `3 ≤ n < 65536`;
- the numerical values supplied in the request for the named
  `(r,e,m) = (1,4,116507)` row.

The unmodified global drift/Collatz goal remains **NOT_YET**: no global drift
interface is inhabited here. Convergence occurs only as a conclusion from an
explicit global bounded-drop premise.

## 1. Unconditional structural theorems

The definitions are exactly the canonical ones based on
`Nat.bits.count true`, XOR/right-shift transition count, and unpadded binary
size. In particular, `zeroBits` excludes implicit leading zeroes.

The module proves the parity-sharp bounds

```lean
bitIslands n + n.bodd.toNat ≤ 2 * Nat.popCount n
bitIslands n ≤ 2 * zeroBits n + n.bodd.toNat
```

for every natural number. Hence `bitIslands n ≤ 2 * zeroBits n + 1`, which is
stronger than the requested `+2` bound for `n ≥ 1`. Alternating inputs 21 and
42 certify sharpness of both parity forms. `bitIslands_mod_two` gives the exact
transition parity, and `testBit_transition` gives pointwise XOR semantics.

The internal pigeonhole theorem is also stronger than requested:

```lean
n ≠ 0 → zeroBits n ≥ bitIslands n →
  ∃ p < Nat.size n, (n / 2 ^ p) % 4 = 0
```

The requested `zeroBits ≥ bitIslands + 1` version is
`exists_internal_double_zero`. The bound `p < size` is essential:
`double_zero_at_size` records the vacuous implicit-leading-zero position, while
`zero_leading_zero_edge` and `one_leading_zero_edge` show why it must not be
confused with an internal pair. `double_zero_iff_testBit` gives the exact
adjacent-bit meaning. Nonzeroness and the premise strength are audited by
explicit edge/counterexample theorems.

## 2. Exact compensation is an identity, not a zero-growth law

All changes are signed `Int` differences. The module proves

```text
ΔP   = ΔzeroBits + 2 ΔpopCount + ΔbitIslands
ΔR_w = w ΔzeroBits + (w + 2) ΔpopCount + ΔbitIslands.
```

Equivalently it first proves `ΔP = Δsize + ΔpopCount + ΔbitIslands` and the
weighted analogue, then uses `size = zeroBits + popCount`. Under an exact `+2`
island hypothesis, `barrierPotentialChange_of_islands_plus_two` and
`regPotentialChange_of_islands_plus_two` substitute `2` into these identities;
the growth-iff corollaries give the exact criterion. This is the valid
compensation statement. It does not imply that zeroes increase.

At `35 → 53`, islands are `3 → 5`, zeroes are `3 → 2`, barrier potential is
`12 → 15`, and `regPotential 3` is `27 → 31`. The same `+2`/`-1` island/zero
pattern is kernel-checked at 67, 71, 131, 135, and 143.

Among the sixteen GrowthWitness endpoints, exactly `(r,e) = (1,1), (2,3),
(3,1)` have island change `+2`; their zero changes are respectively `0`, `-3`,
and `+1`. The first two refute compensation.

### Named-row correction

For `(r,e,m) = (1,4,116507)`, the actual accelerated block is
`233013 ↦ 21845` in five steps:

| quantity | start | end |
|---|---:|---:|
| size | 18 | 15 |
| popCount | 10 | 8 |
| bitIslands | 9 | 15 |
| zeroBits | 8 | 7 |
| barrierPotential | 37 | 38 |
| regPotential 3 | 83 | 76 |

Thus `ΔP = +1`, agreeing with Level 15, and `ΔR_3 = -7`. The supplied values
`I:7→17`, `Z:7→9`, `P:34→44`, `R:78→89` are false under the canonical
definitions. `named_growth_case_actual`,
`named_growth_case_alleged_values_refuted`, and the prefix component's two
named-row theorems preserve both the correction and the refuted prompt data.

## 3. Precise prefix analysis: Case B, not Case A

`internalDoubleZeroPrefix` scans the significant bits from most to least
significant and returns the bits strictly before the first (highest) adjacent
`00`. Its result is an `Option`: absence of an internal pair is not conflated
with an empty prefix. Prefix value interprets the returned bits in MSB-first
order. `prefixShortens` is false unless both prefixes exist and the second is
strictly shorter.

All sixteen regularized-value and prefix-length pairs are kernel-checked.
Exactly five GrowthWitness coordinates fail descent-or-shortening:

```text
(2,1), (2,2), (3,1), (4,1), (4,2).
```

At `(2,2,33)`, `131 ↦ 74`, the regularized potential is `33 → 33`, and both
nonempty prefixes have length one. The stronger unrestricted counterexample
`(r,e,m) = (4,1,5)` gives `79 ↦ 202`, regularized growth `34 → 38`, prefix
length `1 → 2`, and prefix value `1 → 3`. Therefore failure is not an artifact
of the `none` convention. These are explicit Case B erosion certificates.

## 4. Exact regularized even steps and conditional Lyapunov closure

For even `n` with `n / 2 ≠ 0`, the checked recurrence is

```lean
regPotential w (n / 2) + w + (n / 2) % 2 = regPotential w n.
```

The drop is exactly `w` or `w + 1`, according to quotient parity. For `w ≥ 3`,
the proved weaker consequence is a drop of at least `w - 1 ≥ 2`, not an exact
`w - 1` equality. At `w = 3`, input 4 has drop 3 and input 2 has drop 4.
At zero, omitting the nonzero premise makes the displayed identity false.

`BoundedPotentialDrop Φ c` explicitly quantifies over every `n ≥ 3`, requires
positive time, and retains the bound `c * Nat.size n`. Given this premise and
`1 ≤ c`, strong induction on `Φ n` proves accelerated convergence. Exact
one/two-step simulation proves standard convergence. No inhabitant of
`PotentialDriftHypothesis` or `RegularizedPotentialDriftHypothesis` is
constructed.

## 5. Finite regularized audit and balanced certificate

`RegWorks c` is finite and means that every `3 ≤ n < 65536` has a strict
`regPotential 3` drop at a positive time at most `c * Nat.size n`.

The balanced ordinary-kernel certificate proves `finite_reg_c13 : RegWorks 13`
and `finite_reg_c13_isLeast : IsLeast {c | RegWorks c} 13`. It uses one chunk
of 253 entries followed by 255 chunks of 256 entries, with 65,533 explicit
witnesses and a separate 256-way dispatch. There is no monolithic finite
`decide`, no `native_decide`, and no external project import.

The independent Python audit scans times in increasing order and independently
replays every earlier non-drop. It finds:

- `c = 12` fails exactly at 27 and 31;
- the first drops are `27 ↦ 20` at `k = 64` and `31 ↦ 20` at `k = 61`;
- both start at regularized potential 26 and end at 23;
- the maximum first-drop time is 132 at 45127;
- the least integer constant on this finite range is 13.

Lean kernel-checks the finite witnesses and the least-`c` statement. Python,
not an unsupported Lean minimality assertion, audits earliestness of the full
CSV. The separate `reg_n27_first_drop` and `reg_n31_first_drop` Lean theorems
additionally check those two finite earliestness claims directly.

## Verification and data

The module's only import is `Mathlib`; `warningAsError` is on. Assembly emits
an axiom report for every public declaration. The release gate checks standard
axioms only, attributes, public-name apostrophes, forbidden constructs/options,
and build diagnostics.

The final integrated build passed in 24:23.63 with 14,172,684 KiB maximum RSS:
423/423 public axiom reports contain only the three permitted axioms, with zero
errors/warnings and no missing or unexpected reports. The certificate/data gate
also passes for all 65,533 entries and 256 dispatch branches.

Paths are relative to `.ultramath/smy0ap7pj/m7/`:

- `checks/build.log`, `checks/build.time`: authoritative integrated Lean build;
- `checks/source-audit.json`, `checks/axioms-summary.json`,
  `checks/release-gate.json`: source and complete public axiom gates;
- `checks/finite-certificate-structure.json`: chunk/dispatch and all-witness
  agreement with the regenerated CSV;
- `data/reg_audit/summary.json`, `data/reg_audit/first_drops.csv`: finite
  earliest-drop audit;
- `data/audit.json`: two-implementation primitive/block/prefix audit;
- `data/StructuralAudit.json`: one-million-input structural replay;
- `data/prefix_growth_audit.json`: exact sixteen-row prefix replay;
- `data/growth_audit_summary.json`: independent named-row and compensation
  audit with prompt-arithmetic correction.

See `proof.md` for the proof architecture and `SIEGE.md` for replay commands,
adversarial checks, resource logs, and scope limitations.
