# Level 15 — multi-step barrier dynamics (adversarial release)

## Status

The unmodified literal objective is **REFUTED**. Corrected arithmetic and
conditional results are proved; finite computation is restricted to
`3 ≤ n < 65536`; neither uniform drift nor Collatz convergence is asserted
unconditionally.

| Objective | Status | Checked declaration / evidence |
|---|---|---|
| Universal even-step island invariance | **REFUTED** | `requestedEvenIslandInvariance_refuted`, `not_even_step_bitIslands_invariant` |
| Universal even-step potential drop exactly one | **REFUTED** | `requestedEvenPotentialDropOne_refuted`, `not_even_step_barrierPotential_drop_one` |
| Corrected one-halving laws | **PROVED** | `bitIslands_div_two`, `barrierPotential_div_two`; exact `mod 4` cases |
| Unadjusted `e`-step law `P(n/2^e)+e=P n` | **REFUTED** | `not_barrierPotential_div_two_pow_uncorrected` |
| Corrected `e`-step law | **PROVED** | `barrierPotential_div_two_pow`: add the final quotient's parity |
| Odd-run island law `+2` | **REFUTED** at every admissible pair | `bitIslands_odd_run_ne_add_two` |
| Odd-run collapse, size, popcount and potential | **PROVED** | `bitIslands_odd_run`, `size_two_pow_mul_sub_one`, `popCount_two_pow_mul_sub_one`, `barrierPotential_odd_run` |
| `r` odd steps then `e` even steps | **PROVED** | `acceleratedOrbit_odd_run`, `acceleratedOrbit_odd_then_even`; no `Odd m` premise is needed for the orbit law |
| Signed block difference | **PROVED** in `Int` | `scaled_block_difference`, `acceleratedOrbit_odd_then_even_scaled_difference` |
| All `1 ≤ r,e ≤ 4` residue classes | **PROVED** | `smallBlockTable_valid`, `smallBlockTable_complete`, `smallBlock_dvd_iff_residue`; positivity of `m` is explicit |
| Exact signed block potential change and sign test | **PROVED** | `blockPotentialChange_eq`, `blockPotentialChange_sign` in `Int` |
| Potential signs of all 16 valid residues | **PROVED: each admits drop, zero, and growth** | `smallBlock_residue_all_potential_signs`, 48 explicit odd positive witnesses; residue alone does not determine sign |
| Unadjusted block potential law | **REFUTED** | `requestedBlockPotentialDrop_refuted` |
| Corrected block potential law | **PROVED** | `block_potential_corrected` |
| Double-zero shift and `n % 8 = 0` barriers | **PROVED** | `hasDoubleZeroAt_div_two`, `hasDoubleZeroAt_shift_of_even`, `barriers_zero_one_of_mod_eight` |
| Is `Even` necessary for the double-zero shift? | **NO — PROVED** | the equivalence `hasDoubleZeroAt_div_two` needs no parity hypothesis |
| Same-position persistence / position monotonicity | **REFUTED** | `same_position_halving_persistence_refuted`, `barrier_position_monotonicity_refuted` |
| Finite/global `c = 12` drop request | **REFUTED** | `requestedC12_refuted`, `finite_c12_refuted`, `global_c12_refuted` |
| Finite replacement `c = 13`, `3 ≤ n < 65536` | **PROVED in the main module** | `finite_c13` |
| Least natural constant on that range | **PROVED** by the integration extension | `finite_c13_isLeast`; independently replayed data give failure set `[31]` for `c = 12` |
| Bounded global `P`-drop implies both conjectures | **CONDITIONAL — PROVED** | `collatzConjectures_of_boundedBarrierPotentialDrop`; the global premise is an argument |
| Exact Level-12-shaped weighted drift implies both conjectures | **CONDITIONAL — PROVED** | `collatzConjectures_of_bitPotentialDrift` |
| Does global `P`-drop yield that weighted predicate? | **NOT YET** | no such implication is claimed; `barrier_drop_same_time_weighted_counterexample` refutes same-time witness reuse |
| General non-divisibility cross-cut potential correction | **NOT YET** | numerical audits are not promoted to Lean theorems |
| Uniform/global drift or unconditional Collatz | **NOT YET** | intentionally absent |

## Files

- `CollatzBarrierDynamics.lean` — the required standalone module containing
  algebra, counterexamples, double-zero and small-block dynamics, the revised
  potential-sign classification, conditional closure, and the full 256-chunk
  `finite_c13`/`finite_c13_isLeast` certificate.
- `FiniteC13.lean` — an optional separately compiled provenance copy of the
  finite certificate. It is not imported or needed by the main module.
- `proof.md` beside this file gives the mathematical argument and exact scopes.
- `SIEGE.md` beside this file records the release gate and unresolved goals.

All paths in this document are relative to this member's assigned directory,
`.ultramath/smy04kdb7/m4/`. Nothing is installed into the project tree.

## Build and audit

From `.ultramath/smy04kdb7/m4/`:

```bash
python3 assemble.py
nice -n 10 lean Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean
python3 audit_release.py
python3 independent_audit.py
python3 audit_finite_certificate.py
# The required main compile is isolated and high-resource; no concurrent Lean jobs.
# Optional provenance-only replay:
# nice -n 10 lean Collatz/Level15_MultiStepBarrierDynamics/FiniteC13.lean
python3 data/audit_blocks.py
```

The main module has 418 public declarations and 418 axiom reports. Its
attributes are `simp` and `reducible`; no public declaration name contains an
apostrophe. The optional finite provenance module has 271 declarations and
reports, with only `reducible`. Every reported axiom set must be a subset of
`propext`, `Classical.choice`, and `Quot.sound`.

Both modules have sole import `Mathlib` and `warningAsError`. There is no
`sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, custom axiom,
or kernel-skip setting. `maxRecDepth` is used only for ordinary nested
reduction, never to skip a proof obligation.

Final local replays were clean: the combined main module took 1217.07 s with
14,717,812 kB peak RSS, and the optional augmented finite copy took 1230.58 s
with 13,452,632 kB peak RSS. These must remain isolated compiles on this 15 GiB VM. Exact logs and hashes are in
`VERIFICATION.md` and `../../checks/`.

## Finite certificate and independent data

The main module contains the full finite body with 256 consecutive chunks. The optional `FiniteC13.lean` retains the same certificate separately. Chunk zero has 253 entries;
the others have 256, so every chunk is within the required 128–256 range.
Each entry supplies an explicit positive time and uses ordinary `decide` for
membership and the strict potential drop. The final `finite_c13` proof combines
all chunk theorems in order; it is not a monolithic enumeration.

The original certificate source SHA-256 is
`8f9012388f47ccc350bba5d3e520971b724db940229bb6aa169432c584c8f1fa`.
The integration adds complete axiom reports and `finite_c13_isLeast`; the
source audit reconstructs the optional finite file exactly from the pinned
original, report commands, and separately stored extension. The main assembler
splices the same proof body without duplicating canonical definitions.

`audit_finite_certificate.py` independently replays every supplied witness,
checks all earlier times, validates every CSV row, and checks chunk boundaries
and final dispatch. Its result: 65,533 starts, `c = 12` failure set exactly
`[31]`, least natural constant 13, maximum first drop 133 at `45127`, and the
ratio-maximizing witness `k = 62`, `size = 5` at `n = 31`.

These are finite facts only. They do not inhabit either global drift predicate.

The revised block audit `data/audit_blocks.py` independently checks 15,360
potential formulas/signs and all 48 witnesses. Every valid residue admits all
three signs; `blockPotentialChange_sign` is the exact replacement test.
