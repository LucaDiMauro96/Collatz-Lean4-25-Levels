# Verification ledger

All paths below are relative to `.ultramath/smy04kdb7/m4/`.

## Main standalone module

Source: `Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean`

SHA-256: `d5865436ab7d10e5a94e55dc3a2e61c9f42ed59ade117c30e86d6a923cf5aa7b`

Local command:

```bash
nice -n 10 lean Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean
```

Result in `checks/build.log`: exit 0, zero errors/warnings, elapsed 1217.07 s,
maximum RSS 14,717,812 kB. The source import is exactly `import Mathlib`.
`warningAsError` and `autoImplicit false` are enabled; ordinary nested kernel reduction uses the global option `maxRecDepth 10000`.

`checks/source-summary.json` and `checks/axioms-summary.json` record 418 public
declarations, 418 `#print axioms` targets, 418 parsed reports, no missing
public target, attributes `simp` and `reducible`, and no apostrophe declaration name.
Every axiom set is a subset of `{propext, Classical.choice, Quot.sound}`.

Representative checked statements:

```lean
theorem barrierPotential_div_two_pow {n e : Nat} (he : 1 ≤ e)
    (hdvd : 2 ^ e ∣ n) (hm : n / 2 ^ e ≠ 0) :
    barrierPotential (n / 2 ^ e) + e + (n / 2 ^ e) % 2 = barrierPotential n

theorem bitIslands_odd_run {r m : ℕ} (hr : 1 ≤ r) (hm : Odd m) :
    bitIslands (2 ^ r * m - 1) = bitIslands (m - 1) + 1

theorem acceleratedOrbit_odd_then_even (r e m : Nat)
    (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    acceleratedOrbit (2 ^ r * m - 1) (r + e) = (3 ^ r * m - 1) / 2 ^ e

theorem block_potential_corrected {r m e : Nat}
    (hr : 1 ≤ r) (hm : Odd m) (he : 1 ≤ e)
    (hdvd : 2 ^ e ∣ (3 ^ r * m - 1)) :
    barrierPotential ((3 ^ r * m - 1) / 2 ^ e) + e +
      ((3 ^ r * m - 1) / 2 ^ e) % 2 = barrierPotential (3 ^ r * m - 1)
```

The revised block interface includes, in `Int`:

```lean
def blockPotentialChange (r e m : Nat) : Int :=
  (barrierPotential (acceleratedOrbit (2 ^ r * m - 1) (r + e)) : Int) -
    (barrierPotential (2 ^ r * m - 1) : Int)

theorem blockPotentialChange_eq {r e m : Nat}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : Odd m) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    blockPotentialChange r e m = blockPotentialDifferenceFormula r e m

theorem smallBlock_residue_all_potential_signs {r e : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    let md := smallBlockDropWitness r e
    let mz := smallBlockZeroWitness r e
    let mg := smallBlockGrowthWitness r e
    Odd md ∧ Odd mz ∧ Odd mg ∧
      md % 2 ^ e = smallBlockResidue r e ∧
      mz % 2 ^ e = smallBlockResidue r e ∧
      mg % 2 ^ e = smallBlockResidue r e ∧
      blockPotentialChange r e md < 0 ∧
      blockPotentialChange r e mz = 0 ∧
      0 < blockPotentialChange r e mg
```

The main file also directly contains `blockPotentialChange_eq`,
`blockPotentialChange_sign`, `smallBlock_residue_all_potential_signs`,
`finite_c13`, and `finite_c13_isLeast`; no import of the optional finite copy
is needed. The exact weighted and barrier drift predicates are separate.
Conditional closure theorems consume their global hypotheses; neither
hypothesis is inferred from finite data.

## Optional standalone finite provenance copy

Source: `Collatz/Level15_MultiStepBarrierDynamics/FiniteC13.lean`

This optional copy is not the required interface: the same certificate is
already integrated in `CollatzBarrierDynamics.lean` and covered by its 418
reports. The separate copy preserves an independent provenance replay.

Current SHA-256: `97415863177a40742fb1ad2fc2c4d07264f02de42d92fe376a74af450447eaa0`

Original certificate SHA-256:
`8f9012388f47ccc350bba5d3e520971b724db940229bb6aa169432c584c8f1fa`.
The original is pinned at `components/FiniteC13.origin.lean`. The current file
is exactly the original plus 262 generated public axiom reports and the
separately pinned `finite_c13_isLeast` extension with its report.

Principal statements:

```lean
theorem finite_c13 : ∀ n ∈ Finset.Icc 3 65535, DropWithin 13 n

theorem finite_c13_isLeast {c : Nat}
    (hc : ∀ n ∈ Finset.Icc 3 65535, DropWithin c n) : 13 ≤ c
```

The original compile is recorded in `checks/finite-c13-origin.log` and
`checks/finite-c13-origin-resource.log`: exit 0, zero errors/warnings,
25:34.71 wall time, maximum RSS 13,274,120 kB. It covers the original proof
body, not the new least-constant extension.

The complete augmented module was independently replayed locally with
`verify_finite.sh`. `checks/finite-c13-build.log` records exit 0, zero
errors/warnings, elapsed 1230.58 s (20:30.58), maximum RSS 13,452,632 kB,
and all 271 axiom reports, including `finite_c13_isLeast`. The replay source
hash is pinned in `checks/finite-c13-replay-source.sha256`.
`checks/siege-gate.json` is green with 418 combined-main reports and 271
optional finite-copy reports.

## Independent computations

- `checks/finite-structure.json`: 256 chunks, sizes 253–256, complete ordered
  dispatch, 65,533 independently replayed earliest witnesses, `c12 = {31}`,
  least integer 13, maximum first drop 133 at 45127.
- `data/integration-numerical.json`: 32,768 odd-run cases, 32,767 positive
  even cases, 988 block-orbit checks, 4,096 small-residue checks, 2,048
  double-zero checks, and 1,664 exact standard-simulation checks.
- `checks/finite-independent-crosscheck.log`: independent Python and C++
  outputs are byte-identical after newline normalization.
- `checks/idempotence.log`: assembly leaves the main source hash unchanged.
- `checks/block-potential-independent.log` and `data/audit_summary.json`:
  15,360 exact block-potential formula/sign checks and all 48 drop/zero/growth
  witnesses pass. Every valid residue admits all three signs, so the exact
  threshold test replaces any residue-only sign classification.

The numerical scripts use arbitrary-precision integers and independent binary
formulas. None of these computations is used to discharge a global premise.

## Source policy

Scans reject `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`,
custom axioms, kernel-skip options, extra imports, and warnings. No Lake or
full-project build was run. Git comparison cannot certify the sealed baseline
because the existing sealed directories are untracked; the actual status and
this limitation are preserved in `checks/sealed-and-imports.log`.
