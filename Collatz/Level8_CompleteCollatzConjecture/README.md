# Collatz — Level 8: master architecture

Standalone Lean 4/Mathlib module collecting the proof terms of earlier levels and adding canonical equivalences,
the conditional Diophantine/Lyapunov closure, and a kernel-verified hierarchical record. **It does not prove the
Collatz conjecture unconditionally.** The sources of Levels 1–7 are unchanged. The actual Level 1
path is `Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

## Status conventions

- **[P]**: result proved in ZFC, with no undischarged open premises.
- **[C]**: implication or equivalence proved with every input explicit.
- **[H]**: open problem; no inhabitant is constructed.
- **[X]**: counterexample or check delimiting an inference.
- **[L]**: bibliographic source, distinct from the Lean proof.

## Overview of the eight levels

| Level | Content | Status |
|---|---|---|
| **1 — Terras** | Bijection modulo `2^k`, Bernoulli measure, `terras_density` | **[P]**, 159/159 |
| **2 — Korec** | `binaryShannonEntropy`, sublinear decay, and `BoxAsDyadic` | **[P]**, 156/156 |
| **3 — Diophantine rigidity** | Böhm–Sontacchi, `S=1` classification, logarithmic reduction | **[P]/[C]**, 116/116 |
| **4 — 2-adic bridge** | `ZMod (2^k)` tower, `Coherent2AdicInt`, finitary programme | **[P]/[C]**, 386/386 |
| **5 — Frontier architecture** | `Nat.size`, pigeonhole `i+p≤2^L`, reductions | **[P]/[C]/[H]**, 345/345 |
| **6 — Continued fractions** | Legendre, convergents, periods `k≤12`, carry balance | **[P]/[C]/[H]**, 334/334 |
| **7 — Penultimate bridge** | Periods `k≤19`, cutoff 572, Carry ↔ Level 8, Baker + Sharp Comparison | **[P]/[C]/[H]**, 245/245 |
| **8 — Master architecture** | Standard ↔ Accelerated, master equivalences, conditional closure, and record | **[P]/[C]/[H]**; does not inhabit the conjecture |

## 1. The two canonical formulations [P]

`AcceleratedCollatzConjecture` is

```lean
∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1
```

and `StandardCollatzConjecture` is

```lean
∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, standardStep^[m] n = 1
```

`standardStep` is the ordinary formula called `collatzStep` at Level 1. `acceleratedCollatz_iff_standardCollatz`
proves the exact equivalence in ZFC.

Every accelerated even step costs one standard step; every odd step costs the pair `x ↦ 3x+1 ↦ (3x+1)/2`.
The reverse view distinguishes an accelerated state from the intermediate state after a standard odd step. The second case
cannot equal `1`. Hence arrival at `1` in one formulation yields arrival in the other.

Kernel checks: `3` reaches `1` in 7 standard steps and 5 accelerated steps; the trivial cycle lasts 3 standard steps and 2
accelerated steps. Zero remains fixed under both maps.

## 2. Master equivalences [P]

`collatz_master_equivalences` proves:

1. `AcceleratedCollatzConjecture ↔ CarryOverflowNonPersistence`;
2. `AcceleratedCollatzConjecture ↔ GlobalOrbitBounded ∧ OnlyTrivialPositiveCycles acceleratedStep`;
3. `AcceleratedCollatzConjecture ↔ BoxPointwise (fun n => ∃ m, acceleratedOrbit n m = 1)`.

For Carry, positive strict descent gives arrival at `1` by well-founded induction; conversely, arrival at `1` supplies
a descent witness. Thus Carry is not a weaker partial result than the conclusion.

For boundedness + trivial cycles, a bounded orbit has a finite repetition and therefore meets a periodic point;
positivity and cycle exclusion identify it as `1` or `2`. Conversely, arrival at `1` bounds the prefix and the
`1 ↔ 2` tail.

`BoxPointwise P` is exactly `∀ n, 0 < n → P n` (equivalently `1 ≤ n`): the fourth form is the same accelerated
conclusion, not an additional modal or metatheoretic principle.

## 3. Diophantine closure and descent [C]/[H]

The theorem `collatz_of_diophantine_and_descent_frontier` has two input groups:

### `cycles`

- `EffectiveBakerLogLinearTail c kappa 19`;
- `SharpCorrectionComparison c kappa ResidualLargeCycleData`.

`ResidualLargeCycleData` requires `NontrivialLargeCycleData` and `S ≠ 1`, where `NontrivialLargeCycleData` contains
`n≥3`, `19<k`, actual return, and `S=cycleOdds n k`. The lower bound, upper bound, and comparison therefore share the same
actual witness:

```text
c/k^κ ≤ Δ < SharpLinearUpper n k S ≤ c/k^κ
```

is a contradiction. Baker alone is insufficient.

The cases `k≤19` and `S=1` are instead **[P]**: the `Fin 573 × Fin 20` certificate covers 10,830 nontrivial orbits, with
optimal affine cutoff 572, and the one-odd classification preserves both representatives `(1,2,0)` and `(2,2,1)`.

### `divergence`

`LyapunovFrontier` contains **both** open propositions:

- `DiophantineFinitePrefixRigidity`, which supplies `HasOddFrequencyLimSupBelow n thetaCrit` for `n>1`;
- `LyapunovDescentHypothesis`, which converts that frequency into `∃N≥1, acceleratedOrbit n N < n`.

The frequency premise is not discarded: rigidity feeds Lyapunov and produces strict descent. Boundedness
follows by strong induction; boundedness + cycle exclusion gives arrival at `1`.

Finally, `acceleratedCollatz_iff_standardCollatz` transports the conclusion to standard form. No metatheoretic
`Δ_MK` assumption is used.

### Explicit redundancy

`accelerated_of_legacy_rigidity_and_lyapunov` proves that rigidity + Lyapunov alone suffice for the accelerated
conclusion. Baker/Sharp are therefore redundant in the combined closure, while retaining independent content for
`OnlyTrivialPositiveCycles`. They are not presented as necessary conditions.

## 4. Verified hierarchical record [P]

`DeltaZFC_Collatz_Hierarchy` is not a collection of `Prop` labels: it is a `Type` whose fields are inhabited by proof terms already
elaborated in the module:

| Field | Actual content |
|---|---|
| `terras_density` | `CollatzDeltaErgodic.terras_density` |
| `korec_density_one` | `CollatzSublinearEntropy.korec_dyadic_density_one` |
| `boehm_sontacchi` | Integral identity from the Level 3 core |
| `coherent_2adic_witness` | A `Coherent2AdicInt` witness, `natTo2Adic 1` |
| `constructive_pigeonhole` | `i+p≤2^L` from `CollatzLevel5Bounded` |
| `legendre_criterion` | `CollatzContinuedFractions.legendre_of_exact_hypothesis` |
| `small_period_19` | `CollatzLevel7FiniteKernel.smallPeriod19_fin_certificate` |
| `standard_equivalence` | `acceleratedCollatz_iff_standardCollatz` |
| `master_equivalences` | `collatz_master_equivalences` |
| `conditional_frontier_closure` | Universal closure from the two open groups |

The record contains no inhabitant of `DiophantineDescentFrontier`: only the conditional implication. A structure with
fields `terras_density : Prop` or `collatz_certificate : Prop` would prove nothing; here every field is a proof.

The module includes the complete proof terms of Levels 1, 2, 4, 5, 6, and 7, plus the Level 3 core already present in
Level 6 to avoid duplicate redefinitions. It does not import those levels: its only import is `Mathlib`.

## 5. Boundaries that are not hidden

- The finite certificate does not cover `k>19` or large periods with small reduced denominator.
- `S=1` does not imply that the initial point is `1`: the second representative is essential; the conclusion `n=1` also
  requires the initial point to be odd.
- Baker without comparison does not exclude cycles. The abstract family is not an actual cycle.
- Rigidity is a third open statement visible inside the divergence branch, not a consequence of Baker or Carry.
- Rigidity + Lyapunov suffice by themselves for Level 8; Baker/Sharp are unnecessary in the combined theorem.
- Carry is already equivalent to Level 8 and is therefore not an independent partial reduction.
- Terras and Korec are density results, not pointwise proofs; the pigeonhole alone neither excludes cycles nor produces `1`.
- Zero does not reach `1`, so the positive domain is essential.

## 6. Verification and reproduction

Final measurements:

- direct build with no diagnostics;
- `lake build Collatz`: **8,714 jobs**;
- `lake build`: **8,726 jobs**;
- **1,878/1,878** public reports containing only standard axioms, plus 10 private declarations covered by the build;
- **59,687** independent assertions;
- Siege gate **`PROVED #8`**;
- complete `#print axioms` table, including `@[simp]` and names with apostrophes.

From the repository root:

```bash
python3 Collatz/Level8_CompleteCollatzConjecture/work/assemble.py
lake env lean Collatz/Level8_CompleteCollatzConjecture/CollatzMasterArchitecture.lean
lake build Collatz
lake build
python3 Collatz/Level8_CompleteCollatzConjecture/work/audit_source.py
python3 Collatz/Level8_CompleteCollatzConjecture/work/generate_axioms.py
lake env lean Collatz/Level8_CompleteCollatzConjecture/checks/Axioms.lean
python3 Collatz/Level8_CompleteCollatzConjecture/work/check_axioms.py
python3 Collatz/Level8_CompleteCollatzConjecture/work/independent_checks.py
```

For hashes, run from the level directory:

```bash
sha256sum -c checks/SHA256SUMS
```

`VERIFICATION.md` contains the complete axiom table; `proof.md` records the gate and clean argument. The only
final result claimed is the architecture and equivalences actually proved, not the open conjecture.
