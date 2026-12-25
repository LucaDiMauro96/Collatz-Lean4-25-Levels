# Level 12 — Bit Entropy Potential

Standalone Lean 4.33.1/Mathlib development for Hamming weight, zero bits, binary runs, and discrete potential. **It does not prove Collatz unconditionally.** Levels 1–11 are unchanged; the only Lake change is the new root `Collatz.Level12_BitEntropyPotential.CollatzBitPotential`.

## Decisive correction

The requested certificate `k ≤ 12 * Nat.size n` for every `3 ≤ n < 16384` is **false**. At `n = 27`, `Nat.size 27 = 5`, but every `k` satisfies `k ≤ 2 * cycleOdds 27 k`. Hence no strict witness `2 * cycleOdds n k < k` exists.

The orbit reaches 1 at time 70 with 41 odd states; afterwards, the `1 ↔ 2` cycle maintains margins 12/13. The module proves `no_goodTime_27`, `bitWindow_12_16384_false`, and `not_linearBitWindowCollatzConjecture` using only the ordinary kernel, without `native_decide`.

Six small chunks instead certify the valid part for `3 ≤ n < 27`. The complete Python profile counts 14,753 successes and 1,628 absences over 16,381 inputs; the maximum finite ratio is `65/14`. This is a separate numerical audit, not a Lean certification of the individual rows.

## Conventions

- **[P]**: unconditional theorem in ZFC.
- **[C]**: consequence with an explicit premise.
- **[H]**: open proposition not inhabited here, namely `BitPotentialDriftHypothesis`.
- **[X]**: counterexample or refuted formulation.

## Overview of the twelve levels

| Level | Actual content | Frontier |
|---|---|---|
| 1 — Terras Density | Dyadic prefixes, Euler product, density | [P]; no global pointwise convergence |
| 2 — Sublinear Entropy | Binomial entropy and sublinear Korec contraction | [P]; does not imply pointwise truth |
| 3 — Diophantine Rigidity | Cycle formulas, logarithmic gaps, and rigidity | [P]/[C]/[H] distinguished |
| 4 — 2-adic Finitary Bridge | Coherent 2-adic states and finitary programs | Conditional bridges |
| 5 — Frontier Architecture | Constructive reductions and `Nat.size` dynamics | Explicit frontier |
| 6 — Diophantine Continued Fractions | Affine correction, continued fractions, small periods, and carries | Open inputs not inhabited |
| 7 — Penultimate Bridge | Sharp bounds and certificates through period 19 | Conditional Carry |
| 8 — Master/Bit-Run Sieve | Canonical equivalences and finite certificates | No global proof |
| 9 — Residue Sieve 256 | 37 survivors out of 256; thresholds 130 and 26 | Closure only from [H] |
| 10 — Survivor Tree 16 | 4,127 parents out of 65,536; thresholds 573 and 3 | Conditional closure |
| 11 — Adaptive Sieve | Three-stage tree, count 559690, adaptive runs | Linear window refuted |
| 12 — Bit Entropy Potential | Hamming, zeroBits, binary runs, potential, and drift | Linear window refuted; drift only conditional |

The chain formalizes reductions and certificates; it does not turn residual hypotheses into a cumulative proof of Collatz.

## `Nat.popCount` and `zeroBits`

The installed toolchain does not provide `Nat.popCount`; the module defines it as `n.bits.count true`. The main `[P]` theorems are:

- weight invariance under even steps;
- `Nat.popCount n ≤ Nat.size n`;
- exact decrease of `zeroBits` by one for even `2 ≤ n`;
- initial even run equal to `padicValNat 2 n` for `n > 0`;
- `padicValNat 2 n ≤ zeroBits n < Nat.size n`;
- positive balance `zeroBits(out)+popCount(out)+k ≤ zeroBits n+popCount n+2*S_k`, exactly equivalent to `size_orbit_add_k_le` through the new theorem `zeroBits_orbit_block_le_iff_size_orbit_add_k_le`; it is not an independent estimate on zero bits.

Explicit counterexamples are present at zero: positivity hypotheses are not removed.

## Runs of 1 bits and potential

For `Odd m`, `1 ≤ r`, and `n+1 = 2^r m`, the module proves every odd state before `r`, the even endpoint `3^r*m-1`, and

$$Nat.popCount(n)=Nat.popCount(m-1)+r.$$

It also proves `size n = size(m-1)+r`, `zeroBits n = zeroBits(m-1)`, and `bitPotential α β n = bitPotential α β (m-1)+(α+β)r`.

Rows `r = 1,2,3,4` certify endpoints and concrete Hamming values `(85→128)`, `(683→1538)`, `(759→2564)`, and `(9711→49166)`. Global weight can increase or decrease because of carries: there is no uniform `zeroBits` endpoint–input variation with constant `d`.

## Drift and conditional closures

The vacuous lemma `bitPotentialDriftHypothesis_of_linearBitWindow` has been removed: no implication is now exported from the false window. `BitPotentialDriftHypothesis` remains an **open** conditional frontier, not inhabited in the module, and implies with a non-vacuous proof:

- `AcceleratedCollatzConjecture`, by well-founded induction on potential;
- `StandardCollatzConjecture`, by ordinary 1/2-step simulation;
- `CarryOverflowNonPersistence`, through arrival at 1 after convergence, not from the original drift witness.

The drift is not inhabited. At `850`, sparsity and size decrease are insufficient to decrease potential; at `19` and `35`, potential decreases without a simultaneous decrease in size or value.

## Verification

- `lake env lean Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean`: zero errors or warnings.
- `lake build Collatz` and complete `lake build`: zero errors and zero warnings.
- **187/187** public `#print axioms` reports, only `propext`, `Classical.choice`, and `Quot.sound`.
- 19 `simp` attributes, zero apostrophes, and 5 private helpers covered by the build.
- Four fail-closed tests and complete independent recomputation.
- Siege gate **PROVED #33**, with `lean`, `model`, and also `compute`; complete table in `VERIFICATION.md`; argument in `proof.md`; reproducible checksums in `checks/SHA256SUMS`.

## Reproduction from the project root

```bash
lake env lean -o Collatz/Level12_BitEntropyPotential/CollatzBitPotential.olean \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean
lake build Collatz
lake build
python3 Collatz/Level12_BitEntropyPotential/work/independent_checks.py
python3 Collatz/Level12_BitEntropyPotential/work/audit_release.py \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean \
  --module Collatz.Level12_BitEntropyPotential.CollatzBitPotential \
  --out Collatz/Level12_BitEntropyPotential/checks/release
lake env lean Collatz/Level12_BitEntropyPotential/checks/release/Axioms.lean \
  > Collatz/Level12_BitEntropyPotential/checks/release/axioms.log 2>&1
python3 Collatz/Level12_BitEntropyPotential/work/audit_release.py \
  Collatz/Level12_BitEntropyPotential/CollatzBitPotential.lean \
  --module Collatz.Level12_BitEntropyPotential.CollatzBitPotential \
  --out Collatz/Level12_BitEntropyPotential/checks/release \
  --check-log Collatz/Level12_BitEntropyPotential/checks/release/axioms.log
(cd Collatz/Level12_BitEntropyPotential && sha256sum -c checks/SHA256SUMS)
```
