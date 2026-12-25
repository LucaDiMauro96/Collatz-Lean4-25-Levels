# Direction F: orbit, chronological-word, and fold infrastructure

## Deliverables

- `OrbitWordInfrastructure.lean`: standalone component with sole `import Mathlib`, `warningAsError`, and `autoImplicit false`.
- `OrbitWordInfrastructure.fragment.lean`: the same component without imports/options, namespace-balanced for the integration header.
- `WordCorrectionGlue.fragment.lean`: header-free word-only correction fold and shared-word invariance glue. It requires Direction A's `cycleCorrection` and the local orbit/word base.
- `infrastructure_manifest.json`: integration order, prerequisites, nine declarations duplicated with A, hashes, and verification status.
- `audit_infrastructure.py`, `audit_infrastructure.json`, `audit_infrastructure.log`: source/API audit and 50,243 semantic checks.
- `audit_word_glue.py`, `audit_word_glue.json`, `audit_word_glue.log`: 314,190 exact checks over folds, corrections, sums, and shared-word fibers.
- `package_infrastructure.py`: reproducibly emits the base fragment and manifest.

## Canonical representation

`parityBit n = decide (Odd n)`, `parityVector n j = parityBit (acceleratedOrbit n j)`, and

```lean
def parityWord (n k : ℕ) : List Bool :=
  List.ofFn (fun j : Fin k => parityVector n j.val)
```

Position `j` is the parity of the input to accelerated step `j`; this is zero-based chronological order. `cycleOdds` uses the same `Even`-branch recursion as Direction A, so its odd-count and correction definitions can be retained without conversion.

The base proves:

- `acceleratedOrbit_zero`, `acceleratedOrbit_succ`, `acceleratedOrbit_succ_apply`, `acceleratedOrbit_one`, and `acceleratedOrbit_add`;
- `parityWord_zero`, `parityWord_length`, `parityWord_get`, and `parityWord_eq_iff`;
- end-snoc `parityWord_succ` and head-cons `parityWord_succ_cons`;
- `parityWord_add` and `cycleOdds_add`;
- `cycleOdds_eq_count_true`, `cycleOdds_add_count_false`, `count_false_parityWord`, and `cycleOdds_le`;
- `cycleOdds_succ_apply`, `cycleOdds_pos_iff`, `true_mem_parityWord_iff`, and `cycleOdds_eq_zero_iff`;
- exact division-free equations `two_mul_acceleratedStep_of_even` and `two_mul_acceleratedStep_of_odd`, with A's current `Odd n` hypothesis signature;
- `acceleratedStep_pos`, `acceleratedOrbit_pos`, `acceleratedOrbit_add_eq_of_cycle`, and `acceleratedOrbit_add_mul_of_cycle`.

The fold fragment defines `wordNext`, `wordData`, `wordOdds`, and `wordCorrection`. It proves the elapsed-time invariant, both snoc recursions, and

```lean
cycleOdds n k = wordOdds (parityWord n k)
cycleCorrection n k = wordCorrection (parityWord n k)
```

Consequently `cycleOdds_eq_of_parityWord_eq`, `cycleCorrection_eq_of_parityWord_eq`, and their conjunction give equality of both affine parameters on a shared word. This is glue for B, not a duplicate proof of A's affine bound or B's residue equivalence.

## Integration

Use one header with sole `import Mathlib`, `warningAsError true`, and `autoImplicit false`. Retain the nine declarations listed in `infrastructure_manifest.json` only once. A and the local base already agree on the `cycleOdds` recursion and the `two_mul_acceleratedStep_of_odd` signature. Append `WordCorrectionGlue.fragment.lean` only after A's `cycleCorrection` and the local parity base.

At `k = 0`, the word is empty and odd count and word correction vanish. At `n = 0`, all accelerated states are even and the orbit remains zero. Positivity is stated only for positive inputs. No global descent, drift, Collatz, strict-ratio, or numerical-certificate claim is made here.

## Verification status and reproduction

Run from this directory:

```bash
python3 audit_infrastructure.py
python3 audit_word_glue.py
python3 package_infrastructure.py
```

The first audit found every one of its 21 external Lean API names in `/opt/nucleus/docs/decls-full.tsv`. The second exhausts all 8,191 Boolean words of lengths 0 through 12, checks the correction against the odd-step sum formula, and compares 1,793 repeated-word fiber pairs. These are audits, not kernel proofs.

Lean and Lake were deliberately not invoked under the swarm restriction. Elaboration, warning-free compilation, axiom inspection, and RSS measurement remain pending for the coordinator. No compilation or memory-use success is claimed.
