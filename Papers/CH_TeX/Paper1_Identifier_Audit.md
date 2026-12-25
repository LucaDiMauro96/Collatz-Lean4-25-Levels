# Lean identifier audit — Paper 1

*Audit date: 2026-12-20 (updated after the cited declarations were made public). Lean 4.33.1; Mathlib pinned in `lake-manifest.json`.*

Scope: every identifier cited in `Papers/CH_TeX/Delta_Logic_CH_Lean4_revised.tex` and the compiled public API of the eight `DeltaLog` modules.

## Method

All 1410 top-level declarations extracted from the eight `DeltaLog` sources (`.scratch/full_decls.txt`; one extraction artifact, `DeltaLogic.ErgodicNat.ergodicNat_`, lost its `μ` and was checked separately as `ergodicNat_μ`) were probed with `#check`:

- from a file that imports the modules normally (public API only): `.scratch/probe_public.lean`;
- from a `module` file with `import all` (which also sees internal declarations): `.scratch/probe_all.lean`.

A name that resolves in the first probe is **exported**; a name that resolves only in the second is **internal** to its module.

## Public API of the package (after the change)

| module | top-level declarations | exported | internal |
|---|---:|---:|---:|
| `DLForcingNames.lean` | 154 | 154 | 0 |
| `DLHilbertian.lean` | 118 | 118 | 0 |
| `DLModalDynamic.lean` | 217 | 217 | 0 |
| `DLNonTrivialModel.lean` | 121 | 121 | 0 |
| `DLQuantumComplete.lean` | 123 | 123 | 0 |
| `DLSpectralALM.lean` | 90 | 67 | 23 |
| `DeltaLogicBase.lean` | 441 | 218 | 223 |
| `ImproveModel.lean` | 146 | 143 | 3 |
| **total** | **1410** | **1161** | **249** |

Before the change the totals were 1116 exported / 294 internal (DeltaLogicBase: 173 exported, 268 internal).

## Paper 1 citations

Before the change, 37 distinct identifier names cited in Paper 1 resolved only to internal declarations of `DeltaLogicBase.lean`. They are exactly the 37 rows of the previous version of this audit (`irreversible`, `strict_iff_addsReal`, `VectorComplexity`, `VectorComplexity.IsIndependent`, `IsOrthogonalExtension`, `IsIndependent.has_orthogonal_extension`, `DeltaIndependentOn`, `DeltaDependsOn`, `HasThreshold`, `HasThresholdAbove`, `HasThreshold.deltaIndependentOn`, `HasThresholdAbove.deltaIndependentOn`, `EventuallyStable.hasFrequency`, `HasAttractor`, `EventuallyStable.deltaTrue`, `EventuallyStable.deltaFalse`, `ext_of_le`, `mono_trajectory_of_ext`, `eventuallyFalse_of_threshold_reached`, `deltaFalse_of_boundedUnbounded`, `eventuallyTrueAlong`, `mutually_exclusive_stability`, `realCount_succ_of_false`, `realCount_succ_of_true`, `parityFormula_succ_of_false`, `parityFormula_succ_of_true`, `infinite_flips_of_infinitely_many_reals`, `alternatingSeq`, `alternatingSeq_inf_true`, `CountermodelWitness`, `modelA_FiniteThreshold`, `modelB_ParityOscillator`, `modelC_MeasureSensitive`, `modelD_CH_ComplexitySplit`, `modelA_agrees`, `modelC_separates_measures`, `modelA_vs_modelD_threshold_split`).

**After the change, 0 internal-only citations remain in Paper 1**: every `\lean{...}` / `\leanid{...}` token of the paper matches an exported declaration (measured by suffix matching against the public names of the inventory; the only remaining suffix collision is the word `mono`, whose declaration `DeltaLogic.AdmissibleComplexity.mono` is a public field projection).

## Declarations made public in `DeltaLog/DeltaLogicBase.lean` (45)

The 44 declarations matching the 37 cited names, plus `ConcreteDeltaStep6.DeltaDependentOn` (needed as a public dependency of the exposed `ConcreteDeltaStep6.DeltaIndependentOn`).

| line | kind | declaration | annotation |
|---:|---|---|---|
| 230 | theorem | `DeltaLogic.AdmissibleComplexity.irreversible` | `public` |
| 265 | theorem | `DeltaLogic.AdmissibleComplexity.strict_iff_addsReal` | `public` |
| 280 | structure | `DeltaLogic.VectorComplexity` | `public` |
| 287 | def | `DeltaLogic.VectorComplexity.IsIndependent` | `@[expose] public` |
| 299 | def | `DeltaLogic.IsOrthogonalExtension` | `@[expose] public` |
| 317 | theorem | `DeltaLogic.VectorComplexity.IsIndependent.has_orthogonal_extension` | `public` |
| 354 | def | `DeltaLogic.AdmissibleComplexity.DeltaIndependentOn` | `@[expose] public` |
| 359 | def | `DeltaLogic.AdmissibleComplexity.DeltaDependsOn` | `@[expose] public` |
| 363 | def | `DeltaLogic.AdmissibleComplexity.HasThreshold` | `@[expose] public` |
| 368 | def | `DeltaLogic.AdmissibleComplexity.HasThresholdAbove` | `@[expose] public` |
| 372 | theorem | `DeltaLogic.AdmissibleComplexity.HasThreshold.deltaIndependentOn` | `public` |
| 377 | theorem | `DeltaLogic.AdmissibleComplexity.HasThresholdAbove.deltaIndependentOn` | `public` |
| 412 | def | `DeltaLogic.VectorComplexity.HasThreshold` | `@[expose] public` |
| 418 | def | `DeltaLogic.VectorComplexity.DeltaDependsOn` | `@[expose] public` |
| 466 | theorem | `DeltaLogic.Trajectory.EventuallyStable.hasFrequency` | `public` |
| 534 | def | `DeltaLogic.Trajectory.HasAttractor` | `@[expose] public` |
| 545 | theorem | `DeltaLogic.Trajectory.EventuallyStable.deltaTrue` | `public` |
| 549 | theorem | `DeltaLogic.Trajectory.EventuallyStable.deltaFalse` | `public` |
| 692 | lemma | `DeltaLogic.Trajectory.ext_of_le` | `public` |
| 785 | theorem | `DeltaLogic.Trajectory.mono_trajectory_of_ext` | `public` |
| 1010 | theorem | `DeltaLogic.eventuallyFalse_of_threshold_reached` | `public` |
| 1024 | theorem | `DeltaLogic.deltaFalse_of_boundedUnbounded` | `public` |
| 1065 | def | `DeltaLogic.eventuallyTrueAlong` | `@[expose] public` |
| 1135 | theorem | `DeltaLogic.mutually_exclusive_stability` | `public` |
| 1566 | def | `ConcreteDeltaStep6.DeltaDependentOn` | `@[expose] public` |
| 1571 | def | `ConcreteDeltaStep6.DeltaIndependentOn` | `@[expose] public` |
| 3198 | lemma | `DeltaLogic.ParityCounterexample.realCount_succ_of_false` | `public` |
| 3205 | lemma | `DeltaLogic.ParityCounterexample.realCount_succ_of_true` | `public` |
| 3213 | lemma | `DeltaLogic.ParityCounterexample.parityFormula_succ_of_false` | `public` |
| 3218 | lemma | `DeltaLogic.ParityCounterexample.parityFormula_succ_of_true` | `public` |
| 3334 | lemma | `Step3_ParityFormula.realCount_succ_of_false` | `public` |
| 3341 | lemma | `Step3_ParityFormula.realCount_succ_of_true` | `public` |
| 3349 | lemma | `Step3_ParityFormula.parityFormula_succ_of_false` | `public` |
| 3354 | lemma | `Step3_ParityFormula.parityFormula_succ_of_true` | `public` |
| 3372 | lemma | `Step3_ParityFormula.infinite_flips_of_infinitely_many_reals` | `public` |
| 3380 | def | `Step3_ParityFormula.alternatingSeq` | `@[expose] public` |
| 3383 | lemma | `Step3_ParityFormula.alternatingSeq_inf_true` | `public` |
| 3394 | structure | `Step4_CountermodelsRoadmap.CountermodelWitness` | `public` |
| 3402 | def | `Step4_CountermodelsRoadmap.modelA_FiniteThreshold` | `@[expose] public` |
| 3410 | def | `Step4_CountermodelsRoadmap.modelB_ParityOscillator` | `@[expose] public` |
| 3418 | def | `Step4_CountermodelsRoadmap.modelC_MeasureSensitive` | `@[expose] public` |
| 3426 | def | `Step4_CountermodelsRoadmap.modelD_CH_ComplexitySplit` | `@[expose] public` |
| 3433 | lemma | `Step4_CountermodelsRoadmap.modelA_agrees` | `public` |
| 3439 | lemma | `Step4_CountermodelsRoadmap.modelC_separates_measures` | `public` |
| 3447 | lemma | `Step4_CountermodelsRoadmap.modelA_vs_modelD_threshold_split` | `public` |

`@[expose]` is attached to 17 `def`s (the complexity, independence, threshold, attractor and countermodel predicates, whose unfolding is part of their meaning). In Lean 4.33 `@[expose]` can only be added when declaring a `def`; the two structures (`DeltaLogic.VectorComplexity`, `Step4_CountermodelsRoadmap.CountermodelWitness`) are therefore public but not `@[expose]`.

## Verification

- `lake build` → `Build completed successfully (3607 jobs)`; six modules were rebuilt (`DeltaLogicBase` itself and the five downstream modules `ImproveModel`, `DLForcingNames`, `DLNonTrivialModel`, `DLHilbertian`, `DLQuantumComplete`), 0 errors and 0 warnings.
- `.scratch/check_public37.lean`, a plain `import DeltaLog.DeltaLogicBase` file: exit 0; 45 `#check` lines resolve and five unfolding tests (`Iff.rfl` on `HasThreshold`, `DeltaIndependentOn`, `VectorComplexity.HasThreshold`, `DeltaLogic.Trajectory.HasAttractor`; `rfl` on `modelA_FiniteThreshold.finiteThreshold`) hold.
- re-run of `probe_public.lean` (`.scratch/probe_public_after.out`): no Paper 1 token matches an internal name any more.
- `#print axioms` over the 54 key declarations of `.scratch/audit_axioms_delta.lean` (`.scratch/audit_axioms_delta_after.out`): 0 errors; all results depend only on `[propext, Classical.choice, Quot.sound]`, except `DeltaModalDynamic.CHModal.ch_fragility_reach_conj` and `DeltaLogic.SpectralALM.Conjecture5Framework.finitary_implies_non_ac_under_conj5`, which depend on no axioms. No `sorryAx`, no extra axioms.
- source scan: no `sorry`, `admit`, `native_decide` or `axiom` declaration in `DeltaLog/*.lean` or `Standalone/*.lean`.

## Paper 1 changes

- removed the `\priv` daggers from Table 1 and Table 2 and the dagger sentences from both captions; the `\priv` macro is removed;
- rewrote the module-system paragraph of `\S7.6` (Reproducibility): every identifier cited in the paper is exported and the unfolding-relevant definitions carry `@[expose]`;
- kept the `\S7.5` sentence about working in a `ConcreteDeltaStep` block (no claim that internal blocks can be imported);
- rebuilt `Papers/CH_PDF/Delta_Logic_CH_Lean4_revised.pdf` (35 pages, 0 LaTeX warnings).

## Still internal (not cited by Paper 1)

`DLSpectralALM.lean`: 23 (the identifiers already daggered in Paper 3); `ImproveModel.lean`: 3 (`SetModelQuantumN.sum_fin_le_one_eval`, `opYN_entry_eq`, `opYN_sq_apply`); `DeltaLogicBase.lean`: 223 (legacy `ConcreteDeltaStep` blocks and helper lemmas not cited in the paper). The monograph appendices (Volume I Appendix A and Volume III Appendix C) still describe some of the now-public declarations as internal; they were not edited.
