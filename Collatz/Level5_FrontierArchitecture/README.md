# Collatz — Level 5: frontier architecture

Standalone Lean 4/Mathlib module with constructive reductions, analysis of the three residual gaps, and specification of the two final
steps. **It does not prove the Collatz conjecture unconditionally.** The sources of Levels 1–4 are
unchanged. The actual Level 1 path is `Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

## Level chain

| Level | Actual content | Status and frontier |
|---|---|---|
| **1 — Terras** | Prefixes modulo `2^k`, Euler product, Bernoulli measure, and `terras_density` | **[P]** finite/dyadic; no pointwise Lyapunov descent |
| **2 — Korec** | Binary entropy and sublinear decay `γ(c)`, `BoxAsDyadic` | **[P]** asymptotic on blocks; does not imply pointwise truth |
| **3 — Diophantine rigidity** | Böhm–Sontacchi identity, `S=1`, logarithmic reduction | **[P]/[C]**; Baker gap and exclusion must refer to the same witness |
| **4 — 2-adic bridge** | `ZMod (2^k)` tower, coherent states, natural images, positive finitary programs | **[P]/[C]**; closure subject to three explicit hypotheses |
| **5 — Frontier architecture** | A/B reductions, `Nat.size` dynamics, finitary pigeonhole, countermodels, and the L6/L7 package | **[P]** reductions; **[H]** open fields of Level 6 |
| **6 — Penultimate carry/Baker** | `Level6_PenultimateCarryAndBakerBridge` | **[H]** rigidity, cycle exclusion, and Lyapunov are not inhabited |
| **7 — Complete Collatz** | `Level7_CompleteCollatzConjecture` | Final statement; follows only through `level6_implies_level7` **[C]** |

## Diagnosis of the three gaps

1. **Finite-prefix rigidity.** Uses the `limsup` of the odd-step frequency **of the accelerated orbit**.
2. **Lyapunov.** Converts that low frequency into actual descent at positive time. It remains a separate input.
3. **Cycles/carries.** The old high-frequency binary part is automatically absent for finite support;
   the substantive input is exclusion of nontrivial positive cycles.

The refined `RefinedFinitaryCarryObstruction` explicitly inserts accelerated rigidity and cycle exclusion.
It does not contain Lyapunov and is not confused with the old binary obstruction from Level 4.

## Results proved in the module

### Binary dynamics [P]

- `bitLength = Nat.size`; `Nat.size x ≤ L ↔ x < 2^L`.
- Even step: `bitLength (acceleratedStep n) = bitLength n - 1`, including zero.
- Positive odd step: only `L` or `L+1`.
  Overflow: `2^(L+1) ≤ 3*n+1`; non-overflow: `3*n+1 < 2^(L+1)`. Equality counts as overflow.

### Boundedness and pigeonhole [P]

The following are equivalent:

- `OrbitBounded n`: an ordinary bound on all iterates;
- `PowerBounded n`: a bound `orbit n m < 2^L`;
- `SizeBounded n`: `Nat.size (orbit n m) ≤ L`;
- `FiniteBitSupport n`: all bits from `L` onward are false;
- `OrbitHighBitStabilization n`: Level 4 stabilization holds uniformly from level `L`.

On a natural image, `StabilizesFrom (natTo2Adic x) L ↔ x < 2^L`. Every natural number is therefore finitary;
stabilization alone does not provide a uniform rank.

The pigeonhole argument uses `2^L+1` iterates in `Fin (2^L)` and produces `i < j ≤ 2^L`. With `p = j-i`, it gives `0 < p`,
`i+p ≤ 2^L`, and `acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i`. The strict bound is necessary,
as shown by the `cappedSucc` countermodel.

### Periodic/aperiodic decomposition [P]/[H]

The theorem `refinedCarry_iff_periodic_and_aperiodic` proves

```text
RefinedFinitaryCarryObstruction ↔
  PeriodicFinitaryObstruction acceleratedStep ∧ AperiodicHighTailObstruction
```

The periodic component is equivalent to `OnlyTrivialPositiveCycles`: every natural image is finitary. The
aperiodic component is accelerated control in `limsup`, not the old `Nat.testBit` frequency.

The `CollatzLevel5Periodic` component also contains the affine bridge `Λz=C`, divisibility equivalences with
explicit positivity, the `1/5` and `-1` counterexamples, the `no_heightFreeRank` theorem for arbitrary corrections, and
finite-sup for finite families.

### L6/L7 architecture [C]/[H]

`Level6` has exactly three open fields:

- `finitePrefixRigidity`;
- `positiveCycleExclusion`;
- `lyapunovDescent`.

`RefinedCarryLyapunovInput ↔ Level6`. The reduction `level6_implies_level7` uses:

1. rigidity + Lyapunov → descent at positive time;
2. well-founded induction → boundedness of every positive orbit;
3. finite repetition → periodic point;
4. positivity + cycle exclusion → arrival at `1`.

`Level7` is literally `∀ n, 1 ≤ n → ∃ m, acceleratedOrbit n m = 1`. Zero does not reach `1`, so the positive
domain is essential.

## Valid reductions and barriers

| Implication | Outcome |
|---|---|
| Refined carry → rigidity | **[P]** projection from the refined definition |
| Refined carry + Lyapunov → boundedness/reaches-one | **[C]** deterministic closure |
| Old zero binary frequency → accelerated rigidity | **[X]** false in general (`oddStep`, `skipTwo`) |
| Low frequency + no cycles → descent | **[X]** false in general (`successor`, `doubleShift`) |
| Low `liminf` → low `limsup` | **[X]** alternating raw sequence |
| Rational affine candidate → natural cycle | **[X]** `1/5`, `-1`, arbitrary `C` data |
| Stabilization → effective uniform rank | **[X]** requires a height bound or a finite family |
| Global convergence → Lyapunov + trivial cycles | **[P]** arrival time and periodicity suffice |
| Global convergence → prefix rigidity | Not claimed |

## Files

- `CollatzFrontierReduction.lean`: standalone module with only `import Mathlib`.
- `VERIFICATION.md`: build, axioms, tests, hashes, and gate.
- `ROADMAP_L6_L7.md`: TauCeti-style roadmap with dependencies and obstacles.
- `SOURCE_AUDIT.md`: audit of primary sources and their limitations.
- `proof.md`: argument and Siege status.
- `work/components/`: verified standalone components.
- `checks/`: logs, `#print axioms` audits, and test summaries.

## Reproduction

From the repository root:

```bash
lake env lean Collatz/Level5_FrontierArchitecture/CollatzFrontierReduction.lean
lake build Collatz
lake build
python3 Collatz/Level5_FrontierArchitecture/work/generate_axioms.py
lake env lean Collatz/Level5_FrontierArchitecture/checks/Axioms.lean
python3 Collatz/Level5_FrontierArchitecture/work/check_axioms.py
python3 Collatz/Level5_FrontierArchitecture/work/finite_tests.py
```

To regenerate the module:

```bash
python3 Collatz/Level5_FrontierArchitecture/work/assemble.py
```
