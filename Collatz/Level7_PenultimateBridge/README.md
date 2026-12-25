# Collatz — Level 7: penultimate bridge, with an audit of limitations

Standalone Lean 4/Mathlib module for sharp Diophantine bounds, kernel certification through period 19, carry balance,
and conditional closure toward Level 8. **It does not prove the Collatz conjecture unconditionally.** The
sources of Levels 1–6 are unchanged. The actual Level 1 path is
`Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

## Two audit results delimiting the programme

1. **The Baker lower bound is insufficient.** The correction bound supplies a sharp upper bound, but this can grow
   exponentially. An infinite family of affine data satisfies all scalar hypotheses and every fixed polynomial
   lower bound on a tail. Excluding cycles requires `SharpCorrectionComparison` on the **same actual cycle**,
   or another explicit residual exclusion. The abstract data are not Collatz cycles.
2. **Carry is equivalent to Level 8.** Strict descent proves arrival at `1` by well-founded induction; conversely,
   arrival at `1` supplies the Carry witness. Thus the two bridge fields are not independent minimal principles, and
   the Baker field is redundant in the central theorem. The module proves this equivalence rather than hiding it.

Consequently, `level7_penultimate_implies_level8` is a correct conditional reduction, but not an epistemic
compression of the conjecture into two weaker principles.

## Level map

| Level | Actual content | Status and frontier |
|---|---|---|
| **1 — Terras** | Prefixes modulo `2^k`, Bernoulli measure, `terras_density` | **[P]**, 159/159 reports |
| **2 — Korec** | Binary entropy and sublinear decay | **[P]**, 156/156 reports |
| **3 — Diophantine rigidity** | Böhm–Sontacchi identity, `S=1`, logarithmic reduction | **[P]/[C]**, 116/116 reports |
| **4 — 2-adic bridge** | Coherent states and positive finitary programme | **[P]/[C]**, 386/386 reports |
| **5 — Frontier architecture** | `Nat.size`, pigeonhole, and reductions | **[P]/[C]/[H]**, 345/345 reports |
| **6 — Continued fractions** | Legendre, convergents, periods `k≤12`, carry balance | **[P]/[C]/[H]**, 334/334 reports, Siege `PROVED #11` |
| **7 — Penultimate bridge** | Sharp delta, periods `k≤19`, Carry and two-field bridge | **[P]/[C]/[H]**; the limitations above remain explicit |
| **8 — Complete Collatz** | `∀ n, 1 ≤ n → ∃ m, acceleratedOrbit n m = 1` | Conditional conclusion only, never inhabited |

## Conventions

- **[P]**: statement or construction proved in ZFC, with no undischarged external premises.
- **[C]**: implication proved with every input explicit.
- **[H]**: open principle or interface; no inhabitant is constructed.
- **[X]**: counterexample to an inference, not necessarily to Collatz.
- **[L]**: external source; not a Lean formalization.

## 1. Logarithmic form and sharp bound [P]

`cycleLogForm k S` is `k*log 2 − S*log 3`. For `n≥3`, `3^S<2^k`, `n(2^k−3^S)=C`, and
`C+2^k≤3^S2^(k−S)`, the module proves

```text
Δ ≤ log(1 + (2^(k−S)−1)/(n+1))
  ≤ log((2^(k−S)+3)/4),

Δ < (2^(k−S)−1)/(n+1) ≤ (2^(k−S)−1)/4.
```

The estimate retaining `n` is equivalent to the correction bound, with the equality case certified. The version with
only `k,S` does not require cycle minimality, but is not small in the polynomial sense.

For `(n,k,S,C)=(3,2t,t,3(4^t−3^t))`, `t≥3`, every arithmetic hypothesis holds and `Δ=t log(4/3)>t/5`. For every
`c>0`, `κ : ℕ`, and `K0`, a tail satisfies `c/(2t)^κ<Δ`. Finite exclusion and Baker therefore produce no contradiction
on these data. The explicit case `c=κ=1` is also an instance of the real brief format and suffices to block the
generic inference. It is neither an actual cycle nor a counterexample to Collatz.

`SharpCorrectionComparison` states the additional comparison `U(k,S)≤c/k^κ` for admissible actual data.
`no_gap_of_sameWitnessComparison` proves the contradiction only when the lower bound, upper bound, and comparison share
the witness.

## 2. Baker–Rhin, conditional [C]/[H]/[L]

- `exp_neg_mul_one_add_log`: `exp(−A(1+log B))=exp(−A)/B^A` for `B>0`.
- `effectiveTail_of_exponential`: from a Matveev-form input to the polynomial lower bound, without finite exclusion.
- `effectiveTail_of_oddCount`: normalizes a lower bound in `S` to one in `k` under `r*S≤k`.
- `rhin_normalizing_constant`: exact exponential identity; does not identify the normalized constant with `1`.

`EffectiveBakerLogLinearBound K0 c kappa` contains `K0≥12`, `c>0`, `kappa>0`, the required lower bound, and
`FinitePositiveCycleExclusion K0` on the actual orbit. It does not contain `OnlyTrivialPositiveCycles` and is not
assigned that conclusion.

Matveev and Simons–de Weger are documented in `work/BakerRhinSources.md`. The original Rhin and Baker sources are not
claimed to have been read in full; no unverified constant is attributed to them. The sources are neither imported nor
asserted as Lean theorems.

## 3. Kernel certificate through 19 [P]

The subtraction-free affine bound gives the optimal cutoff `n≤572` for `1≤k≤19`. The extremal case is `(k,S)=(16,10)` with
`3713600/6487`; witness `572` satisfies the data, while forced candidate `573` fails.

`smallPeriod19_fin_certificate` uses ordinary `decide` on `Fin 573 × Fin 20`, covering **10,830 cases** with `3≤n≤572`
and `1≤k≤19`. Every positive return in that range concludes `n=1∨n=2`; the period need not be minimal. Nothing is
claimed for `k≥20` or for large periods whose reduced ratio has small denominator.

The check `2^19<3^12` gives the opposite sign for `12/19`. The model `(3,5,3,15)` separates valid affine data from
actual-orbit parameters: the orbit is `1`, with two odd steps and correction `5`.

`finitePositiveCycleExclusion_19` transfers the certificate to the bridge interface without constructing the numerical
Baker lower bound.

## 4. Cancellation and overflow [P]

The module independently reproves

```text
size(orbit n k) + k + N = size n + 2*S,
size(orbit n k) + k ≤ size n + 2*S.
```

Therefore:

- `2*S<k → size(orbit n k)<size n`;
- if no positive prefix decreases size, `k≤2*S_k`;
- with non-overflow count `N`, `k+N≤2*S_k`;
- writing `k=E+S` and `S=O+N` gives `E≤O`: even steps are at most the odd overflow steps.

The last is a compensation condition on the prefix, not an asymptotic-density or descent theorem. An increasing
abstract model satisfies every density inequality without ever descending.

## 5. Carry and boundedness [C]/[H]

`CarryOverflowNonPersistence` requires, for every `n≥3`, a time `1≤k` with a decrease in `Nat.size` or in
value. The first alternative implies the second by monotonicity of `Nat.size`.

It yields:

- `strictDescent_of_carryOverflowNonPersistence`, with `2↦1` computed;
- `carryOverflowNonPersistence_bounded`, boundedness of every positive orbit by strong induction;
- `carryOverflowNonPersistence_implies_level8`, direct arrival at `1` by strong induction;
- `carryOverflowNonPersistence_iff_level8`, the complete equivalence.

The induction concatenates the descent time with the time supplied by the hypothesis on the smaller value. Boundedness and
the pigeonhole are therefore available but unnecessary for Level 8.

## 6. Two-field bridge [C]/[H]

`PenultimateCollatzBridge K0 c kappa` has exactly:

```lean
baker_cycle_exclusion : EffectiveBakerLogLinearBound K0 c kappa
carry_descent : CarryOverflowNonPersistence
```

The central theorem is

```lean
level7_penultimate_implies_level8 :
  PenultimateCollatzBridge K0 c kappa → Level8_CompleteCollatzConjecture
```

The proof uses `carry_descent`. `penultimateCollatzBridge_iff` also proves

```text
PenultimateCollatzBridge ↔ EffectiveBakerLogLinearBound ∧ Level8.
```

Thus the theorem is correct, but the second field is already the conclusion in equivalent form. The module does not claim
that the fields are independent or that the first eliminates cycles without an additional comparison.

## 7. Absorption of the five legacy obligations [C]

The five obligations are not five fields of `Level6_DiophantineContinuedFractionInput`, which contains only prefix
rigidity. They are the three cycle fields of the old Level 7 plus the two fields inside `NonoverflowLyapunovInput`.

`legacyObligations_of_penultimate` constructs:

1. small-height exclusion;
2. convergent large-height exclusion;
3. non-convergent large-height exclusion;
4. descent without overflow;
5. descent in the overflow case.

The exclusions follow from Carry → Level 8 → `OnlyTrivialPositiveCycles`; the descents follow directly from Carry and
ignore the frequency/overflow premises. Prefix rigidity is not proved: it becomes superfluous on this
route. Small height is not identified with small period.

## Main interface table

| Name | Type | Status |
|---|---|---|
| `cycleLogForm` | `def`/`abbrev` | definition |
| `cycleLogForm_le_sharp_upper` | height-free bound | **[P]** |
| `SharpCorrectionComparison` | same-witness comparison | **[H]**, not inhabited |
| `smallPeriod19_fin_certificate` | `Fin 573 × Fin 20` | **[P]**, no axioms |
| `CarryOverflowNonPersistence` | descent principle | **[H]**, equivalent to Level 8 |
| `carryOverflowNonPersistence_bounded` | positive boundedness | **[C]** |
| `carryOverflowNonPersistence_iff_level8` | equivalence | **[P]** |
| `PenultimateCollatzBridge` | two open fields | **[H]** |
| `level7_penultimate_implies_level8` | conditional closure | **[C]** |
| `penultimateCollatzBridge_iff` | exact dependency | **[P]** |
| `legacyObligations_of_penultimate` | five legacy obligations | **[C]** |

## Verification and reproduction

Measurements: direct build with no diagnostics, `lake build Collatz` with **8,713 jobs**, `lake build` with **8,725 jobs**,
**245/245** public reports containing only standard axioms, **15,299** independent assertions, and Siege gate **`PROVED #11`**.

From the repository root:

```bash
python3 Collatz/Level7_PenultimateBridge/work/assemble.py
lake env lean Collatz/Level7_PenultimateBridge/CollatzPenultimateBridge.lean
lake build Collatz
lake build
python3 Collatz/Level7_PenultimateBridge/work/audit_source.py
python3 Collatz/Level7_PenultimateBridge/work/generate_axioms.py
lake env lean Collatz/Level7_PenultimateBridge/checks/Axioms.lean
python3 Collatz/Level7_PenultimateBridge/work/check_axioms.py
python3 Collatz/Level7_PenultimateBridge/work/independent_checks.py
```

For hashes, run from the level directory:

```bash
sha256sum -c checks/SHA256SUMS
```

`VERIFICATION.md` contains the complete axiom table; `proof.md` records the gate and clean argument. Finite
results are not extended to arbitrary periods, and no open input is presented as proved.
