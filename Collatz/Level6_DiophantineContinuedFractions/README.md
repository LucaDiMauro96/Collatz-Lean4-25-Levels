# Collatz — Level 6: Diophantine rigidity and continued fractions

Standalone Lean 4/Mathlib module devoted to correction bounds, Legendre's criterion, the first convergents of
`log 2 / log 3`, exclusion of small periods, carry balance, and a conditional bridge between Levels
6, 7, and 8. **It does not prove the Collatz conjecture unconditionally.** The sources of Levels 1–5 are
unchanged. The actual Level 1 path is
`Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`.

Final verification: direct build with no diagnostics, `lake build Collatz` with 8,712 jobs, `lake build` with 8,724 jobs,
334/334 public reports containing only standard axioms, 59,879 independent assertions, and Siege gate **`PROVED #11`**.
These outcomes concern the module and its stated reductions, not an unconditional solution of the conjecture.

## Status conventions

- **[P]**: result proved in the module, with no undischarged external hypotheses.
- **[C]**: conditional closure, with every premise visible in the statement.
- **[H]**: interface or field that remains open; no inhabitant is constructed.
- **[X]**: counterexample delimiting an invalid inference.
- **[L]**: bibliographic reference, distinct from Lean verification.

## Level chain

| Level | Actual content | Frontier |
|---|---|---|
| **1 — Terras** | Density of prefixes modulo `2^k` | **[P]** finite/dyadic result |
| **2 — Korec** | Binary entropy and sublinear decay | **[P]** asymptotic result on blocks |
| **3 — Diophantine rigidity** | Böhm–Sontacchi equation and logarithmic reduction | **[P]/[C]**; does not exclude every cycle |
| **4 — 2-adic bridge** | Coherent states and positive finitary programs | **[P]/[C]** with explicit premises |
| **5 — Frontier architecture** | `Nat.size` dynamics, pigeonhole, and frontier reductions | **[H]** rigidity, Lyapunov, and cycles remain distinct |
| **6 — Continued fractions** | Exact bounds, certified convergents, small periods, and carries | **[P]/[C]/[H]**, content of this module |
| **7 — Penultimate bridge** | Three complementary exclusions and two Lyapunov branches | **[H]** no field is inhabited |
| **8 — Complete Collatz** | `∀ n, 1 ≤ n → ∃ m, acceleratedOrbit n m = 1` | Follows only from `level6_and_level7_implies_level8` **[C]** |

## Main results

### 1. Correction and Legendre's criterion [P]/[C]

With `θ = log 2 / log 3` and `Δ = k log 2 − S log 3`, the integral cycle equation gives

```text
θ − S/k = Δ/(k log 3),
|θ − S/k| < C/((n 3^S)(k log 3)).
```

The installed theorem is `Real.exists_convs_eq_rat`. The reduced denominator satisfies `q.den ≤ k`, so no
coprimality hypothesis is needed. The sufficient general threshold is

```text
2*k*C < n*3^S*log 3.
```

Because the gap estimate is strict, the non-strict variant `2*k*C ≤ n*3^S*log 3` also suffices. The numerator-one
bound and threshold `n > 2*k/log 3` are available only with independent data such as `C ≤ 3^S`.

The kernel counterexamples `(n,k,S,C) = (2,4,2,14)` and `(1,8,4,175)` show that neither Level 3's sharp bound nor
minimality of the initial point implies `C ≤ 3^S`. The abstract datum `(12,5,3,60)` also rules out a repair based
only on a height threshold. In the classical literature, the general numerator is `m/x_min`, where `m` counts
local minima: it is not the period, `S`, or an arbitrary initial point.

Another sufficient condition, requiring neither `C ≤ 3^S` nor a threshold on `n`, is

```text
2*k*(2^k − 3^S) ≤ 3^S*log 3.
```

Height cancels on the exact equation `C = n*(2^k − 3^S)`. The condition holds for `5/8`, `306/485`, and
`15601/24727`, but fails for `0/1`, `1/2`, and `41/65`; the latter are not excluded and simply require direct
certification of the convergents.

### 2. Certified continued fractions [P]

The certified prefix of partial quotients is

```text
[0, 1, 1, 1, 2, 2, 3, 1, 5, 2, 23].
```

The convergents at indices `0,…,10` are

```text
0/1, 1/1, 1/2, 2/3, 5/8, 12/19,
41/65, 53/84, 306/485, 665/1054, 15601/24727.
```

The proof evaluates `GenContFract.of` and `convs` directly; the integer brackets `3^15601 < 2^24727` and
`2^50508 < 3^31867` are checked with ordinary `decide`. No `native_decide` is used, and the sufficient Legendre test
is not applied in the three cases where it fails.

### 3. Small periods [P]

The sharp correction bound implies `n ≤ 150` for every positive closed orbit with `1 ≤ k ≤ 12`; the maximum ratio is
`1944/13` at `(k,S)=(8,5)`. A `decide` certificate covers all 1,776 pairs with `3 ≤ n ≤ 150` and `1 ≤ k ≤ 12`.
Hence:

```text
0 < n → 0 < k → k ≤ 12 → acceleratedOrbit n k = n → n = 1 ∨ n = 2.
```

The period need not be minimal. Nothing is claimed for `k ≥ 13`; small height and small period remain
distinct concepts.

### 4. Carry balance [P]

For `n > 0`, with `S = cycleOdds n k` and `N = oddNonoverflows n k`:

```text
size(T^k n) + k + N = size n + 2*S.
```

Consequences:

- `size(T^k n) + k ≤ size n + 2*S`;
- equality holds exactly when every odd step of the prefix overflows;
- if no odd step overflows, `size(T^k n) + k = size n + S`.

The statements are additive and do not use truncated natural subtraction. Zero is a counterexample to the version without
positivity. The odd step at `n=3` shows that a global non-overflow hypothesis would be false.

### 5. Optimal correction [P]

For finite parity words, both Level 3 correction bounds are optimal. Equality is equivalent to
`OddSuffix`, namely a word with an even prefix and an odd suffix. `suffixFrom_eval` gives `S = r` and
`C + 2^(d+r) = 3^r*2^d`. An even step after a positive correction makes the inequality strict.

For a positive closed orbit with `S > 0`, the term `2^k/Λ` is retained:

```text
n + 2^k/Λ ≤ 3^S*2^(k−S)/Λ,   Λ = 2^k − 3^S.
```

The actual prefix `12 → 6 → 3 → 5 → 8` has `C = 20 > 9` and attains correction equality, but is not a cycle.

### 6. Level 6 + Level 7 → Level 8 architecture [C]/[H]

The new Level 6 input contains only `DiophantineFinitePrefixRigidity`, without reusing an old complete cycle
exclusion. `Level7_PenultimateBakerConvergentBridge H` exposes:

1. exclusion of small-height cycles;
2. exclusion of large-height cycles with convergent period ratio;
3. exclusion of the non-convergent large-height residual;
4. Lyapunov descent in the no-odd-overflow case;
5. Lyapunov descent in the complementary overflow case.

The three exclusions cover every positive periodic point through an explicit subdivision. The two Lyapunov branches give
strict descent; well-founded induction gives boundedness; the pigeonhole gives finite repetition; cycle exclusion and
`T(2)=1` give arrival at `1`. Zero is excluded from the domain because its orbit is fixed.

No inhabitant of the open fields is constructed. Thus `level6_and_level7_implies_level8` is a conditional
reduction, not a solution of the conjecture.

## Files

- `CollatzContinuedFractions.lean`: standalone module with only `import Mathlib`.
- `VERIFICATION.md`: build, checks, limitations, and complete axiom table.
- `proof.md`: Siege status and clean copy of the argument.
- `work/components/`: verified mathematical components.
- `work/assemble.py`, `work/Integration.txt`: reproducible module generation.
- `work/independent_checks.py`: independent finite recomputation.
- `checks/`: manifests, logs, Siege checks, and `SHA256SUMS`.

## Reproduction

From the repository root:

```bash
python3 Collatz/Level6_DiophantineContinuedFractions/work/assemble.py
lake env lean Collatz/Level6_DiophantineContinuedFractions/CollatzContinuedFractions.lean
lake build Collatz
lake build
python3 Collatz/Level6_DiophantineContinuedFractions/work/audit_source.py
python3 Collatz/Level6_DiophantineContinuedFractions/work/generate_axioms.py
lake env lean Collatz/Level6_DiophantineContinuedFractions/checks/Axioms.lean
python3 Collatz/Level6_DiophantineContinuedFractions/work/check_axioms.py
python3 Collatz/Level6_DiophantineContinuedFractions/work/independent_checks.py
```

To verify hashes, run from this level's directory:

```bash
sha256sum -c checks/SHA256SUMS
```

Measured results and logged commands are reported in `VERIFICATION.md`.
