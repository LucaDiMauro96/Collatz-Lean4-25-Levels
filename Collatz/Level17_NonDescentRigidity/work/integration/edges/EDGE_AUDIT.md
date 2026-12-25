# Direction E: adversarial edge-case and API audit

## Status and integration contract

**Python/static audit passed; Lean elaboration is not claimed.** In accordance
with the swarm restriction, no Lean or Lake process was invoked by m5. No
project source, sealed level, or `lakefile.toml` was changed.

Coordinator feedback confirmed that the integrated counterexample fragment
passes. Its initial standalone-component run found one `unnecessarySimpa` and
two unreachable `ring` tactics in `EdgeArithmetic.lean`; those three exact
issues are repaired in this revision. The post-repair standalone file was not
re-elaborated by m5 and remains a coordinator check.

Use `Counterexamples.inc.lean` as the direction-E integration fragment. It has
no import or `set_option`, is namespace-balanced, follows the canonical
`acceleratedOrbit` / `cycleOdds` / `cycleCorrection` definitions, and lives in
`CollatzNonDescentRigidity.EdgeCases`. Its 13 declarations are closed tiny
computations or counterexamples. `EdgeArithmetic.lean` is an independent
standalone generic audit, not a second fragment to concatenate with C's main
non-descent API.

## Exact valid statements

Let `S = cycleOdds n k`, `C = cycleCorrection n k`, and let non-descent mean
`∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j`. Once A's affine identity is
available, the following are valid.

1. **Natural affine comparison, including `k = 0`:**
   `2^k * n ≤ 3^S * n + C`. At `k = 0` it is an equality even though the
   non-descent quantifier is vacuous. No `n ≥ 3` hypothesis is needed.
2. **Natural truncated gap:**
   `(2^k - 3^S) * n ≤ C`. This needs no sign hypothesis: when `2^k < 3^S`, the
   left side is zero. If `3^S < 2^k` is supplied, the same theorem gives the
   requested positive-gap reading. The exact integer consequence is
   `((2:ℤ)^k - (3:ℤ)^S) * (n:ℤ) ≤ (C:ℤ)`.
3. **Sufficient drop criterion:**
   `2 * 3^S ≤ 2^k → C < 3^S*n →
   ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n`.
   The proof actually gives the stronger conclusion `acceleratedOrbit n k < n`;
   the power hypothesis implies `k > 0`. Neither `n ≥ 3` nor an extra `k > 0`
   premise is needed. A still more general sufficient hypothesis is
   `C < (2^k - 3^S)*n`.
4. **Natural division, not the factored natural formula:** for `0 < n`,
   `2^k ≤ 3^S + C/n ↔ 2^k*n ≤ 3^S*n+C`.
5. **Rational non-strict replacement:** for `0 < n`,
   `(2:ℚ)^k ≤ (3:ℚ)^S * (1 + (C:ℚ)/((3:ℚ)^S*(n:ℚ)))`.
   Clearing denominators makes this exactly the natural affine comparison.
6. **Equality and strictness:** with `p = 2^k > 0` and the affine identity,
   equality in the affine comparison is equivalent to
   `acceleratedOrbit n k = n`. Under non-descent, strictness is equivalent to
   `n < acceleratedOrbit n k`, or equivalently to a non-return hypothesis
   `acceleratedOrbit n k ≠ n`. Only with that extra hypothesis may the rational
   `≤` be strengthened to `<`.
7. **Correction edges:** `C = 0` at `k = 0`; more generally `0 < C ↔ 0 < S`.
   The requested bound `C ≤ (3^S-2^S)*2^(k-S)` also holds at `k = 0`.
   Equality requires the word condition that the odd steps are last, not just
   an odd-count condition.

C's `NonDescentCore.lean` supplies the main general proofs. The standalone
`EdgeArithmetic.lean` independently checks equivalent generic formulations,
including the rational conversions and the correction-bound conversion.

## Counterexamples and literal status

| Literal claim | Exact data | Status |
|---|---|---|
| Strict rational inequality for every `n ≥ 3` and non-descent prefix, with `k = 0` allowed | `n = 3`, `k = S = C = 0`, orbit `3`; both sides are `1`, non-descent vacuous | **False** |
| Same strict assertion with `1 ≤ k` imposed universally | Equality at a return; see reduction below | **OPEN**, not a proved arithmetic consequence |
| Strict rational inequality from non-descent without excluding a return, dropping `n ≥ 3` | `n = 1`, `k = 2`, `S = C = 1`, orbit `1`; both sides are `4` | **False** |
| Non-strict divided rational formula at `n = 0` in Lean | `k = 1`, `S = C = 0`; total `0/0 = 0`, giving `2 ≤ 1` | **False** |
| Natural or integer Euclidean-division version of the factored formula | trivial cycle: `C/(3*n) = 1/3 = 0`; requested comparison becomes `4 ≤ 3` | **False** |
| Drop criterion with `C < 3^S*n` weakened to `≤` | `n = 0`, `k = 1`, `S = C = 0`; power condition and `C ≤ 3^S*n` hold, no drop below zero exists | **False** |
| Positive length alone implies positive correction | `n = 2`, `k = 1`, `S = C = 0` | **False** |
| Odd count alone characterizes sharp-bound equality | at `k = 2`, both `n = 1,2` have `S = 1`; words `10` and `01`, corrections `1` and `2`, common bound `2` | **False** |
| A sign hypothesis is necessary for the natural truncated-gap inequality | `n = 3`, `k = 1`, `S = C = 1`; natural left side `0`, integer left side `-3` | **False** |

### Why the positive-time strict universal is open

Assume `k ≥ 1`. If equality holds under non-descent, the affine identity and
cancellation by `2^k` give a return at time `k`, hence a periodic orbit.
Conversely, a return gives equality. If a nontrivial positive accelerated cycle
exists, take its least element `m` and a positive period. Every iterate is at
least `m`, so non-descent holds; `m ≥ 3` because the only cycle meeting `1` or
`2` is the trivial `1 ↔ 2` cycle. The strict universal therefore excludes every
nontrivial positive cycle. Conversely, if no such cycle exists, a non-descent
prefix with `n ≥ 3` cannot return and the strict inequality follows. Thus the
literal positive-time universal is equivalent to the nontrivial-cycle exclusion,
not to an elementary Archimedean estimate.

This status is consistent with Jeffrey C. Lagarias,
[The 3x+1 Problem: An Overview, §7](https://arxiv.org/html/2111.02635v1#S7),
which describes ruling out a long non-trivial cycle as a separate fundamental
difficulty. The citation documents status only; it is not a Lean premise.

## Independent finite spot-check

A separate direct Python trajectory computation (not D/G's tables) proves the
following first-drop rows by checking every earlier positive time:

| `n` | first `j` with orbit `< n` | value | `n.bit_length()` |
|---:|---:|---:|---:|
| 27 | 59 | 23 | 5 |
| 703 | 81 | 628 | 10 |
| 1407 | 81 | 1256 | 11 |

Each is within `12 * bit_length(n)`. Therefore `firstDrop 27 = 59` is correct,
but **27 is not even a maximum**, so the requested unique-maximum clause is
refuted. This spot-check does not itself assert a census-wide maximum. D/G's
independent full audits report maximum 81 with maximizer set `{703,1407}`.

## Lean API/source findings

The active declarations were checked against `/opt/nucleus/docs/decls-full.tsv`
and current read-only Mathlib source. In m7's draft at audit time,
`ratio_le_iff_le_of_affine` and `ratio_lt_iff_lt_of_affine` directly applied
`mul_le_mul_iff_left₀` / `mul_lt_mul_iff_left₀` after obtaining products with
the opposite factor order. The declarations have types

```text
0 < a → (b*a ≤ c*a ↔ b ≤ c)
0 < a → (b*a < c*a ↔ b < c)
```

whereas the goals are `p*n ≤ p*x` and `p*n < p*x`. Preserve the valid theorem
statements and replace each final `exact` by

```lean
simpa [mul_comm] using (mul_le_mul_iff_left₀ hp)
```

or the strict analogue. The issue and repair were posted to the board; m7's
file was not modified by m5.

For proof ideas only, sealed Level 3
`Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean` contains
natural/integer affine recursions and the subtraction-free scaled correction
bound. It is not imported by either supplied component.

## Reproducible evidence

- `edge_audit.py`: exact integers and `Fraction`, no floating point.
  It checks 1,649 trajectory prefixes and all 8,191 binary words through length
  12, including the correction sum, all three bound forms, positivity,
  odd-suffix equality, non-descent comparisons, both drop criteria, and typed
  counterexamples. **PASS**; observed maximum RSS is about 18 MiB, with exact
  per-run measurements in the log.
- `edge_audit.json`: deterministic mathematical results, named counterexamples,
  and source hashes. `edge_audit.log`: full output and measured Python resources.
- `source_audit.py` / `source_audit.json` / `source_audit.log`: sole-import and
  fragment discipline, banned-token scan, namespace balance, declaration
  inventory, API findings, and hash binding. Static pass only; observed maximum
  RSS is about 17 MiB, with exact per-run measurements in the log.
- `idempotence.log`: byte-for-byte JSON reproduction check.
- `SHA256SUMS`: final artifact hashes.

No Lean compilation, Lean warning check, axiom report, certificate RSS
measurement, or <5 GB release claim is made here. Those remain coordinator
gates. Python RSS measurements are not substitutes for Lean RSS.
