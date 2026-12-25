# Proof architecture and exact statement ledger

All declarations are in namespace `CollatzIslandCompensation`, except the
canonical `Nat.popCount` and explicitly marked `Nat` helper lemmas. The module
is assembled from numbered components in `components/`; the generated source
contains no import of any previous Collatz level.

## A. Binary recurrences and internal pigeonhole

`Nat.popCount_le_size` follows from `Nat.size_eq_bits_len` and
`List.count_le_length`. The low-bit population recurrence is proved using the
canonical `Nat.bits` equations. `zeroBits_bit` then follows from
`Nat.size_bit`, with `Nat.popCount_le_size` controlling truncated subtraction.

`bitIslands_bit_add_right` uses

```text
Nat.bit b n >>> 1 = n,
Nat.bit (n.testBit 0) (n >>> 1) = n,
Nat.xor_bit.
```

The two structural inequalities are inductions with `Nat.binaryRec'`. Splitting
the appended bit and the previous low bit proves the sharp forms

```text
I n + bodd(n).toNat ≤ 2 popCount n,
I n ≤ 2 zeroBits n + bodd(n).toNat.
```

The weaker `+1` and requested `+2` forms are immediate. The parity theorem
`bitIslands_mod_two` uses the same recurrence. `testBit_transition` is a direct
rewrite with `Nat.testBit_xor` and `Nat.testBit_shiftRight`.

For the stronger internal pigeonhole theorem, the binary induction either
finds adjacent zero low bits at `p = 0`, or discharges the same premise for the
tail and lifts its witness `p` to `p + 1`. `Nat.size_bit` proves that the lifted
index remains internal. The base case is excluded by `n ≠ 0`; the one-bit case
cannot satisfy `zeroBits ≥ bitIslands`. No implicit leading zero is used as an
internal witness.

## B. Signed compensation and all sixteen growth rows

For `a,b : ℕ`, definitions `sizeChange`, `popCountChange`, `zeroBitsChange`, and
`bitIslandsChange` cast each statistic to `Int` before subtracting. Consequently
none of the displayed differences truncates. The primary equalities are proved
by unfolding the potentials and `ring`. The zero/popcount forms use

```lean
zeroBits n + Nat.popCount n = Nat.size n,
```

which follows from `Nat.sub_add_cancel Nat.popCount_le_size`.

At block level, `blockStart r m = 2^r*m-1` and `blockEndpoint r e m` is the
actual accelerated orbit at time `r+e`. This matches Level 15's signed change
interface without importing it. The sixteen multipliers are copied verbatim.
`interval_cases r <;> interval_cases e <;> decide` checks only this small
16-row table: exact orbit endpoints, positive barrier change, the three exact
`+2` island cases, their zero outcomes, and the named-row arithmetic.

The valid compensation statements are the equalities
`barrierPotentialChange_zero_pop` and `regPotentialChange_zero_pop`, together
with their exact `+2` substitutions and growth-iff corollaries. Negations of
`RequestedOneStepIslandZeroCompensation`,
`RequestedBlockIslandZeroCompensation`, and
`RequestedGrowthWitnessIslandZeroCompensation` are proved by instantiating at
small explicit counterexamples. The false prompt arithmetic is separately
negated, rather than replaced without record.

## C. Prefix construction and erosion certificates

`bitsBeforeDoubleZero` is structural recursion on an MSB-first list. The clause
`false :: false :: _` returns the empty prefix; the recursive clause maps
consing over the first occurrence in the tail. `internalDoubleZeroPrefix n`
applies it to `n.bits.reverse`. The optional result distinguishes absence from
`some []`. `bitsValueMSB` is the fold `value ↦ 2*value + bit`.

`prefixShortens` matches both optional lengths and requires strict inequality;
`decidablePrefixShortens` supplies the needed ordinary decidable instance. The
sixteen value and prefix tables are finite explicit certificates, not a global
prefix invariant. The equivalence with membership outside
`smallBlockGrowthDisjunctionFailures` kernel-checks precisely five failures.

The refutation at `(2,2,33)` has equal potential and equal prefix length. The
counterexample at `(4,1,5)` is stronger: both prefix values exist, potential
strictly grows, and length/value strictly increase. Thus the formal outcome is
Case B for both the restricted and unrestricted literal proposals.

## D. Regularized even recurrence and conditional convergence

The low-bit XOR lemma `xor_shiftRight_one_bit` and `popCount_bit` yield
`bitIslands_bit`. Together with exact size and population doubling laws, this
proves, for nonzero `m`,

```text
R_w(m) + w + m%2 = R_w(2m).
```

Writing even `n = 2m` gives `regPotential_div_two`; rewriting
`acceleratedStep_of_even` gives the accelerated form. The drop dichotomy uses
`m % 2 < 2`. For `w ≥ 3`, `omega` proves the weaker at-least-`w-1` and
at-least-two inequalities. Separate explicit theorems refute exact `w-1` and
the zero-quotient version.

For conditional convergence, positivity of every accelerated iterate is proved
by induction. Strong induction on the natural value `Φ n` handles `n=1,2`
directly. For `n≥3`, the explicit bounded-drop premise supplies an orbit point
of smaller potential; positivity permits recursive treatment unless that point
is already 1 or 2. Orbit addition concatenates the witnesses.

`standardOrbit_acceleratedStep` proves exact one-step simulation for even input
and two-step simulation for odd input. Induction on accelerated time gives
`standardReaches_acceleratedOrbit`; hence accelerated convergence implies
standard convergence. The global time bound and `c≥1` remain visible premises
although the well-founded argument uses only strict potential decrease.

## E. Finite certificate and what “least” means

For each `3≤n<65536`, the generated certificate supplies an explicit `k` and
uses two ordinary `decide` checks: membership in `Icc 1 (13*size n)` and strict
potential drop. Chunks have 253 or 256 entries. `finite_reg_c13` dispatches on
`n/256` and invokes the corresponding chunk theorem; it does not evaluate one
global existential over the whole range.

`finite_reg_c13_lower` uses monotonicity of the budget and the kernel-checked
fact that `RegDropWithin 12 31` is false. Together with `finite_reg_c13`, this
proves `IsLeast {c : ℕ | RegWorks c} 13`. This is a supported finite-range
least-constant theorem, not a global drift theorem.

The CSV's `first_k` values are computed externally by increasing-time scans. A
second bitwise implementation replays all `k-1` earlier non-drops and the drop
at `k`. The integration audit separately checks that every Lean witness equals
that CSV. Full-table earliestness is therefore external numerical evidence;
the two special earliestness theorems at 27 and 31 are kernel-checked finite
`decide` statements.

## Scope ledger

- **Unconditional kernel theorems:** binary bounds/pigeonhole, signed balances,
  exact even recurrence, small counterexamples/refutations, prefix tables, and
  the explicitly finite `c=13` certificate.
- **Conditional kernel theorems:** accelerated/standard convergence from the
  stated global bounded-drop premise.
- **External numerical audits:** one-million structural rows, all 65,533 first
  drops and earlier non-drops, two-implementation block/orbit/prefix checks.
- **Not claimed:** global uniform drift, a global finite-time bound, or
  unconditional Collatz convergence.
