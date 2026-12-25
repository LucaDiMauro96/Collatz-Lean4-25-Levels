# Level 17 independent source/API/literature audit

## Scope and provenance

No Lean or Lake process was invoked. This is a read-only source audit plus two
Python implementations, not a compilation or an axiom audit of the future
Level-17 module. Sealed sources were inspected only for definitions and proof
ideas; none is imported by the Python audit or proposed for import in the
final module. Exact hashes of the inspected files are in `source_hashes.txt`.

The target stated by the task is Lean 4.33.1/Mathlib. The offline guide under
`/opt/nucleus/docs` explicitly describes an older Lean 4.27.0 snapshot, so API
conclusions below were checked against the **active source trees** under
`/opt/lean/src/lean` and `/opt/mathlib/Mathlib`, not inferred from that older
guide. Since Lean was deliberately not run, names still require the
coordinator's serial elaboration check.

## Canonical indexing and arithmetic

* `Collatz/Level4_2AdicFinitaryBridge/work/components/TwoAdicResidueAudit.lean`
  lines 21–31 define `acceleratedStep`, `acceleratedOrbit`, and the parity
  vector at the **input** of each step. Lines 329–344 define the same forward
  odd count and correction used here; line 381 begins the affine identity.
* Active `Mathlib/Logic/Function/Iterate.lean` has `iterate_zero_apply` at
  line 58 and `iterate_succ_apply'` at line 174. Thus orbit zero is `n`, and
  the chronological word entry at zero-based index `i` is the parity of
  `acceleratedOrbit n i`. The first-drop search starts at `j = 1`, never `0`.
* The natural recursions audited are `S₀=C₀=0`; on an even step
  `(S,C)` is unchanged, and on an odd step at zero-based time `i`,
  `(S,C) ↦ (S+1,3C+2^i)`. The independently evaluated closed sum is
  `Σ 3^(S-S_i)2^(i-1)` over one-based odd times `i`, with `S_i` counted through
  time `i`.
* Active `Mathlib/Data/Nat/ModEq.lean` defines `Nat.ModEq n a b` literally as
  `a % n = b % n`. Therefore the requested remainder equality and
  `n₁ ≡ n₂ [MOD 2^k]` need no mathematical bridge beyond unfolding.

## Sharp correction bound in sealed sources

Two read-only sources contain directly relevant, subtraction-free arguments:

* `Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean`:
  natural/integer affine recursion at lines 45–210, `cycleOdds_le` at 163,
  positivity at 401, `cycleCorrection_scaled_bound` at 566, and
  `cycleCorrection_bound` at 599.
* `Collatz/Level6_DiophantineContinuedFractions/work/components/CorrectionWords.lean`:
  word recursion at 21–54, `suffixFrom_eval` at 158, scaled bound at 183,
  conventional bound at 213, and equality iff `OddSuffix` at 231 and 296.

The scaled statement is

```
2^S * (C + 2^k) ≤ 3^S * 2^k.
```

With `S ≤ k`, cancelling `2^S` and using
`2^S * 2^(k-S) = 2^k` gives `C + 2^k ≤ 3^S * 2^(k-S)`, hence the requested
`C ≤ (3^S - 2^S) * 2^(k-S)`. Since `2^S ≤ 3^S`, that outer natural subtraction
is genuine, not truncated information loss. The bound also holds at `k=0`,
where `S=C=0`; `k≥1` is unnecessary. Positivity is exactly `S>0`, not merely
`k>0` (an all-even prefix is the counterexample).

These source observations are proof ideas only. They do not establish that
any newly written component compiles.

## `Nat.size` and finite-decision API

* Active `Mathlib/Data/Nat/Bits.lean:136` defines `Nat.size` as binary
  representation length. `Mathlib/Data/Nat/Size.lean` has `size_zero` (41),
  `lt_size_self` (72), `size_le` (79), `lt_size` (90), and `size_eq_bits_len`
  (104). Python's `int.bit_length()` is the same convention, including zero.
  All audit inputs are positive, so there is no zero ambiguity.
* Active `Init/Data/Nat/Lemmas.lean` supplies `decidableExistsLT` (1894),
  `decidableExistsLE` (1915), and `decidableExistsFin` (1955). A bare unbounded
  natural existential is not the finite certificate wanted here.
* The comments around lines 1783–1791 warn that the non-tail recursive bounded
  decision procedures are quadratic at runtime and that tail-recursive
  replacements are attached using `@[csimp]`. Ordinary kernel `decide` does
  not execute compiled `csimp` replacements. For predictable certificates,
  prefer an explicit bounded Boolean/list recursion or small `Fin` witnesses,
  and keep the 16 chunks independent. This is a source-based performance
  warning, not a measured Lean result.
* `by decide`, `native_decide`, and code-generator evaluation are different
  mechanisms. Nothing in this audit licenses `native_decide`; the final module
  must use ordinary `decide` and the coordinator must inspect its axioms.

## Finite data layout

The audit partitions the 4093 inputs into exactly 16 consecutive chunks:
chunks 0–14 contain 256 inputs and chunk 15 contains 253. If chunk `c` starts
at `3 + 256*c`, its interval is `[start, min(4096,start+256))`. Concatenating
the 16 CSV files reproduces `first_drop.csv` exactly (checked by the secondary
implementation). At the first-drop records, the largest values have modest
sizes: orbit values at most 20 bits, affine right sides at most 92 bits, and
stored correction bounds at most 111 bits. This is data-size evidence only,
not a Lean RSS estimate.

## Literature check

Jeffrey C. Lagarias, *The 3x+1 problem: An annotated bibliography
(1963–1999)*, arXiv:math/0309224, abstract page
<https://arxiv.org/abs/math/0309224>, states exactly the accelerated map
`T(n)=n/2` for even `n` and `T(n)=(3n+1)/2` for odd `n`. This confirms the
map convention independently of the sealed sources. The bibliography and
references to Everett are useful background, but **no literature assertion is
used as evidence for any computed table entry or proof**. The exhaustive
finite claims rest on the reproducible programs and integer arithmetic.

## Strictness and scope warning

For `n>0`, the rational expression is well-defined and equals
`3^S+C/n`. The affine identity makes the non-strict inequality equivalent to
`n≤orbit n k`, strict inequality to `n<orbit n k`, and equality to
`n=orbit n k`. At `n=1,k=2`, non-descent holds and both sides equal 4, so the
strict form is false without the `n≥3` restriction. With `n≥3`, a universal
strict assertion over every non-descending prefix would rule out every
nontrivial positive cycle (take its least element and positive period); that
literal strengthening is **OPEN**, not an arithmetic consequence of the audit.
No global drift, cycle-nonexistence, or Collatz assertion is made here.
