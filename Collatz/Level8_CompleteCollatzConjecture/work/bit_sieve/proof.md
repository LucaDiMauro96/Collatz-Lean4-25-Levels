# BitRunSieve — final result

**Status**: PROVED #6. The argument was checked by: lean, model.

The Siege gate also records an independent `compute` check. Direct Lean elaboration, `lake build Collatz`, full `lake build`, and the 141/141 public axiom audit passed. The independent Python suite passed all stated finite checks. No requested verification stage was skipped.

The result corrects two false literal requests: 60 is replaced by the sharp finite-range bound 88, and residue 1 modulo 4 has numerical descent with size non-increase rather than unconditional strict size descent. The window/Carry equivalence is conditional. No unconditional global Collatz statement is made.

The additional even-prefix and ordinary/accelerated semantic components were verified but are not dependencies of this release.


## Claim checked

`Collatz/Level8_CompleteCollatzConjecture/CollatzBitRunSieve.lean` is an autonomous Lean 4/Mathlib module proving the following results, without asserting Collatz outside the stated finite ranges.

1. For every natural `n` and `r`, if the first `r` accelerated iterates are odd, then there is a positive natural `m` such that
   `n + 1 = 2^r * m` and `acceleratedOrbit n r = 3^r * m - 1`.
   Consequently `2^r ≤ n + 1` and `r ≤ Nat.size n`; a literally maximal odd prefix is followed by an even iterate.
2. The exact modulo-four formulas hold. Residues 0 and 2 have the stated exact bit-size drops. For residue 1 and `n ≥ 5`, two steps give `(3*n+1)/4 < n` and bit size at most `Nat.size n`, but not always strictly smaller bit size. A numerical-minimal counterexample to eventual strict size descent must have residue 3 modulo 4.
3. For every `3 ≤ n < 4096`, there is `1 ≤ k ≤ 88` with
   `Nat.size (acceleratedOrbit n k) < Nat.size n`.
   For every `1 ≤ n < 4096`, there is `k ≤ 150` with
   `acceleratedOrbit n k = 1`.
4. The proposed uniform bound 60 is false at 27. The bound 88 cannot be reduced to 87 at 2223, and the arrival bound 150 cannot be reduced to 149 at 3711. Exhaustive independent computation identifies 88 and 150 as the maxima over their respective finite ranges.
5. With the canonical definitions, `(∃ W, WindowedBitLengthDescent W) ↔ CarryOverflowNonPersistence`. This is a conditional equivalence: neither side is inhabited. The constant window 88 is proved only for `3 ≤ n` with `Nat.size n ≤ 12`, equivalently `n < 4096`.

## Argument

### Accelerated orbit and odd prefixes

The map is `n/2` on even input and `(3*n+1)/2` on odd input, and the orbit is function iteration based at time zero. On odd input, `2 * acceleratedStep n = 3*n+1`.

For the odd-prefix formula, use induction on `r`. The empty prefix has multiplier `m=n+1`. Suppose the formula at `r` has
`n+1=2^r*m` and `orbit(n,r)+1=3^r*m`.
If the time-`r` value is also odd, then `3^r*m` is even. Since `3^r` is odd, `m` is even; write `m=2q`. Substitution gives
`n+1=2^(r+1)*q`. The odd-step identity gives
`orbit(n,r+1)+1=3^(r+1)*q`. Positivity of `q` follows from the first equality. Natural subtraction is therefore exact in `orbit(n,r)=3^(r+1)*q-1`.

Positivity of the multiplier yields `2^r≤n+1`. Together with `n+1≤2^(Nat.size n)`, monotonicity of powers of two gives `r≤Nat.size n`. If the prefix cannot be extended, its endpoint cannot be odd, so it is even. The bound is sharp at `n=2^r-1`.

### Modulo four

For `n%4=0`, both accelerated steps are halvings, so the time-two value is `n/4`; for `n≥4`, two positive halvings reduce size by exactly two. For `n%4=2`, one step is halving and, for `n≥6`, reduces size by exactly one.

For `n%4=1`, the first value is odd and `(3*n+1)/2` is even, hence the time-two value is `(3*n+1)/4`. For `n≥5`, this is strictly below `n`; monotonicity gives size non-increase. Strict size descent is false at `n=5`, whose orbit is `5→8→4` with sizes `3→4→3`.

Therefore absence of two-step size-or-value descent forces residue 3. Absence of two-step size descent alone forces only residue 1 or 3. For a numerical-minimal counterexample to eventual size descent, residue 1 is nevertheless excluded: apply minimality to the smaller time-two value, append its descent witness after the first two steps, and use size monotonicity. Residues 0 and 2 already have immediate size descent. Thus the minimal counterexample has residue 3.

### Finite kernel certificates

`findSizeDescentAux` carries the current orbit value through exactly 88 recursive fuel steps, checking positive times `1,…,88`. Its specification proves that any returned index is a genuine positive orbit time below 89 with strict size descent. `findOneAux` similarly checks times `0,…,150`.

Ordinary `decide` proves 32 descent chunks covering `3,…,4095` and 32 arrival chunks covering `1,…,4095`. Division and remainder by 128 assemble each family into a total finite certificate. The search specifications then produce the natural-number existential witnesses. No `native_decide`, unsafe evaluation, new axiom, or unfinished proof is used.

At 27, ordinary decision excludes every positive descent through 60 and verifies a descent at 65. Independent direct-orbit computation verifies that 65 is the first such time. At 2223, ordinary decision excludes every positive descent through 87 and verifies the size drop from 12 to 11 at 88. At 3711, it excludes arrival through 149; the finite certificate supplies arrival by 150, and independent computation verifies the exact value 150.

### Window and Carry

The forward implication discards the window bound and chooses the size-descent disjunct.

Conversely, Carry supplies either immediate size descent or a smaller positive numerical iterate. Use strong induction on the starting value. If the smaller iterate is at least 3, append the inductively obtained size descent and use size monotonicity. If it is 1, its size is already smaller; if it is 2, the only exceptional initial value 3 takes one further accelerated step to 1. This proves pointwise positive-time size descent.

To obtain a window, choose a witness for every input. For each `L`, take the sum of the chosen witnesses over the finite set `range (2^L)`. Every `n` with `Nat.size n=L` belongs to this finite set because `n<2^(Nat.size n)`, so its witness is bounded by that sum. This proves the reverse implication without inhabiting either proposition.

Finally, `Nat.size n≤12 ↔ n<4096`. Applying the finite 88 certificate therefore proves the constant window 88 on the size-12 range only.
