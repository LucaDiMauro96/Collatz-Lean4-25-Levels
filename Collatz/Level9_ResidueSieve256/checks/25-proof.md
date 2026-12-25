# Level 9 ResidueSieve256 — final proof report

**Status**: PROVED #25. The argument was checked by: lean, model.

The gate also records an independent `compute` check. Direct Lean elaboration, `lake build Collatz`, full `lake build`, the 338/338 public axiom audit, all independent numerical checks, and the other-model review passed. No requested verification stage was skipped.

The cutoff 505 is proved, but it is not sharp: the module also proves the uniform bound 130 and the least global cutoff 26. Only `HighOddDensityResidue256Conjecture` remains as an open residual frontier. The former good-visit/non-growth formulation is refuted at `n=505`; it and its four vacuous bridges have been removed from the API. No unconditional Collatz assertion is made.

Bibliographic lookup identified R. Terras, *A stopping time problem on the positive integers*, Acta Arithmetica 30 (1976), 241–252, DOI `10.4064/aa-30-3-241-252`, as standard context for parity vectors. No external theorem is used without a self-contained Lean proof here.


## Claim

`CollatzResidueSieve256.lean` proves, in ordinary ZFC/Lean, the affine and modular residue criterion, the complete eight-step classification modulo 256, the numerical threshold reduction, the fixed-band size-cage induction, and conditional closures from explicitly named residual propositions. It does not prove Collatz unconditionally.

## 1. Affine identity and residue invariance

The accelerated map is `T(n)=n/2` on even inputs and `(3n+1)/2` on odd inputs. The orbit is function iteration. Along the first `k` steps, let `S` count odd inputs and define `C` recursively by `C₀=0` and, at an odd step `i`, `Cᵢ₊₁=3Cᵢ+2^i`; even steps leave it unchanged.

Induction on `k` proves

`2^k * T^k(n) = 3^S*n + C`.

The even case uses exact division by two. The odd case uses `2*T(x)=3*x+1`, multiplies the previous identity by three, and adds `2^k`. Consequently the numerator is exactly divisible by `2^k`, which is meaningful information beyond the trivial modulus `2^0`.

If `n≡r (mod 2^k)`, induction on the prefix proves equality of the complete affine states. At step `j`, the affine identity and cancellation of `2^j` preserve the required congruence; in particular the next parity is unchanged. Thus the odd count, correction, and full parity word agree. More precisely, for `j≤k`,

`T^j(n) ≡ T^j(r) (mod 2^(k-j))`.

Writing `n = n%2^k + 2^k*(n/2^k)` then gives the exact transport identity

`T^k(n) = T^k(n%2^k) + 3^S*(n/2^k)`.

## 2. Critical descent criterion

Assume `3^S<2^k` and an exact identity `2^k*T^k(n)=3^S*n+C`. If `C<(2^k-3^S)*n`, then

`3^S*n+C < 3^S*n+(2^k-3^S)*n = 2^k*n`.

Substitution gives `2^k*T^k(n)<2^k*n`, hence `T^k(n)<n`. This is `modular_descent_of_small_odd_count`. The module also proves the converse under the same power comparison, and the equivalent natural-division threshold form.

The correction satisfies the sharp bound

`C+2^k ≤ 2^(k-S)*3^S`,

proved by induction on the parity prefix. Equivalently `C≤2^(k-S)(3^S-2^S)`. The coarser bound `C<3^k` yields the requested sufficient cutoff 505; the sharp bound gives stronger cutoffs.

## 3. Complete modulo-256 classification

`Survives8 r` means `6≤cycleOdds r 8`. Ordinary kernel computation certifies every one of the 256 profiles, including odd count, correction, LSB-first parity mask and terminal. The explicit survivor and good lists are certified by filtration. There are exactly 37 survivors and 219 good classes, on lists and on `Finset.range 256`. The odd-count histogram for `S=0,...,8` is `1,8,28,56,70,56,28,8,1`.

For a good class, `S≤5`, hence `3^S≤243<256` and `256-3^S≥13`. The coarse estimate `C<3^8=6561` gives descent for every `n≥505`. The exact class-ratio table proves `13*C≤1688*(256-3^S)`, with equality at residue 248, yielding the uniform cutoff 130. Checking the remaining finite interval `26≤n<130` sharpens the global cutoff to 26.

Thus, for `n≥26` (and in particular `n≥505`), non-descent at time eight implies `Survives8(n%256)`. Conversely every survivor is non-descending at time eight, since `3^S>256` and the correction is nonnegative. The exact characterization is non-descent iff the residue survives or `n` belongs to `{0,1,2,7,9,18,19,25}`. At 25, a good class, `T^8(25)=26`, so 26 is the least global cutoff.

## 4. Fixed-band LSB–MSB cage

For positive `s`, `Nat.size x=s` is equivalent to `2^(s-1)≤x<2^s`. If `x'<x` and both remain in that band, then `2^(s-1)≤x'`, so `x'-2^(s-1)<x-2^(s-1)`: the distance from the lower edge strictly decreases.

The general induction needs the corresponding descent certificate at **every** value of the band, not only at the initial value. A `CarryCage f s` gives, for each `m` of size `s`, a positive time with size descent or numerical descent. Use strong induction on `m`. A size-descent certificate finishes. A numerical-descent certificate either already lowers size or returns a smaller value of the same size, to which the induction hypothesis applies. Appending orbit intervals gives the final strict size drop, and indeed an iterate below `2^(s-1)`. Intermediate iterates may grow in size, and restart endpoints need not be consecutive in the original orbit.

The bounded-gap version gives `k≤B*(n-2^(s-1)+1)`. `value_descent_chain_forces_size_drop` exposes the numerical-only special case. For one-step descent (`B=1`), `oneStep_value_descent_chain_forces_size_drop` sharpens the time bound to `k≤2^(s-1)`, using `n<2^s=2*2^(s-1)`. The abstract `4↔5` countermodel shows why later good blocks and fixed size alone do not imply this cage.

## 5. Residual propositions and conditional closure

The minimal residual `[H]` is

`∀ n≥505, Survives8(n%256) → ∃k≥1, CriticalDescentAt n k`.

The critical criterion identifies it with positive-time numerical descent on large survivor classes. On good large classes the finite eight-step theorem gives descent; on small inputs `3≤n<505`, an ordinary finite certificate supplies positive numerical descent (the independent explicit table has bound 59). Therefore the residual implies positive numerical descent at every `n≥3`, hence canonical `CarryOverflowNonPersistence` via the value branch.

A smaller `Nat.size` implies a smaller natural value. Carry therefore supplies positive-time strict numerical descent for every `n>1`; the value 2 is handled directly. Strong induction on the current natural value proves accelerated arrival at 1. Conversely arrival at 1 supplies the residual. Thus the minimal residual is exactly Collatz-strength, not a proved weakening.

The former strengthened good-visit/non-growth statement is not an alternative residual: it is false. At `n=505`, any positive witness time `m≥1` would impose its prefix condition at `j=1`, but the accelerated orbit sends `505` to `758`, while `Nat.size` increases from `9` to `10`. The theorem `highOddVisitNonGrowth_residue256_refuted` proves the negation with the legacy formula expanded locally. The old named definition and all four conditional bridges depending on it have been deleted, so no vacuous closure remains.

No inhabitant of `HighOddDensityResidue256Conjecture` is constructed. Every Collatz conclusion is an implication with this sole open residual proposition as an explicit argument.
