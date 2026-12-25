# Clean statement and proof of the Level 3 goal

## Statements

1. For the accelerated orbit, `2^k*T^k(n)=3^S*n+C` exactly, with `S=cycleOdds`
   and recursive correction `C`. A positive closed orbit has `3^S≤2^k`; with
   `S≥1`, `C>0` and `2^k-3^S≥1`. With `S=0`, no positive period exists.
2. With `S=1`, the only possibilities are `(n,k,i)=(1,2,0)` and `(2,2,1)`.
   Oddness of `n` selects the first. The scaled correction bounds give an
   explicit upper bound for `n` through the positive Diophantine denominator.
3. The exact cycle equation gives `0<k log2-S log3<C/(n3^S)`.
4. Effective Diophantine hypotheses imply that positive periodic points are
   only `1` or `2`; boundedness then implies that every positive input reaches
   `1`. Pointwise truth implies dyadic necessity, but the inverse is not
   universal.

## Argument

- Prove the prefix identity by induction in `ℤ`: even steps preserve `C`, odd
  steps send `C` to `3C+2^i`. A separate natural correction has the same cast,
  so the difference in `ℕ` is only deduced after the integer equation.
- With `S=1`, `C=2^i` and `n(2^k-3)=2^i`. Since the odd factor divides a power
  of two, it is `1`, hence `k=2`; `i<2` gives two possibilities, not one.
- Prove `2^S(C+2^k)≤3^S2^k` by induction. Together with `S≤k`, this gives
  `C+2^k≤3^S2^(k-S)`. From `n(2^k-3^S)=C` and positive denominator follows
  the explicit ratio bound.
- Put `x=2^k/3^S`. Then `x>1` and `x-1=C/(n3^S)`, so `log x<x-1` is the
  requested strict logarithmic reduction without a small-gap case split.
- The effective gap gives a strict lower bound on `C` scaled by the Baker
  denominator. The witness-specific reverse correction inequality contradicts
  it. The extraction uses the actual period and actual `cycleOdds/correction`,
  avoiding unrelated integer solutions of the same display equation.
- A bounded natural orbit has repeated values, hence meets a positive periodic
  point. If all such points are `1` or `2`, the orbit reaches `1`; conversely,
  reaching `1` gives boundedness.
- Pointwise truth makes every dyadic block a full block, proving the forward
  modal implication. The predicate `n≠2` is dyadically full from `k=2` but
  false at `2`, so the inverse needs a separate [H] or failure-density premise.
