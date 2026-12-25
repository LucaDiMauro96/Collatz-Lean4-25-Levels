# Clean statement and proof of the Level 2 goal

## Statement

For the shortcut Collatz map and every `thetaKorec < θ < 1`, there are a
natural `k₀` and a positive `δ`, explicitly given by a binary entropy gap, such
that for every `k ≥ k₀` the fraction of `n ∈ [2^k,2^(k+1))` with no
`m ∈ Icc 1 k` satisfying `T^m(n) < n^θ` is at most
`(k+1) exp(-δ k)`. The same development includes the requested entropy and
Lyapunov lemmas and the asymptotic dyadic modal operators.

## Complete argument

1. For `0≤p≤1`, one term of `(p+(1-p))^k` is nonnegative and at most the full
   sum one. At `p=j/k`, logarithms give
   `choose k j ≤ exp(k H(j/k))`; endpoints are checked separately.
2. If `1/2<c<1`, entropy is decreasing on `[c,1]`. Therefore every summand in
   `j≥ck` is at most `exp(kH(c))`; at most `k+1` indices give the stated tail
   bound. Since `c≠1/2`, `γ(c)=log2-H(c)>0`.
3. Congruence modulo `2^k` determines the first `k` parities. Prefix supports
   are identified with `j`-element subsets, proving exactly `choose k j`
   residues with odd count `j`. Translation by `2^k` transfers this to the
   dyadic block and `Nat.ceil` handles real thresholds without dropping cases.
4. The requested sublinear estimate is proved by induction. At each odd step,
   exact factorization gives `log(3/2)+log(1+1/(3x))`; since `n^θ≤x`, the
   correction is at most `log(1+1/(3n^θ))`. Even steps contribute `-log 2`.
   The initial step uses `n^θ≤n`, valid for `2≤n` and `θ≤1`.
5. The uniform orbit bound gives `T^k(r)<3^(S+1)`. If no sublinear descent
   occurs, `2^(θk)<3^(S+1)`, hence `βk<S+1` with
   `β=θlog2/log3>1/2`. For `c=(1/2+β)/2` and
   `k≥ceil((β-c)⁻¹)`, it follows that `ck<S`.
6. Consequently bad blocks inject into the upper odd-count tail. Exact tail
   counting and step 2 bound their fraction by
   `(k+1)exp(-γ(c)k)`. An independent Chernoff tilt gives the same type of
   exponential bound for every `k`, and squeezing yields limit zero.
7. The good block is the complement, so its fraction is `1-badFraction` and
   tends to one. This proves `exists_boxQuantDyadic_korec` and the family form
   with times in `Icc 1 k`. The fixed existential predicate follows by
   inclusion. `BoxQuantDyadic` and `BoxAsDyadic` are exactly the definitions
   in the brief; `BoxAsDyadicFamily` handles the `k`-dependent horizon.
