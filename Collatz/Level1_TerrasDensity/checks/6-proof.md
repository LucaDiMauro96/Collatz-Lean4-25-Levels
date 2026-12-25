# Clean statement and proof of `terras_density`

## Statement

For `acceleratedOrbit n k = acceleratedStep^[k] n`, the real sequence

```
card {n ∈ [2,2^N) | ∀ k ≤ N, n ≤ acceleratedOrbit n k} / card [2,2^N)
```

tends to `0` as `N → ∞`.

## Argument

1. **One-step estimate.** If `x ≥ 2` is even, the real accelerated step is
   `x/2`; if it is odd, it is `(3x+1)/2 ≤ 7x/4`. Hence the logarithmic increment
   is at most `b(x) log(7/2) - log 2`, where `b(x)` is the odd indicator.
   (`log_acceleratedStep_sub_log_le_seven`.)
2. **No-descent bound.** If `n ≥ 2` and no iterate through time `N` is below
   `n`, every prefix iterate is at least `2`. Induction gives
   `log(T^N n)-log n ≤ S_N log(7/2)-N log 2`, with `S_N` the number of odd
   prefix bits. No-descent also makes the left side nonnegative.
   (`log_orbit_sub_log_le_seven`.)
3. **High frequency.** Since `7^11 < 2^31`, we have
   `(11/20) log(7/2)-log 2 < 0`. For positive `N`, no-descent therefore forces
   `S_N/N > 11/20`. (`eleven_twentieth_log_neg`,
   `high_average_of_noEarlyDescent`.)
4. **Symbolic probability.** Etemadi's strong law gives coordinate average
   `1/2` almost surely for the fair Bernoulli measure. On a probability space,
   almost-sure convergence implies convergence in measure. At distance `1/20`,
   the events with average `> 11/20` have real measure tending to zero.
   (`ae_tendsto_coordinate_average`, `tendsto_measureReal_symbolicHigh`.)
5. **Finite union of cylinders.** The high-average event is the finite disjoint
   union of cylinders indexed by `highWords N`; each has real mass `(1/2)^N`.
   Its measure is therefore `card(highWords N) * (1/2)^N`.
   (`measureReal_symbolicHigh`.)
6. **Residue counting.** The parity-prefix bijection modulo `2^N` gives exactly
   one residue for every word. Consequently the number of high-prefix residues
   is `card(highWords N)`. By step 3, the no-descent residues are a subset, so
   their proportion among all `2^N` residues tends to zero.
   (`card_range_filter_highWords`, `badRatio_le_measureReal_symbolicHigh`,
   `tendsto_badRatio`.)
7. **Actual denominator.** For `N ≥ 2`, `card [2,2^N) = 2^N-2` and
   `2^N/2 ≤ 2^N-2`. The fraction among `[2,2^N)` is at most twice the fraction
   among all residues. Squeezing proves the stated limit; initial values of `N`
   do not affect `atTop`. (`badFraction_le_two_badRatio`,
   `tendsto_badFraction`, `terras_density`.)
