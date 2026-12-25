# Level 3 component: one-odd-step cycles and correction bounds

`Level3OneOdd.lean` is autonomous (`import Mathlib` only) and uses Lean 4.33.1.
It sets `warningAsError true`; there are no `sorry`, `admit`, `native_decide`,
`opaque`, or custom axioms.  The parity and accelerated-map conventions are the
same as in Levels 1 and 2.

## Exact recursion and bounds

For a Boolean parity prefix `ω`, `oddCount ω k = S` and
`cycleCorrection ω k = C` are defined by the literal recurrences

- `C₀ = 0`;
- even step: `C' = C`;
- odd step at time `i`: `C' = 3C + 2^i`.

The file proves `S ≤ k`, `S = 0 → C = 0`, and the subtraction-free bound

```text
2^S * (C + 2^k) ≤ 3^S * 2^k.
```

This is not a loose auxiliary estimate: on the all-odd prefix it is an equality,
and the file proves the equivalent exact identity `C + 2^k = 3^k`.  The proved
`S ≤ k` then gives the more conventional form

```text
C + 2^k ≤ 3^S * 2^(k-S).
```

The scaled form is primary, so no unproved `S ≤ k` and no truncated subtraction
enter its induction.  `orbitCorrection_scaled_bound` specializes the result to
an actual accelerated orbit.

## Complete `S = 1` classification

If `S = 1`, the recursive construction of `C` yields an index `i < k` with
`C = 2^i`.  Thus the **integer** difference equation is

```text
n * (2^k - 3) = 2^i.
```

For `k = 1`, positivity of `n` makes the two sides have opposite signs.  For
`k ≥ 2`, the proof first justifies `3 ≤ 2^k`, and only then introduces the Nat
number `d = 2^k - 3`.  It obtains `n*d = 2^i`.  Since `d` is odd and divides a
power of two, coprimality forces `d = 1`; injectivity of `2^(-)` gives `k = 2`.
Finally `i < 2` gives exactly

```text
(n,k,i) = (1,2,0)   or   (n,k,i) = (2,2,1).
```

Both converses are proved.  `actual_trivial_cycle_from_one` and
`actual_trivial_cycle_from_two` also evaluate the actual accelerated orbits:
the first has `(C,S) = (1,1)` at time two, and the second has `(C,S) = (2,1)`.
Consequently `oneOdd_does_not_force_start_one` is a formal counterexample to
deriving `n = 1` from `S = 1` alone.  The additional hypothesis `n % 2 = 1`
does imply `n = 1` (`oneOdd_cycle_start_eq_one_of_odd`).

## `S = 0` and `k = 0`

`zeroOdd_no_positive_cycle` excludes a positive starting point and positive
period with `S = 0`.  By contrast, `zero_length_cycle_equation` proves that the
empty-prefix equation holds for **every** `n`; this is why a positive-period
hypothesis cannot be dropped.

## Verification

```bash
lean Level3OneOdd.lean
```

`Level3OneOdd.log` records Lean 4.33.1, exit status zero, and `#print axioms` for
every public theorem.  Dependencies are only the standard `propext`,
`Classical.choice`, and `Quot.sound` (many elementary results use fewer).
