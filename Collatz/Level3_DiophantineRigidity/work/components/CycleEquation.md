# Direction A: exact accelerated cycle equations

`CycleEquation.lean` is autonomous (`import Mathlib`) and sets
`warningAsError true`.  It does not import or modify the Level 1/2 files.

## Conventions

The accelerated map is `n / 2` for even `n` and `(3*n+1)/2` for odd `n`;
`acceleratedOrbit n 0 = n`.  `cycleOdds n k` counts odd steps at times
`0, ..., k-1`.  The primary correction `cycleCorrectionZ` is integer-valued:

- `C(0) = 0`;
- at an even step, `C(k+1) = C(k)`;
- at an odd step at time `k`, `C(k+1) = 3*C(k) + 2^k`.

The Nat-valued `cycleCorrection` is defined separately and proved to cast to
`cycleCorrectionZ`.  Thus the fundamental derivation does not use Nat
subtraction.

## Main results

For every prefix, in `ℤ`,

```
2^k * acceleratedOrbit n k = 3^(cycleOdds n k) * n + cycleCorrectionZ n k.
```

For a closed orbit, the file proves additive and difference equations in
`ℤ`, `ℕ`, and `ℝ`.  Nat subtraction appears only after the exact integer
identity has been established.  It also proves:

- `cycleOdds n k ≤ k` and positivity of positive orbits;
- nonnegativity of the correction and vanishing when `cycleOdds = 0`;
- `3^S ≤ 2^k` for a positive closed orbit;
- exact equivalence between positive correction and positive real gap;
- `2^k / 3^S = 1 + C / (n*3^S)` and its exact logarithmic form;
- exclusion of `S = 0` for a positive closed orbit with `k > 0`;
- explicit time-zero and zero-orbit edge cases;
- both trivial-cycle starts: at `n=1` the odd step is at `i=0` and
  `(S,C)=(1,1)` at `k=2`; at `n=2` it is at `i=1` and `(S,C)=(1,2)`.

No strict-gap theorem is asserted at `k=0`: time zero is closed with
`S=C=0`.  The module proves arithmetic identities only; it does not claim the
Collatz conjecture or exclusion of nontrivial cycles.

## Verification

Run from this directory:

```
lean CycleEquation.lean
```

`CycleEquation.log` contains the Lean 4.33.1 version, the `#print axioms`
output, and exit status.  Only `propext`, `Classical.choice`, and `Quot.sound`
occur.  There are no `sorry`, `admit`, `native_decide`, `opaque`, or custom
axiom declarations.
