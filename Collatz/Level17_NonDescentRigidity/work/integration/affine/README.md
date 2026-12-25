# Direction A — affine correction and sharp bound

## Deliverables

- `AffineCorrection.lean`: autonomous Mathlib-only source in namespace
  `CollatzNonDescentRigidity`.
- `AffineCorrection.fragment.lean`: generated header-free, namespace-balanced
  integration form; `make_fragment.py` reproducibly regenerates it. The final
  module header must supply `import Mathlib` and `warningAsError`.
- `audit_affine.py`: exact-Python audit of the recursion, expanded sum,
  affine identity, bounds, positivity, and equality cases.
- `audit_affine_summary.json` and `audit_affine.log`: identical audit data in
  JSON and captured stdout.
- `audit_source.py`, `source_audit.json`, `source_audit.log`: static release
  audit, not an elaboration check.
- `SHA256SUMS`: reproducibility hashes.

No Lean or Lake process was run, as required for swarm research. Thus this
component is integration-ready source, **not a claimed compiled artifact**.
The coordinator must perform elaboration, warning, axiom, and RSS checks.

## Definitions and main statements

The canonical map is literally

```lean
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2
```

`acceleratedOrbit` uses function iteration, `cycleOdds` counts odd orbit
inputs, and `cycleCorrection` obeys

```text
C(n,0) = 0
C(n,k+1) = C(n,k)                         on an even step
C(n,k+1) = 3*C(n,k) + 2^k                 on an odd step.
```

The central theorem is

```lean
two_pow_mul_orbit_eq_three_pow_mul_add_correction :
  2^k * acceleratedOrbit n k = 3^(cycleOdds n k) * n + cycleCorrection n k
```

It is proved entirely over `ℕ`, using the exact one-step doubling equations;
there is no subtraction or division in the induction invariant.

`cycleCorrection_pos_iff_cycleOdds_pos` gives `0 < C ↔ 0 < S` for every `n`,
including `n = 0`. `cycleOdds_le` gives `S ≤ k`.

### Expanded sum

`cycleCorrection_eq_sum` proves

```text
C = Σ_{i=0}^{k-1} correctionSummand n S i,
```

where an odd time `i` contributes
`3^(S - cycleOdds n (i+1)) * 2^i` and an even time contributes zero. With
one-based step `i' = i+1`, this is exactly the requested
`3^(S-S_i') * 2^(i'-1)`. The zero-based formulation avoids truncated
subtraction on the time index.

### Sharp bounds

The induction proves the subtraction-free statement

```lean
cycleCorrection_scaled_bound :
  2^S * (C + 2^k) ≤ 3^S * 2^k.
```

Cancellation of the positive factor `2^S` and the identity
`2^S * 2^(k-S) = 2^k` give

```lean
cycleCorrection_add_two_pow_bound :
  C + 2^k ≤ 3^S * 2^(k-S).

cycleCorrection_bound :
  C ≤ (3^S - 2^S) * 2^(k-S).
```

The latter is the requested literal natural-subtraction bound, strengthened
to all `k`, not only `k ≥ 1`. It covers `k = 0`, `S = 0`, and `S = k`.

`OddSuffix n k` says that no even orbit input occurs after an odd one in the
prefix. `cycleCorrection_bound_eq_of_oddSuffix` proves equality in the
requested bound under that condition. Scaled and conventional equality forms
are included separately.

## Exact Python evidence

Run from this directory:

```bash
python3 audit_affine.py > audit_affine.log
python3 audit_source.py > source_audit.log
```

The affine audit passes:

- 2,418 actual-orbit cases (`n = 0,…,64`, `k = 0,…,32`, and longer prefixes
  for `27`, `703`, and `6171`);
- all 8,191 abstract parity words of lengths `0,…,12`;
- 91 odd-suffix/equality words and 8,100 strict words;
- the identity, expanded sum, positivity equivalence, all three bounds, and
  the equality characterization in every audited finite case.

Concrete values:

- `n = 3, k = 2`: odd/odd, `S = 2`, `C = 5`, and
  `(3^S-2^S)*2^(k-S) = 5` (equality).
- `n = 3, k = 3`: odd/odd/even, `S = 2`, `C = 5`, and the bound is `10`
  (strict).
- `n = 0, k = 0`: `S = C = 0` and the truncated-subtraction bound is `0`.

The longer-prefix identity remainders are exactly zero. All arithmetic uses
Python integers and explicit `max(a-b,0)` for natural subtraction.

## Integration notes

The file includes the canonical core so it can be checked autonomously. If the
integrator retains another component's identical core definitions, remove one
copy and keep the subsequent correction API unchanged. In particular, the F
infrastructure also owns `acceleratedStep`, `acceleratedOrbit`, `cycleOdds`,
their basic recursion lemmas, `cycleOdds_le`, and the two step-doubling names;
retain only one copy. The step-doubling statements have been aligned with F
(`Even n` and `Odd n` respectively), so either copy can be retained. Other
parity hypotheses use `Even`; use `Nat.even_iff` to translate to `n % 2 = 0`.

No descent criterion, finite range certificate, global drift statement, or
Collatz assertion is made in this component. No resource claim is made: in
particular, RSS below 5 GB remains unverified until the coordinator measures
the actual Lean invocation.
