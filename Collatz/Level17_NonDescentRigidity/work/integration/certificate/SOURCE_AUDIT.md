# Source/API audit for the finite component

## Canonical semantics

The standalone wrapper is definitionally the canonical map used by direction A:

```lean
acceleratedStep n := if Even n then n / 2 else (3 * n + 1) / 2
acceleratedOrbit n k := acceleratedStep^[k] n
```

`descentSearch n current elapsed fuel` takes one accelerated step per unit of fuel and returns `elapsed + 1` at the first `next < n`. Thus `firstDescent n fuel = descentSearch n n 0 fuel` searches times `1, …, fuel` in chronological order. It does not stop at `next = n`, and a fixed point such as `n = 0` or the cycle at `n = 1` produces `none`. The generator tests these edge semantics separately; the kernel chunks only contain the requested `3 ≤ n < 4096` inputs.

`Nat.size n` is evaluated by Lean itself in every per-input check. The numerical generator uses positive-integer `bit_length`, and direction G independently checked the convention on the full range. No numerical theorem is inferred for `Nat.size 0`.

## Read-only sealed APIs used as proof patterns

The following exact patterns occur in sealed `Collatz/Level13_CycleExclusion/CollatzCycleExclusion.lean` around lines 1874–1950 and were inspected read-only:

- `Function.iterate_succ_apply'` for `acceleratedOrbit n (k + 1)`;
- induction on fuel with `current` and `elapsed` generalized;
- `List.mem_range.mpr` and `List.all_eq_true.mp` for chunk soundness;
- two interval proofs combined by a proved `DescentCertified` union theorem;
- singleton `firstDescent 27 … = some 59` by ordinary `decide`.

The new file has no sealed import and no dependency on sealed declarations. The strengthened per-input proposition and the true 81/maximizer classification are new; they are not copied claims from Level 13.

## Kernel certificate shape

For each input, `smallDescentCheck` matches `firstDescent n (12 * Nat.size n)`:

- `none` maps to `false`;
- `some k` maps to the ordinary decidability check
  `k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407)`.

Soundness uses `firstDescent_some`, which supplies positivity, the fuel bound, strict descent, and firstness. This avoids bounded `∃` decidability instances and avoids recomputing `acceleratedOrbit` at every candidate. Only the soundness bridge converts the Boolean result into a proposition; the 16 concrete certificates themselves are ordinary `by decide`.

The chunks are `(start,len) = (3 + 256*i, 256)` for `i = 0,…,14`, followed by `(3843,253)`. Their total length is 4093 and their union is exactly `[3,4096)`. The assembly contains 16 calls to `descentChunkCertified_sound` and 15 calls to `descentCertified_union`, arranged as a balanced binary tree.

## Affine adapter

`ExtremalAffineChecks.inc.lean` was checked against direction A's `AffineCorrection.lean` interface. The two applied theorem names and arities are exactly:

```lean
two_pow_mul_orbit_eq_three_pow_mul_add_correction (n : ℕ) (k : ℕ)
cycleCorrection_bound (n : ℕ) (k : ℕ)
```

The six extremal statements are direct applications. They introduce no new numerical certificate and no additional assumptions. The Python data independently evaluates the same zero-based correction recursion: an odd step at elapsed time `i` updates `C` to `3*C + 2^i`; at the final odd count `S`, the closed sum has term `3^(S-S_i)*2^i` for the odd step whose inclusive prefix odd count is `S_i`.

## Coordinator compilation and remaining release gates

No Lean/Lake invocation was made by m4. The coordinator initially found that `simpa` exposed `k ≤ 81 ∧ (¬ k = 81 ∨ n = 703 ∨ n = 1407)` rather than the implication target. The source now extracts that raw disjunction and builds the implication explicitly. After regeneration, the standalone source is byte-identical to the coordinator's repaired copy, whose empty log and `.time` file record exit 0 in 7.26 seconds. The key axiom report for the refutation, finite-drop, and maximum theorems contains only `propext`, `Classical.choice`, and `Quot.sound`.

The measured maximum RSS was 7,024,348 KiB (6.698940 GiB), so the `<5GB` request is **not satisfied**. This is not a Python estimate; it is the coordinator's `/usr/bin/time -v` result. Final integrated compilation, a complete all-declaration axiom audit, and release/Siege disposition remain coordinator gates. See `COORDINATOR_VERIFICATION.md` for exact source hashes and log paths.
