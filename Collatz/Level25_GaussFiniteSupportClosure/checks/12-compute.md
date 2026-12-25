# Recomputation check of entry #12

All numerical audits use exact Python integers and none invokes Lean or Lake. They test the symbolic arguments but do not replace the kernel proofs.

## Prefix, parity and arithmetic support

- Prefix coherence: 8,001 prefix/suffix pairs, with 762 positive cases on each side and zero mismatches; 8,191 inverse and 8,191 reconstruction checks through length 12.
- Arithmetic support: 262,416 positive-`L` size/shell equivalences, 16,705 divisor cases, 24,604 power-divisor cases and 6,400 exact affine identities, plus all five omitted-hypothesis counterexamples.
- Parity congruence: 890,455 assertions covering reconstruction modulo `2^k`, congruence iff, bounded injectivity, arbitrary-word realization, splitting, double-block return and affine transport.
- Independent adversarial model: all 8,191 words through length 12, 8,190 snoc extensions, 7,967 affine instances and all 78 sealed rebel counts.

## Suffix escape

- 3,328 additive-cap and coarse-affine checks, 6,643 all-true divisibility checks and 1,651 canonical suffix cases; zero violations of either the strong or requested cutoff.
- Independent checks: 24,585 direct threshold/later cases, 2,785 below-threshold shell witnesses, 65,504 sharp-cutoff/affine cases and 129,497 all-true divisibility instances.
- Empty prefix and `m=L` uniformly refute weakening the strong cutoff to `m ≥ k0+L`; the original prefix-stationarity inference is separately refuted by `R([])=0` versus `R(TT)=3`.

## Periodic words

For every block `TT`, `TTF`, `TFT`, `FTT`, exact residue and independent orbit realization pass for every `k ≤ 12`, and affine witnesses pass for `t ≤ 8` at every phase. The independent adversarial audit extends every prefix divisibility check through length 60 and full blocks through 30 repetitions. Full repeats are rebel; the non-rebel partial prefixes and small threshold exceptions are explicitly retained.

## FSNT equivalence

- Exact `1 ↔ 2` formulas through 100 cycles and arbitrary-tail count bounds through 1,000 steps.
- Power packaging `729^151·3^r < 1024^151·4^r` checked exactly for `r=0..100`; the chosen `q=755` is valid, while `q=576` refutes the attempted stronger boundary.
- Every `1 ≤ n ≤ 4096` has hit time at most 150 and is non-rebel at `k=1660`; every low shell `L=2..12` passes. The maximum computed hit time is 150 at 3711.
- Independent low-shell checks cover 8,188 direct dynamic growth instances at `k=1660,1661`.

These computations establish only the stated finite evidence. They do not establish `FiniteSupportNonTrapping`, its dynamic equivalent, `NoCompensatedDropWindow`, or unconditional Collatz.
