# Level 10 SurvivorTree16 — final proof report

**Status**: PROVED #26. The argument was checked by: lean, model.

The gate also records an independent `compute` check. Direct Lean elaboration, `lake build Collatz`, full `lake build`, the 548/548 public axiom audit, independent numerical checks, and other-model review passed. No requested verification stage was skipped.

The literal hierarchy and raw `<9%` claim are false and are explicitly refuted: `x=73` has `S8=5` and `S16=11`, while `N16=6885` (10.505676%). The corrected tree `Survives8 ∧ Survives16` has 4127 classes (6.297302%). Thresholds are distinguished as uniform 573, fixed-times 8/16 non-descent cutoff 3, and exact existential-certificate cutoff 2. The converse holds at every cutoff. No residual proposition or Collatz convergence statement is inhabited unconditionally.

Bibliographic context is the standard parity-vector theory of R. Terras, *A stopping time problem on the positive integers*, Acta Arithmetica 30 (1976), 241–252, DOI `10.4064/aa-30-3-241-252`. All results used here are proved locally in Lean; no external theorem is assumed.


## Claim and corrected boundary

`CollatzSurvivorTree16.lean` proves exact block algebra, dyadic fiber lifting, the literal 16-step census, the corrected 37-fiber survivor tree, sharp threshold reductions, and conditional bridges to Carry and accelerated convergence. It does not prove Collatz unconditionally.

Two literal requests are false and are proved false rather than asserted:

- `Survives16 73` holds while `¬Survives8 (73 % 256)` holds; hence `Survives16` is not a subtree of `Survives8`.
- The literal count is `N16 = 6885`, so `6885 / 65536 > 9%`.

The actual pruned tree is `TreeSurvives16 x := Survives8 (x % 256) ∧ Survives16 x`, with 4127 classes. The difference `6885 - 4127 = 2758` is exactly the number of counterexamples to the proposed parent implication.

## 1. Exact block algebra and fibers

The accelerated map is `n/2` on even inputs and `(3n+1)/2` on odd inputs. The orbit is function iteration. The forward odd count satisfies

`cycleOdds n (j+k) = cycleOdds n j + cycleOdds (T^j n) k`.

The forward correction composes as

`C(j+k) = 3^(S₂) * C(j) + 2^j * C₂`,

where `S₂` is the odd count of the second block. Induction on the second block proves both laws. If two exact affine identities hold on the first and second block, substitution gives

`2^(j+k) * T^(j+k)(n) = 3^(S₁+S₂) * n + (3^S₂*C₁ + 2^j*C₂)`.

One accelerated step consumes one dyadic bit. Consequently the odd count and correction depend only on the input modulo `2^k`.

Writing `n = 256*q+r`, the affine identity gives the exact fiber law

`T^8(256*q+r) = 3^(cycleOdds r 8)*q + T^8(r)`.

Thus the next residue modulo 256 is determined by `r` and `q mod 256`, hence by `n mod 65536`. In `ZMod 256`, `3^64=1`; since eight steps give `S≤8`, multiplication by `3^(64-S)` recovers `q` from the lifted value minus `T^8(r)`.

## 2. Literal census and corrected tree

`Survives16 x` means `11≤cycleOdds x 16`. Ordinary `decide` over 256 chunks of 256 residues gives

`Nat.count Survives16 65536 = 6885`.

The histogram for `S=0,...,16` is the binomial sequence

`1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1`.

The top six coefficients sum to 6885, or approximately 10.5057%, so the proposed raw `<9%` statement is false. At 73 the first and second blocks have 5 and 6 odd states, proving the hierarchy counterexample.

The corrected tree adds the parent condition. The 37 parent fibers have 9472 pairs. Their counts are 93 for each of 28 parents with `S8=6`, 163 for each of 8 parents with `S8=7`, and 219 for the unique parent with `S8=8`, so

`28*93 + 8*163 + 219 = 4127`.

A grid cardinality argument identifies this sum with `Nat.count TreeSurvives16 65536`: decompose every input uniquely as `256*(x/256)+x%256`; non-parent fibers are empty, and on each parent fiber the raw and corrected counts coincide. Thus the actual filtered finite set has 4127 elements, about 6.2973%, which is below 9%. The raw/tree difference is 2758.

The executable reverse odd-count recursion is proved equal to the canonical forward recursion, so both cardinality theorems hold for the public `Survives16` and `TreeSurvives16`, not merely for an internal representation.

## 3. Thresholds and finite base

For a length-16 parity word with `S` odds, induction proves

`C + 2^16 ≤ 2^(16-S) * 3^S`.

For `S≤10`, the maximum correction ratio is `3713600/6487`, attained at residue 65472 with `T^16=59048`. Therefore 573 is the least uniform residue-class cutoff: `6487*572 < 3713600 < 6487*573`.

If `n≥573` and `T^16(n)≥n`, then `Survives16 (n%65536)`. Independently, the Level-9 argument gives `Survives8 (n%256)` when `T^8(n)≥n` and `n≥26`.

Finite kernel checks below 573 show that good-class non-descents at time 16 are only `0,1,2`. Thus the exact global 16-step cutoff is 3. The Level-9 small exceptions `7,9,18,19,25` all descend by time 16. Consequently, for every `n≥3`, simultaneous non-descent at 8 and 16 implies both `Survives8 (n%256)` and `Survives16 (n%65536)`, exactly the corrected tree predicate. Input 2 shows that 3 is least possible.

Eight ordinary `decide +revert` chunks cover all `3≤n<573` and give positive numerical descent within 64 steps; independent computation finds maximum first-descent time 59 at 27.

The existential `SixteenStepDescentCertificate` is different: it asks for some `1≤k≤16`, not for non-descent at both fixed times. At `n=2`, `k=1` already gives `1<2`, so the certificate at cutoff 2 follows by using the existing certificate at 3 for every larger input. Its small companion at 2 is empty. Cutoffs 0 and 1 are refuted respectively by the impossibility of descent below 0 and below 1. Thus **2 is the exact least cutoff for the finite existential decomposition**, while 3 remains sharp only for the fixed-times statement.

## 4. Conditional residual and convergence

The residual `[H]` `HighOddDensityResidue16Conjecture N₀` requires, from every large input in the corrected survivor tree, a positive-time critical affine descent below that same input. The critical criterion is equivalent to actual numerical descent. A literal-survivor variant is exposed separately; it restricts to the tree by projection.

Outside the tree, the existential certificate at the exact least cutoff 2 gives a witness within 16 steps. Inside the tree, `[H]` applies. The eight small chunks discharge the base below 573; at cutoffs 2 and 3 the small interface is empty. Hence `[H]` and the two finite certificates give positive numerical descent at every `n≥3`, and therefore canonical `CarryOverflowNonPersistence` through the value branch. The valid certificates and closures at cutoff 3 are preserved, without calling 3 the existential minimum.

A smaller `Nat.size` implies a smaller value. Strong induction on the current natural value proves accelerated arrival at 1. The Level-9 residual follows from convergence. Conversely convergence supplies positive-time descent on every large survivor class at **every cutoff**: `n=0` and `n=1` fail the tree predicate, and for `n≥2` arrival at one has positive time. The former side condition `1<N₀` is removed, also from the literal-survivor variant, and the residual has exactly Collatz strength modulo the proved finite certificates.

No residual proposition, Carry statement, or convergence proposition is inhabited unconditionally.

## 5. Kernel strategy

The raw count is split into 256 independently checked chunks of 256 residues. The corrected tree checks only 9472 pairs, with a separate transposed-grid proof. Small descent uses eight independent chunks. All finite decisions are ordinary `decide`, without `native_decide`, unsafe evaluation, or a monolithic global Boolean certificate. Independent Python checks repeat the full 65536-class census, fiber formulas, block composition, threshold data, and all 570 small cases.
