# Level 17 — Non-Descent Rigidity

## Status: main components proved, literal objective refuted

The module `CollatzNonDescentRigidity.lean` is standalone with only `import Mathlib`. The affine identity, correction bound, parity-word rigidity, and Archimedean–2-adic clash are proved unconditionally `[P]`, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The joint literal objective is instead **`REFUTED #3`**: $n=27$ does not maximize first-descent time over $3\le n<4096$. The kernel-certified maximum is 81, attained by 703 and 1407; 27 first descends at 59. Moreover, the universal strict form for $n\ge3,k\ge1$ remains **OPEN**, because it is equivalent to excluding returns in nontrivial cycles and does not follow from the Archimedean argument.

The RSS constraint $<5$ GB is **not met**: `import Mathlib` alone already measures about 6.75 GB. The complete module nevertheless remains around 7.15 GB, compiles in a few seconds, and was built without other concurrent builds.

## 1. Affine identity and exact correction

With $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$, `cycleOdds n k` counts odd inputs in the first $k$ steps. The natural correction satisfies

$$C(n,0)=0,\qquad C(n,k+1)=\begin{cases}
C(n,k), & \text{even step},\\
3C(n,k)+2^k, & \text{odd step}.
\end{cases}$$

The theorem `two_pow_mul_orbit_eq_three_pow_mul_add_correction` proves, for every $n,k$:

$$2^k\,acceleratedOrbit(n,k)=3^{cycleOdds(n,k)}n+C(n,k).$$

In sum form, if step $i$ is odd, its contribution is $3^{S-S_i}2^{i-1}$, where $S_i$ is the number of odd steps through $i$. Thus $C>0\iff S>0$ and $S\le k$.

The bound is first proved without subtraction:

$$2^S(C+2^k)\le3^S2^k.$$

Cancelling $2^S$ and using $S\le k$ gives

$$C\le(3^S-2^S)2^{k-S},$$

valid also at $k=0$. Equality is proved under `OddSuffix`, namely when all odd steps are the final ones; the value of $S$ alone is insufficient.

## 2. Euler–Gauss: a parity word is a residue class modulo $2^k$

`parityWord n k` is the chronological list of input parities at times $0,\ldots,k-1$. The theorem `parity_word_fixes_residue_mod_pow2` proves

$$parityWord(n_1,k)=parityWord(n_2,k)\iff n_1\equiv n_2\pmod{2^k}.$$

The congruence-to-word direction lowers each congruence through an accelerated step: from $2M$ to $M$. The converse uses the shared input parity and climbs from $2^k$ to $2^{k+1}$; for an odd step, 3 is cancelled because it is coprime to the modulus. The case $k=0$ is included: empty word and modulus 1.

Consequently, a prescribed word has at most one residue class realizing it (`non_descent_class_uniqueness`). On a shared word, $S$ and $C$ also coincide because they depend only on the bits. Finally, the affine identity immediately gives

$$2^k\mid3^S n+C(n,k),$$

without any non-descent hypothesis.

## 3. Archimedean–2-adic clash

Let `NonDescentPrefix n k` be the condition $n\le acceleratedOrbit(n,j)$ for every $1\le j\le k$. Then

$$2^k n\le3^S n+C(n,k),$$

and hence, when $3^S<2^k$,

$$(2^k-3^S)n\le C(n,k).$$

The `Int` form avoids truncated natural subtraction; the `Nat` form remains valid even without the sign hypothesis.

The sufficient criterion is unconditional:

$$2^k\ge2\,3^S\ \land\ C<3^S n\implies
\exists j,\ 1\le j\le k\ \land\ acceleratedOrbit(n,j)<n.$$

The proof more precisely gives descent at endpoint $j=k$: non-descent would produce

$$2^k n\le3^S n+C<2\,3^S n\le2^k n,$$

a contradiction.

### Why the universal strict form is not asserted

For $n>0$, the requested rational expression is equivalent to $3^S+C/n$. Under the affine identity, the non-strict form is equivalent to $n\le acceleratedOrbit(n,k)$, the strict form to $n<acceleratedOrbit(n,k)$, and equality to a return $acceleratedOrbit(n,k)=n$.

The unconditional result is therefore **non-strict**. The strict form follows only with explicit growth or with non-descent plus non-return. For $k\ge1$, asserting it universally for every $n\ge3$ would exclude every nontrivial positive cycle: choosing the cycle minimum, the whole prefix would be nondecreasing and the last point would equal the first. This is a cycle-exclusion problem, not an Archimedean consequence. If $k=0$, the strict form is even false: both sides equal 1.

## 4. Lightweight finite certificate

The `Finite` namespace contains a fused search that preserves the current orbit value and its soundness/firstness proof. Sixteen ordinary `by decide` chunks cover all 4,093 inputs: 15 with 256 and one with 253. There is neither monolithic enumeration nor `native_decide`.

The theorems certify:

- for every $3\le n<4096$, a first descent within $12\,Nat.size(n)$;
- `IsFirstDescent 27 59` and value 23;
- maximum 81, with `IsFirstDescent 703 81` and `IsFirstDescent 1407 81`;
- every first descent at 81 in the range implies $n=703\lor n=1407$;
- affine identity and correction bound on 27, 703, and 1407, including $S$, $C$, and numerical values of both sides.

The first time of 27 is therefore 59, but the maximum is 81. Two independent Python implementations also confirm that 27 maximizes the ratio $k/Nat.size(n)$ with $59/5$: the latter is an external audit, not a Lean theorem added without a certificate.

## Overview of the seventeen levels

| Level | Actual content | Frontier |
|---|---|---|
| 1 — Terras Density | Dyadic prefixes, Euler product, density | No global convergence |
| 2 — Sublinear Entropy | Binomial entropy and sublinear contraction | Does not imply pointwise truth |
| 3 — Diophantine Rigidity | Cycle equations and logarithmic gaps | Distinct open hypotheses |
| 4 — 2-adic Finitary Bridge | 2-adic states and finitary programs | Conditional bridges |
| 5 — Frontier Architecture | Constructive reductions and `Nat.size` | Explicit frontier |
| 6 — Continued Fractions | Correction, Legendre, small periods | Open inputs not inhabited |
| 7 — Penultimate Bridge | Sharp bounds and periods through 19 | Conditional Carry |
| 8 — Master/Bit-Run Sieve | Equivalences and finite certificates | No global proof |
| 9 — Residue Sieve 256 | 37 survivors out of 256 | Closure only from explicit hypotheses |
| 10 — Survivor Tree 16 | 4,127 parents out of 65,536 | Conditional closure |
| 11 — Adaptive Sieve | 559690 classes and adaptive runs | Linear window not inhabited |
| 12 — Bit Entropy Potential | Hamming, runs, and potential | Window refuted; conditional drift |
| 13 — Cycle Exclusion | Cycle equations, $K\le32$, descent | General case open |
| 14 — Carry Barrier Isolation | `00` barrier, islands, and finite potential | Global drift not inhabited |
| 15 — Multi-Step Dynamics | Correct laws, blocks, barriers, finite $c=13$ | Literal objective refuted |
| 16 — Island/Zero Compensation | Sharp bounds, prefixes, finite $R_3$ | Case B; no global invariant |
| 17 — Non-Descent Rigidity | Affine form, words modulo $2^k$, descent through 4095 | Maximum at 27 refuted; strict form open |

## Verification

- Integrated candidate: 234/234 `#print axioms` reports with standard axioms only and zero errors or warnings.
- Installed direct build: `checks/module-direct.log` and `checks/module-direct.time`.
- Lake build: `checks/lake-collatz.log` and `checks/lake-all.log`.
- Complete table: `VERIFICATION.md`.
- Mathematical status and gate: `proof.md` and `checks/siege-gate.log`.
- Data and components: `work/integration/`; manifest: `checks/SHA256SUMS`.
- RSS baseline and complete module: `checks/release/resources.json`.

No global drift, general cycle exclusion, or proof of Collatz is asserted.
