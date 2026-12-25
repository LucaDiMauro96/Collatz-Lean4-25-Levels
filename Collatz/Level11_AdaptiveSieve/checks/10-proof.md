# Status

**PROVED #17. The argument was checked by: lean, model.**

The independent `compute` check also passed. The delivered module, its exact public statements, and the complete proof were checked separately. Direct Lean elaboration, `lake build Collatz`, and the full `lake build` all passed with zero errors and zero warnings; all 501 public declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

No external literature or web result is used. No additional review round was needed beyond Ultramath swarm `smxyx5ov1`, whose six accepted components were read and replayed. The named linear-window proposition is now explicitly refuted `[X]` at `n=27`, not presented as an open hypothesis. Its vacuous conditional closures have been removed; **neither accelerated nor standard Collatz is claimed unconditionally**.

# Level 11 Adaptive Sieve — proof summary

## 1. Accelerated dynamics and exact affine form

Write $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. The orbit is based at time zero, and $S_k$ counts odd states at times $0,\ldots,k-1$. The forward correction satisfies $C_0=0$ and

$$C_{k+1}=\begin{cases}C_k,&T^k(n)\text{ even},\\3C_k+2^k,&T^k(n)\text{ odd}.\end{cases}$$

Induction gives

$$2^kT^k(n)=3^{S_k}n+C_k.$$

Parity up to time $k$ depends only on $n\bmod 2^k$. Hence so do $S_k$ and $C_k$. On a dyadic fiber, for $r<2^k$,

$$T^k(2^kq+r)=3^{S_k(r)}q+T^k(r).$$

Consecutive blocks compose according to $S_{j+k}=S_j+S'_k$ and $C_{j+k}=3^{S'_k}C_j+2^jC'_k$.

## 2. Sharp correction and threshold

The additive correction bound, proved by induction on the parity word, is

$$C_k+2^k\le 2^{k-S_k}3^{S_k}.$$

At $k=24$, suppose $S=S_{24}\le15$. Non-descent $n\le T^{24}(n)$ and the affine identity imply

$$(2^{24}-3^S)n\le C_{24}.$$

Here $3^{15}<2^{24}$, so every denominator is positive. The largest correction ratio occurs at $S=15$, where the sharp bound gives

$$C_{24}\le512(3^{15}-2^{15})=7329863168,\qquad 2^{24}-3^{15}=2428309.$$

The base inequality is strict at $N=3019$, and `descent_of_base` propagates it to every larger $n$. Thus non-descent at time 24 forces $S_{24}\ge16$. The residue $16776704=2^{24}-2^9$ has $S_{24}=15$ and exactly the extremal correction, while $2428309\cdot3018<7329863168<2428309\cdot3019$. Therefore 3019 is sharp for this unrestricted uniform ratio argument.

The same correction argument supplies the eight-step threshold 130 and sixteen-step threshold 573. Simultaneous non-descent at times 8, 16, and 24 above 3018 consequently yields all three conjuncts of

$$TreeSurvives24(x):=Survives8(x\bmod256)\land Survives16(x\bmod65536)\land Survives24(x\bmod16777216).$$

Twelve bounded kernel chunks cover the remaining joint cases below 3019. A separate incremental search, also chunked into 256-input certificates, proves that every $3\le n<3019$ has some positive descent time at most 81. This distinction matters: $n=27$ does **not** descend at exactly time 24. Combining the large and small joint arguments gives the exact global cutoff 3; input 2 is the lower counterexample.

## 3. Exact tree count by two methods

First, the transposed-grid bijection $x\leftrightarrow(x/65536,x\bmod65536)$ gives

$$TreeN24=\sum_{r<65536,\ TreeSurvives16(r)}Nat.count\ (\lambda q.\ Survives24(65536q+r))\ 256.$$

For a parent $r$, put $A=S_{16}(r)$ and $b=T^{16}(r)$. The fiber law gives $T^{16}(65536q+r)=3^Aq+b$. Since $3^A3^{64-A}=3^{64}\equiv1\pmod{256}$, multiplication by $3^A$ is invertible modulo 256. Explicit forward/backward affine maps therefore transport each 256-lift fiber count to

$$Nat.count\ (\lambda z.\ 16\le A+S_8(z))\ 256.$$

Only six suffix counts are needed for actual parents: $93,163,219,247,255,256$ for $A=11,\ldots,16$. The executable fused profile is proved equal to the canonical orbit and odd count. The formal sum is split into 256 independent blocks of 256 possible parents; each subtotal is kernel-certified separately, and their sum is 559690. There is no global $2^{24}$ decision procedure and no global filtered-sum decision procedure.

Independently, Python performs direct tracing of exactly $4127\cdot256=1056512$ stage-24 lifts and checks the affine correction at every stage. A parity-word/binomial computation uses parent multiplicities $(2184,1302,504,120,16,1)$ and obtains

$$2184(93)+1302(163)+504(219)+120(247)+16(255)+1(256)=559690.$$

A third audit derives the parent histogram from all $2^{16}$ eight-bit-prefix words, not from a $2^{24}$ census. Thus the requested $3\%$ bound is refuted by both Lean arithmetic from the exact count and independent computation; a strict $4\%$ bound follows.

## 4. Mersenne obstruction and adaptive odd runs

If $n+1=2^r m$, the odd-prefix formula proves that all iterates before time $r$ are odd. In particular $n=2^K-1$ has its first $K$ iterates odd, so no fixed horizon can work at every input. The exact identity $Nat.size(2^K-1)=K$ includes $K=0$.

Conversely, an odd prefix of length $r$ forces $2^r\le n+1$, hence $r\le Nat.size(n)$. Applying this to the prefix of length $Nat.size(n)+1$ yields some even iterate at a position $j\le Nat.size(n)$. Taking the first such position with `Nat.find` gives a maximal initial odd run ending in an even iterate. Reindexing by orbit addition gives the same decomposition from any current start $orbit(n,a)$, with run length bounded by the size of that start.

## 5. Bit balance and refutation of the linear window

For a positive start, an even step decreases binary size by exactly one. An odd step increases size by at most one, while its bit-balance allowance is two. Induction therefore proves

$$Nat.size(orbit(n,k))+k\le Nat.size(n)+2S_k.$$

If $2S_k<k$, cancellation gives $Nat.size(orbit(n,k))<Nat.size(n)$, and hence numerical descent. Positivity is necessary: the unqualified inequality fails at $n=0,k=1$.

The literal proposition is

$$\exists c\ge1,\ \forall n\ge3,\ \exists k,\quad 1\le k\le c\cdot Nat.size(n)\land2S_k<k.$$

It is false at `n=27`. The finite prefix up to time 69 and the two-phase cycle give, for every `t`, states `2` and `1` at times `69+2t` and `70+2t`, with odd counts `41+t` at both times. Together with the kernel-checked finite prefix this proves `k≤2S_k` for every `k`, contradicting the required strict inequality. The module retains only `not_linearBitWindowCollatzConjecture` as the acquired negative result; all closures that used this proposition as a premise have been deleted.

The independent valid results remain: positive-start bit balance, strict size descent from `2S_k<k`, generic carry/descent induction, and the exact equivalence between accelerated and standard convergence. The module proves no unconditional Collatz statement.

## Verification status

The complete standalone source compiled with Lean 4.33.1 and warnings as errors. Direct elaboration passed; `lake build Collatz` completed 8719 jobs and the full `lake build` completed 8731 jobs in 1:46.27. All 501 public declarations have real `#print axioms` reports restricted to `propext`, `Classical.choice`, and `Quot.sound`; attributes and both apostrophe declarations are included. The independent Python audit and all four fail-closed audit tests pass.

The Siege gate is **PROVED #17**, checked by `lean` and `model`, with an additional passing `compute` check. The clean proof and the three check records are `checks/17-proof.md`, `checks/17-lean.md`, `checks/17-compute.md`, and `checks/17-model.md`; the gate output is `checks/siege-gate.log`. See `VERIFICATION.md` and `checks/SHA256SUMS` for the release record.
