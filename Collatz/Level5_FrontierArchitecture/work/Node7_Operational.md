## Node 7 — Operational attack plan for Level 6

**Node ID & Title.** Node 7 — Exact carry blocks, same-witness Diophantine exclusion, and the aperiodic Lyapunov gap.

This node separates what is mechanically attackable now from the two remaining research inputs. It does not assign
[P] to a future result. Every item marked **Target** still needs a Lean statement and proof; every item marked [H]
is a genuine mathematical hypothesis, not merely a pending implementation task.

### 7.1 Exact bit-carry blocks

**Mathematical foundation.** For a word of length $k$ with $S$ odd positions, each odd step increases `Nat.size` by
at most one and each even step decreases it by exactly one. Therefore, writing $L'=\operatorname{Nat.size}(T^k(n))$
and $L=\operatorname{Nat.size}(n)$, one has the exact upper estimate

$$L'\le L+2S-k.$$

This follows by induction from the proved one-step alternatives, including equality at odd overflow. It is **not**
an equality for the whole block: different words with the same $(k,S)$ can have different carry behavior, and the
initial value and parity realization matter.

**Target.** Package a `BlockBitLengthBound` theorem whose statement retains the starting point, the actual parity
word, and the induction invariant. Then join it with the exact affine identity

$$2^kT^k(n)=3^Sn+C.$$

The affine identity is the place where the correction $C$ and the actual terminal value enter. The bit bound alone
cannot prove $T^k(n)<n$, because it is only an upper bound on the new size and says nothing sharp about the lower
bits or about $C$.

**Checks.** Use odd equality-overflow cases, an all-even block, an all-odd block, and $n=0$. A wrong proof replacing
`≤` by `<` must fail at $3n+1=2^{L+1}$. A wrong proof treating `Nat.size` as a real logarithm must fail at powers
of two and at zero.

*Needs:* Level 5 one-step bit dynamics and the actual accelerated parity word.

### 7.2 Periodic obstruction: two inequalities for the same witness

For a positive closed orbit, the integer equation is

$$\Lambda n=C,\qquad \Lambda=2^k-3^S,$$

while the logarithmic gap is

$$\Delta=k\log2-S\log3\neq\Lambda.$$

Level 3 supplies, under its exact hypotheses, the strict upper estimate

$$0<\Delta<\frac{C}{n3^S}.$$

Simons–de Weger v1.44 applies Rhin to obtain, in its notation and parameter range,

$$\Delta>\exp\!\bigl(-13.3(0.46057+\log K)\bigr).$$

These are **not two proofs of the same conclusion by themselves**. A closing argument needs a second, explicitly
witness-specific reverse/correction bound that is incompatible with the linear-form lower bound. Level 3's
`NontrivialCycleExclusionBound` names that separate input. Replacing it by a universal assertion over abstract
integer solutions is invalid: the scaled equation $2^2n=3n+n$ is a counterexample.

**Target [H].** Define a canonical cycle witness once, with its word, $(k,S,C,n)$, positivity, and parity
realization. Every Baker lower bound, correction upper bound, and exclusion inequality must refer to that same
witness. The contraction must be arithmetic and checkable, not a prose comparison of unrelated $(k,S)$ pairs.

**Continued fractions.** A small $\Delta$ forces $S/k$ close to $\log2/\log3$. Convergents and semiconvergents
therefore restrict the candidates at fixed height or fixed $m$. This is the Euler-style computational part: exact
finite candidate generation followed by exact arithmetic checks. It does not give a uniform exclusion for every
$(k,S)$ and it does not prove a height-free rank $L(k,S)$.

**Terminology gate.** Steiner's circuit is one odd-increasing run followed by one even-decreasing run; it is not
`cycleOdds = 1`. Simons–de Weger's $m$ counts local minima, not the period and not $S$. The published 2005 bound is
$m\le68$; author v1.44 (2010) is separately labelled with $m\le75$. Hercher's later theorem is $m\ge92$, again not
a universal no-cycle theorem.

*Needs:* Level 3 exact cycle identity and logarithmic upper gap; Level 4 natural-image and parity realization;
primary Rhin/Simons–de Weger statements.

### 7.3 Aperiodic obstruction: the actual Lyapunov gap

`AperiodicHighTailObstruction` is a `limsup` statement about accelerated parity. It is not the old finitary
`Nat.testBit` statement, whose frequency is zero automatically. A serious attack must produce, for each $n>1$, an
explicit positive $N$ with $T^N(n)<n$ from the low upper frequency.

The difficulties are exact:

- low `limsup` gives good prefixes at arbitrarily large scales, not every prefix;
- the correction $C$ prevents replacing $2^kT^k(n)=3^Sn+C$ by the coefficient inequality alone;
- a low `liminf` is weaker still and does not control `limsup`, as the raw alternating example proves;
- ordinary binary support has no direct bearing on accelerated parity;
- Terras/Korec/Tao are density statements and do not choose a witness for an arbitrary prescribed integer or for all
  later iterates of a descent recursion.

**Target [H].** Construct an orbit-specific first-passage/descent certificate. A valid certificate must expose its
time bound, positivity, correction estimate, and reason it applies to every subsequent value used by well-founded
descent. A density-one theorem or a finite-prefix average without this transfer is not a Lyapunov proof.

*Needs:* Level 1 Euler-product and correction estimates; the new exact block bounds; no hidden use of Terras's
Coefficient Stopping Time Conjecture, which remains open.

### 7.4 Effective ranks and finite search

Stabilization says only that a natural $n$ is finitary. The exact rank condition is $n<2^L$; consequently an
“effective rank” is useful only when accompanied by a height bound or a finite candidate set.

- For finitely many actual words with supplied ranks, `Finset.sup` gives one uniform rank constructively.
- For arbitrary correction data, `no_heightFreeRank` shows that $(k,S)$ alone cannot determine such a rank.
- Restricted $m$-cycle exclusions and computational lower bounds on the least element can enlarge a finite search,
  but they do not provide a universal rank or exclude every cycle.

**Target.** Every search layer must print its exact domain: $(k,S)$, the actual word, its correction, positivity,
height bound, and parity realization. A successful finite check must not be promoted to an unbounded universal
statement.

*Needs:* Level 5 stabilization and periodic counterexamples; source-specific computational bounds.

### 7.5 Level 6 milestone DAG and acceptance gates

| Node | Required statement | Evidence needed | Status |
|---|---|---|---|
| **L6-A** | Exact block bit-length and affine-carry package | Induction with actual words and equality-overflow checks | Foundation in Level 5; integrated block target open |
| **L6-B1** | Linear-form lower gap for a canonical witness | Exact Baker/Rhin hypotheses and constants; no invented instantiation | [H] |
| **L6-B2** | Reverse correction bound for the **same** witness | Arithmetic contradicting L6-B1 without scaled/spurious solutions | [H] |
| **L6-C** | Positive nontrivial-cycle exclusion | L6-B1 + L6-B2, or another complete proof | [H] |
| **L6-D** | Positive-time Lyapunov descent | Orbit-specific first-passage certificate with correction control | [H] |
| **L6-E** | Finite-prefix rigidity at every $n>1$ | Global accelerated `limsup` proof, not a density corollary | [H] |
| **L6-F** | Package L6-C + L6-D + L6-E | Three explicit fields | [H] |
| **L7** | Positive arrival at `1` | `level6_implies_level7` | **[C], already reduced in Lean** |

There is no legitimate dependency from L7 back to a proof of L6-E. Convergence does imply Lyapunov and cycle
exclusion, but that observation cannot be used circularly to prove convergence. Nor does it prove finite-prefix
rigidity.

### 7.6 Prohibited shortcuts

- Do not use natural subtraction before deriving the cycle equation in `ℤ`.
- Do not replace $\log x<x-1$ by the false uniform $\log x<x/3$.
- Do not infer $0<\Lambda$ from $S\ge1$; the all-odd length-two candidate is negative.
- Do not infer integrality from $\Lambda>0$: $(k,S,C)=(3,1,1)$ gives $1/5$.
- Do not call a rational affine candidate a natural Collatz cycle without parity realization.
- Do not use `BoxAsDyadic → BoxPointwise`, or identify `liminf` with `limsup`.
- Do not identify period, odd count, and local-minimum count.
- Do not hide an open field in a typeclass instance or introduce a custom axiom to close it.

These restrictions are part of the roadmap's acceptance contract, not stylistic preferences.
