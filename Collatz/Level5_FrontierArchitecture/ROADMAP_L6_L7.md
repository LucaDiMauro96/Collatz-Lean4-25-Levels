# Roadmap: Collatz Level 5 frontier reduction and conditional Level 6/7 closure

**Summary.** This roadmap organizes autonomous Lean 4.33.1/Mathlib components
for exact bit-length dynamics, bounded-orbit/pigeonhole arguments, accelerated
frequency/reduction logic, and periodic finitary obstruction. It then packages
finite-prefix rigidity, positive-cycle exclusion, and Lyapunov descent as
**open Level 6 hypotheses** and defines Level 7 as reaching `1`. The only
Level 6 $\to$ Level 7 theorem sought here is the conditional deterministic
closure. No literature citation discharges those hypotheses.

This is not a roadmap to assert an unconditional Collatz proof. In particular,
Terras/Korec density, $2$-adic ergodicity, restricted $m$-cycle exclusions,
Baker/Rhin lower bounds, and Tao's almost-all theorem are background literature,
not substitute proofs of the Level 6 fields.

The detailed claim-by-claim source audit, URLs, and access limitations are in
[SOURCE_AUDIT.md](SOURCE_AUDIT.md).

## Conventions

### Status labels

- **[P]** proved in Lean in the existing Levels 1–4 or accepted Level 5
  component.
- **[C]** a Lean implication with explicit hypotheses.
- **[H]** an open hypothesis or proposed interface, not a proved assertion.
- **[L]** proved in the cited literature but not thereby formalized in Lean.
- **[X]** a counterexample or forbidden strengthening.

Every Lean component must use only `import Mathlib` (or local imports of its own
verified components), `set_option warningAsError true`, no
`sorry`/`admit`/`native_decide`/`opaque`/custom axioms, and `#print axioms` for
principal declarations. Standard `propext`, `Classical.choice`, and
`Quot.sound` dependencies are acceptable; the build log is part of the
artifact.

### Dynamics and observables

The accelerated map and orbit are
$$\operatorname{acceleratedStep}(n)=
\begin{cases}n/2,&n\bmod2=0,\\(3n+1)/2,&\text{otherwise},\end{cases}
\qquad
\operatorname{acceleratedOrbit}(n,k)=T^k(n),$$
with $T^0(n)=n$. Positive-time descent means $k\ge1$ and $T^k(n)<n$; time zero
cannot discharge it. Reaching `1` means $\exists k,\ T^k(n)=1$. Zero is a
periodic fixed point, while the positive trivial accelerated cycle is
$1\leftrightarrow2$.

Three different streams must remain distinct:

1. accelerated parity $k\mapsto\mathrm{oddBit}(T^k(n))$;
2. ordinary binary digits $j\mapsto\mathrm{Nat.testBit}(n,j)$;
3. coherent `binaryBits z`, which equals stream (2) on a natural image, not
   stream (1).

The rigidity threshold is $\theta_{\mathrm{crit}}=\log2/\log3$. Korec's
sublinear descent exponent uses $\log3/\log4=\log3/(2\log2)$ instead. These
numbers and their roles must not be interchanged. Likewise, `liminf` in the old
binary `HighOddFrequency` is not `limsup` in accelerated finite-prefix
rigidity.

### Density and distribution

Natural density, logarithmic density, and the project's `BoxAsDyadic`
semantics require separate statements. A natural- or logarithmic-density-one
conclusion is not pointwise truth. A fixed existential predicate and a family
whose horizon depends on the dyadic scale also require separate counting
statements.

### Cycles and corrections

For an accelerated prefix, let $S$ be its odd count and define $C$ by $C_0=0$,
$C_{i+1}=3C_i+2^i$ at an odd step and $C_{i+1}=C_i$ at an even step. Then
$$2^kT^k(n)=3^Sn+C.$$
A period-$k$ closed orbit gives $(2^k-3^S)n=C$. Positive natural periodic data
require explicit positivity and parity realization; rational/affine membership
alone is insufficient. A natural periodic point is finitary automatically
because its ordinary base-two expansion has finite support.

Steiner's circuit/1-cycle and Simons–de Weger's $m$-cycle count structural runs
or local minima. They do **not** mean `cycleOdds = 1` or `m = period`.

## Dependency DAG

Solid edges are verified/proposed mathematical reductions. Dotted edges are
literature motivation only and cannot be used to discharge open fields.

```text
 exact bitLength dynamics ----+
                              +--> bounded-orbit finite-window/pigeonhole --+
 bounded support equivalences -+                                          |
                                                                            v
 periodic natural-image/Λ bridge ------------------> gap/reduction logic --> Level 6 package
 refined accelerated carry + explicit cycle exclusion          ^               |
 countermodels (successor, zero, spurious affine states) ------+               |
                                                                               v
                                                                   Level 6 ⇒ Level 7 [C]

 Terras/Korec density .....................> interface boundaries only [L]
 Lagarias 2-adic dynamics .................> interface boundaries only [L]
 Steiner/Simons–de Weger + Baker/Rhin .....> restricted-cycle hypotheses only [L]
 Tao almost-all minima ....................> interface boundaries only [L]
```

Hard closure chain:
$$\text{rigidity}+\text{Lyapunov}\Longrightarrow\text{strict descent}
\Longrightarrow\text{bounded positive orbits},$$
then, with positivity preserved and $T(2)=1$,
$$\text{bounded positive orbit}+\text{positive-cycle exclusion}
\Longrightarrow\text{reaches one}.$$
If a refined carry hypothesis literally packages accelerated rigidity and cycle
exclusion, then refined carry + Lyapunov supplies the same closure by
projection. The old binary carry hypothesis does not supply the first package.

## Node 1 — Existing formal baseline and exact statement boundaries

**Node ID & Title.** Node 1 — Levels 1–4 and m6 audit as supplier contracts.

**Mathematical Statement.** Use only what the existing declarations actually
say.

1. **Terras finite prefix [P].** `CollatzDeltaErgodic.terras_density` proves
   that the proportion of $2\le n<2^N$ with no descent at any time $k\le N$
   tends to zero. It is not pointwise descent and is not, syntactically, the
   literal natural-density predicate in Terras's paper.
2. **Korec dyadic form [P].**
   `CollatzSublinearEntropy.boxAsDyadicFamily_korec` proves the finite-horizon
   family $\exists m\in[1,k],\ T^m(n)<n^\theta$ for
   $\theta>\log3/(2\log2)$; `boxAsDyadic_korec` proves the fixed existential
   predicate in `BoxAsDyadic` semantics. A separate counting bridge is needed
   to present these as Korec's literal natural-density statement.
3. **Cycle arithmetic [P].** Level 3 proves the exact prefix/cycle identities,
   the strict logarithmic upper gap, and the elementary `cycleOdds = 1`
   classification. Its effective gap and correction exclusion remain [H].
4. **Binary finitary semantics [P].** Level 4 proves that ordinary binary
   frequency of a finitary natural program tends to zero. Its strong old
   `FinitaryCarryObstruction` is restricted to positive finitary programs and
   is equivalent to its coherent cycle-exclusion conjunct. It does not prove
   accelerated rigidity or Lyapunov descent.
5. **Conditional closure [C].** `ConditionalClosure.lean` proves
   `reachesOne_of_rigidity_and_lyapunov_and_cycles` and the packaged
   `reachesOne_of_level4ToLevel5Hypotheses`. All three inputs remain visible.
6. **Countermodels [P/X].** The m6 audit proves that successor dynamics has
   accelerated-style odd-frequency limit $1/2<\theta_{\mathrm{crit}}$, no
   positive periodic point, and no descent. It also distinguishes binary bits
   from accelerated parity and exhibits nonpositive/nonintegral affine cycle
   candidates. Level 4 proves that zero makes unrestricted finitary cycle
   exclusion false.

**Target Lean 4 Signature.** Reuse exact statements or faithful local copies;
do not rename a weaker statement after a stronger literature theorem. In
particular, do not change `terras_density`, `boxAsDyadic_korec`, or
`single_odd_cycle_values` into pointwise rigidity, Steiner's circuit theorem,
or global cycle exclusion.

**Dependencies.** `Mathlib`; existing source files for reading conventions only.
New autonomous components must not import or modify Levels 1–4.

**Proof obligations.** Check signature fidelity, time-zero behavior, strict
versus nonstrict inequalities, and the exact density/dyadic quantifier order.

**Gate.** Each copied interface is checked against the original declaration;
each claimed projection has a compiled theorem or is labelled [H]/[X].

## Node 2 — Literature reductions that are not available

**Node ID & Title.** Node 2 — Non-implication barriers from primary sources.

**Mathematical Statement [L/X].** The following are forbidden as proof steps.

| Literature result [L] | It does not prove |
|---|---|
| Terras: finite stopping time has natural density one | stopping time for every $n$, orbit boundedness, low parity `limsup`, or Lyapunov |
| Korec: $T^n(y)<y^c$ on natural density one for every $c>\log_4 3$ | a uniform horizon independent of $y$, the endpoint exponent, or pointwise descent |
| Lagarias: $T$ is strongly mixing on $\mathbb Z_2$ and $Q_\infty$ is a parity encoding | any statement at every ordinary integer; the integers have $2$-adic measure zero |
| Böhm–Sontacchi: finitely many affine rational candidates at fixed length | integrality, positivity, natural-image membership, or parity realization of every candidate |
| Steiner: no nontrivial positive circuit cycle | exclusion of arbitrary cycles, or the separate `cycleOdds = 1` theorem by attribution alone |
| Simons–de Weger: no nontrivial $m$-cycles for $m\le68$ in the 2005 journal version | exclusion for every $m$, every period, or every odd count; the later v1.44 bound is $75$ |
| Baker/Rhin: explicit lower bounds for nonvanishing logarithmic gaps | the witness-specific reverse correction bound or global positive-cycle exclusion |
| Tao: $\operatorname{Col}_{\min}(N)<f(N)$ for logarithmic-density-almost-all $N$, for every $f\to\infty$ | natural-density replacement, a universal $C_0$, boundedness of every orbit, or reaching $1$ |

**Target Lean 4 Signature.** No theorem carrying any row of the right-hand
column may be added without the missing hypothesis made explicit. Proposed
countermodel declarations should state a concrete map/sequence and the failed
conclusion, rather than merely negate a named open proposition.

**Dependencies.** [SOURCE_AUDIT.md](SOURCE_AUDIT.md), primary sources, and the
existing m6 countermodels.

**Proof obligations.** Preserve Terras's coefficient stopping time conjecture
as open; preserve Korec's strict exponent and natural density, Tao's
logarithmic density, and Simons–de Weger's local-minimum meaning of $m$.

**Gate.** Documentation review against the exact source statement. A citation
is never accepted as a Lean proof or as evidence that a Level 6 field is
inhabited.

## Node 3 — Periodic finitary and affine boundary

**Node ID & Title.** Node 3 — Exact periodic natural-image semantics without
an invented effective rank.

**Mathematical Statement.** For a period-$k$ parity word with odd count $S$
and correction $C$, the candidate residue is determined by
$\Lambda n=C$, $\Lambda=2^k-3^S$. Positive-cycle extraction requires $0<k$,
$0<S$, $0<\Lambda$, natural-image/integrality data, and actual parity
realization. A natural periodic point is finitary automatically.

The fixed-length finite-candidate procedure does not justify a new uniform
closed-form rank $L(k,S)$. Any statement
$$n<2^{L(k,S)}$$
used for finite search must be proved separately with the necessary height
bound. Restricted $m$-cycle results do not provide it for arbitrary cycles.
Universal abstract affine solutions are especially inadmissible: Level 3's
scaled family $2^2n=3n+n$ shows why the correction exclusion must refer to the
same canonical actual-cycle witness.

**Target Lean 4 Signature.** Reuse the existing Level 4 equivalences only with
their explicit `0 < periodicLambda` and `0 < periodicOddCount` assumptions.
New rank statements must include their precise domain: actual periodic point,
parity word, correction witness, positivity, and any required height bound.
Do not assert $\forall k,S,\dots$ merely from fixed-length finiteness.

**Dependencies.** Node 1 cycle arithmetic; Level 4 periodic-state coherence and
natural-image characterization.

**Proof obligations.** Test the all-odd $(k,S,C)=(2,2,5)$ negative candidate,
the $(3,1,1)$ candidate $1/5$, zero with $S=0$, and both representatives of the
trivial accelerated cycle. Keep the logarithmic gap $\Delta$ distinct from the
integer denominator $\Lambda$.

**Gate.** No rational candidate is called an actual Collatz cycle before the
natural-image and parity theorem has been applied. No effective rank appears
without a proof and a stated height/domain contract.

## Node 4 — Level 5 gap and reduction logic

**Node ID & Title.** Node 4 — Separate binary carry, accelerated rigidity,
cycle exclusion, and Lyapunov descent.

**Mathematical Statement.** The valid reductions are projections from
explicitly packaged hypotheses and the deterministic closure. The following
are unavailable as general reduction theorems; in particular, the
Collatz-specific Lyapunov implication remains open rather than refuted:

- old binary `FinitaryCarryObstruction` $\to$
  `DiophantineFinitePrefixRigidity`;
- low accelerated `limsup` $\to$ actual descent without Lyapunov;
- positive-cycle exclusion $\to$ boundedness or reaching one without
  boundedness/descent;
- `liminf`-low $\to$ `limsup`-low without additional control;
- high-tail obstruction $\to$ absence of divergent orbits.

The successor countermodel shows why the second implication fails even with
complete positive-cycle exclusion. A separate alternating example may be used
for the `liminf`/`limsup` distinction, but no false equivalence is acceptable.

**Target Lean 4 Signature (specification, not a claim of prior compilation).**
The existing interfaces have the following shape:

```lean
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2
```

A `RefinedFinitaryCarryObstruction` must explicitly contain the
**accelerated** low-`limsup` statement and positive-cycle exclusion if these
are to be projected. If its definition contains exactly those two Level 6
inputs, the projection theorem is trivial but must still be compiled; if it
contains only old binary carry information, no such projection is valid.

**Dependencies.** Nodes 1–3; bounded-orbit and countermodel components.

**Proof obligations.** Compile each valid projection and a closure using
refined carry + Lyapunov. Document which fields remain hypotheses. Include
countermodels for dropped premises rather than proving vacuous implications.

**Gate.** `grep` finds no assertion deriving accelerated rigidity or Lyapunov
from old binary finitary carry. Every implication used by the Level 6 package
is kernel-checked.

## Node 5 — Level 6 package and conditional Level 7 closure

**Node ID & Title.** Node 5 — Prop-valued open Level 6 fields and deterministic
Level 6 $\to$ Level 7 theorem.

**Mathematical Statement [H/C].** Level 6 is a package of open hypotheses, not
an inhabited theorem. Level 7 is
$$\forall n,\ 1\le n\to\exists m,\ \operatorname{acceleratedOrbit}(n,m)=1.$$
Under Level 6, rigidity and Lyapunov give positive-time strict descent;
well-founded induction gives bounded positive orbits; a bounded deterministic
orbit repeats a value and meets a positive-period point; positive-cycle
exclusion puts that point in $\{1,2\}$; positivity is inherited by all forward
iterates; and $T(2)=1$ gives Level 7.

**Target Lean 4 Signature (specification, not an open-statement proof).**

```lean
structure Level6Hypotheses : Prop where
  rigidity : DiophantineFinitePrefixRigidity
  onlyTrivialCycles : OnlyTrivialPositiveCycles acceleratedStep
  lyapunovDescent : LyapunovDescentHypothesis

def Level7 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

theorem level6_implies_level7 (h : Level6Hypotheses) : Level7
```

The proof may reuse a small verified local copy of
`reachesOne_of_rigidity_and_lyapunov_and_cycles`, or assemble the existing
bounded-orbit lemmas. It must not create an inhabitant of
`Level6Hypotheses`. If a refined carry field replaces the first two fields,
its two projections must be explicit in the proof.

**Dependencies.** Nodes 1 and 4; exact positivity, boundedness, periodicity,
and `acceleratedStep_two` lemmas.

**Proof obligations.**

1. Derive strict descent with $N\ge1$; do not use $N=0$.
2. Apply well-founded descent to every positive $n$, including the base $n=1$.
3. Preserve positivity when invoking cycle exclusion.
4. Convert a repeated value $T^i(n)=T^j(n)$ with $i<j$ into period $j-i>0$.
5. Finish both periodic cases $x=1$ and $x=2$.
6. State Level 7 with $1\le n$, excluding the zero fixed point.

**Gate.** `#print axioms level6_implies_level7` shows only standard axioms.
The type visibly takes `Level6Hypotheses` as an argument. No theorem named
`level6`, `level7`, `collatz`, or similar asserts either proposition without
that argument.

## Node 6 — Verification and documentation integration

**Node ID & Title.** Node 6 — Reproducible kernel and source gates.

**Mathematical Statement.** Correctness includes statement fidelity, not only
kernel acceptance.

**Target Lean 4 Signature.** For every principal declaration, emit its exact
statement in the integration note and `#print axioms` in the source or in the generated audit module. Keep
literature declarations out of the Lean environment unless they are hypotheses.

**Dependencies.** All previous nodes.

**Proof obligations / gate checklist.**

- Direct `lean <file>` succeeds on Lean 4.33.1 with `warningAsError` enabled.
- Only `import Mathlib` or local verified imports occurs.
- No forbidden proof escape or custom axiom occurs.
- All principal axiom reports contain only standard logical axioms.
- Exact build log and integration note accompany the source.
- Finite tests include $n=0,1,3,5,9$ for bit-length dynamics, $L=0$ for
  bounded support, zero periodicity, positive trivial cycle, negative and
  nonintegral affine candidates, and successor no-descent.
- Documentation distinguishes natural/logarithmic/dyadic density,
  `liminf`/`limsup`, binary/accelerated parity, period/odd count/local-minimum
  count, and 2005 `m≤68` versus 2010-v1.44 `m≤75`.
- No open implication is marked [P] or [L] as a result of this module.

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


## Scope and ownership

The Level 5 module owns exact arithmetic support, constructive bounded-orbit
arguments, explicit logical reductions/countermodels, periodic natural-image
semantics, and the conditional Level 6 $\to$ Level 7 package. It does not
formalize the full proofs of Terras, Korec, Lagarias's ergodic theorems,
Steiner, Simons–de Weger, Baker, Rhin, or Tao, and it does not need them to
prove the conditional deterministic closure.

Levels 1–4 remain unchanged. The coordinator owns integration into
`Collatz/Level5_FrontierArchitecture/CollatzFrontierReduction.lean`, full
project builds, tests, Siege, and final documentation. Literature is a supplier
of precise hypotheses and warnings, not of hidden Lean axioms.

## Exact supplier contracts

### From existing Lean sources

- `ConditionalClosure.lean`: rigidity, Lyapunov, positive cycles, bounded
  deterministic orbit, and conditional reaching-one closure.
- `CollatzDiophantineRigidity.lean`: exact cycle identity, logarithmic gap,
  explicit effective-gap and correction-exclusion boundaries, scaled abstract
  counterexample.
- Level 4 `Integration.txt`: binary versus accelerated observables, positive
  finitary restriction, periodic natural-image equivalence with $0<\Lambda$
  and $0<S$.
- m6 `Level4Audit.lean`: successor low-frequency/no-descent countermodel,
  binary/accelerated parity distinction, and affine counterexamples.

### From the literature

Use the exact statements and URLs in [SOURCE_AUDIT.md](SOURCE_AUDIT.md). The
principal references are Terras (1976, with 1979 details), Korec (1994),
Böhm–Sontacchi (1978), Lagarias (1985), Steiner (conference 1977/publication
1978), Simons–de Weger (2005, with separately labelled v1.44 from 2010),
Baker (1968), Rhin (1987), and Tao (arXiv 2019/publication 2022). No numerical
bound beyond those explicitly stated in the source audit is licensed by this
roadmap.
