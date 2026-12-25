# Literature audit for the Level 5 Collatz frontier module

## Scope and status labels

This audit is documentation, not a Lean formalization of the cited papers.

- **[L]** means proved in the cited mathematical literature, not in this project.
- **[P]** means proved in the existing Lean sources inspected here.
- **[C]** means a Lean implication with all hypotheses visible.
- **[H]** means an open hypothesis or a proposed interface, not a theorem.
- **[X]** marks a counterexample or an invalid strengthening.

The accelerated map throughout this audit is
$$T(n)=\begin{cases}n/2,&n\text{ even},\\(3n+1)/2,&n\text{ odd},\end{cases}$$
and $T^k$ has $T^0(n)=n$. This is the Terras/shortcut map, not the
unaccelerated map $\operatorname{Col}$ and not the odd-only Syracuse map.

For $A\subseteq\mathbb N_{>0}$, natural density (when it exists) is
$$d(A)=\lim_{x\to\infty}\frac{\#\{n\le x:n\in A\}}{x},$$
whereas logarithmic density is
$$d_{\log}(A)=\lim_{x\to\infty}
\frac{\sum_{n\le x,\ n\in A}1/n}{\sum_{n\le x}1/n}.$$
“Almost all” always refers to the density named in the statement; lower
logarithmic density replaces the limit by $\liminf$.

## 1. Terras: stopping time, coefficient stopping time, and density

### Verified literature statement [L]

Riho Terras, *A stopping time problem on the positive integers*, Acta
Arithmetica **30** (1976), 241–252,
[DOI](https://doi.org/10.4064/aa-30-3-241-252),
[EUDML record](https://eudml.org/doc/205476).

The stopping time $\sigma(n)$ is the first positive time $k$ at which
$T^k(n)<n$ (and is infinite if no such time exists). Terras's density theorem,
also obtained independently by Everett, says that the positive integers with
finite stopping time have natural density one. Terras's 1979 paper *On the
existence of a density*, Acta Arithmetica **35**, 101–102,
[DOI](https://doi.org/10.4064/aa-35-1-101-102),
[EUDML record](https://eudml.org/doc/205619), supplies further details.
Lagarias's annotated bibliography, entries 164–165, records Möller's criticism,
Lagarias's assessment that the proofs seem essentially correct, and the 1979
additional details:
[arXiv:math/0309224v13](https://arxiv.org/pdf/math/0309224v13).

The coefficient stopping time is different. If
$$T^k(n)=\alpha_k(n)n+\beta_k(n),\qquad
\alpha_k(n)=\frac{3^{S_k(n)}}{2^k},$$
where $S_k(n)$ counts odd terms before time $k$, then $\kappa(n)$ is the first
$k\ge1$ with $\alpha_k(n)<1$. Since $\beta_k(n)\ge0$, one has
$\kappa(n)\le\sigma(n)$. Equality for every $n\ge2$ is the **Coefficient
Stopping Time Conjecture**, not a proved theorem. See Lagarias's discussion
[“What is the relation between the coefficient stopping time and the stopping
time?”](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node5.html)
and entry 164 of the annotated bibliography.

### Consequence for the Lean architecture

- **[X]** $\alpha_k(n)<1$ alone does not prove $T^k(n)<n$; the additive
  correction cannot be discarded.
- **[X]** Natural density one does not give descent for any prescribed
  exceptional integer, does not iterate descent along an arbitrary orbit, and
  does not imply boundedness or convergence to $1$.
- **[H]** The implication from a low accelerated-parity upper Cesàro frequency
  to actual positive-time descent remains a separate Lyapunov input.

### Existing Lean boundary [P]

`CollatzDeltaErgodic.terras_density` is explicitly a **finite-prefix** theorem.
For
$$B_N=\{2\le n<2^N:\forall k\le N,\ n\le T^k(n)\},$$
it proves $|B_N|/(2^N-2)\to0$. It is not stated as the literal natural-density
predicate from Terras's paper, and it makes no pointwise descent claim.
Deriving the literal natural-density formulation is a separate counting
packaging step, not a Lyapunov bridge.

## 2. Korec: exact exponent, density, and horizon

### Verified primary statement [L]

Ivan Korec, *A density estimate for the $3x+1$ problem*, Mathematica Slovaca
**44**(1) (1994), 85–89,
[primary PDF](https://dml.cz/bitstream/handle/10338.dmlcz/133225/MathSlov_44-1994-1_8.pdf),
[persistent record](https://dml.cz/dmlcz/133225).

Theorem 1 states that for every real
$$c>\log_4 3=\frac{\log3}{\log4}=0.79248125\ldots,$$
the set
$$M_c=\{y\in\mathbb N:\exists n,\ T^n(y)<y^c\}$$
has asymptotic (natural) density $1$. The paper notes that the witness $n$ can
be bounded by $\log_2 y$, but **cannot be bounded independently of $y$**.
The endpoint $c=\log_4 3$ is not asserted.

The quantity $\log_4 3$ is a sublinear descent exponent. It is not the
accelerated odd-frequency threshold $\log2/\log3$ used by the Level 4
rigidity interface.

### Existing Lean boundary [P]

`CollatzSublinearEntropy.boxAsDyadicFamily_korec` proves an asymptotic dyadic
statement for the finite-horizon family
$$\exists m\in[1,k],\quad T^m(n)<n^\theta,$$
for $\theta>\log3/(2\log2)$. `boxAsDyadic_korec` proves the corresponding
fixed existential predicate in `BoxAsDyadic` semantics. These are dyadic-box
formulations, not syntactically Korec's natural-density theorem; identifying
them with that formulation requires a separate counting bridge. Neither theorem
asserts descent at every positive integer or a uniform time independent of the
starting value.

## 3. Böhm–Sontacchi: finite candidates are not automatic cycles

### Verified literature statement [L]

Corrado Böhm and Giovanna Sontacchi, *On the existence of cycles of given
length in integer sequences like $x_{n+1}=x_n/2$ if $x_n$ even, and
$x_{n+1}=3x_n+1$ otherwise*, Atti Accad. Naz. Lincei, series 8, **64**(3)
(1978), 260–264,
[EUDML](https://eudml.org/doc/290184),
[Mathdoc record and abstract](https://geodesic.mathdoc.fr/item/RLINA_1978_8_64_3_a1/).

For a two-branch affine rational recursion controlled by a recursive predicate,
a prescribed length-$k$ predicate word leaves one affine fixed-point equation.
When its composed multiplier is not $1$ (as for every positive-length
accelerated Collatz word), this gives a unique rational candidate; degenerate
identity compositions require a separate case. Thus the accelerated Collatz
words of each fixed length produce finitely many rational candidates to test
for actual predicate realization. Lagarias's annotated bibliography, entry 26,
gives the same finite-candidate account and the rational-cycle formula.

For the accelerated map, the exact prefix identity used in the Lean module is
$$2^kT^k(n)=3^Sn+C,$$
where $S$ is the number of odd steps and $C_0=0$, with $C_{i+1}=3C_i+2^i$ at
an odd step and $C_{i+1}=C_i$ at an even step. A closed orbit therefore gives
$$\Lambda n=C,\qquad \Lambda=2^k-3^S,\qquad n=C/\Lambda,$$
when $\Lambda\ne0$. For a positive nontrivial natural cycle one needs in
particular $k>0$, $S>0$, $C>0$, $\Lambda>0$, integrality/natural-image
membership, and realization of the prescribed parities.

### Kernel-checked counterexamples [P/X]

The existing Level 4 audit gives:

- $k=2$, all-odd word: $S=2$, $C=5$, $\Lambda=-5$, candidate $n=-1$;
  positive $S$ alone does not give a positive cycle.
- $k=3$, one odd step at time zero: $S=1$, $C=1$, $\Lambda=5$, candidate
  $n=1/5$; positive $\Lambda$ and $C$ do not give integrality.
- Zero is periodic with $S=0$, so positive finitary quantification cannot be
  dropped.

The Level 3 theorem `cycleEquation_scaled` also exhibits an abstract solution
$2^2n=3n+n$ for every $n$. Affine equation membership without the canonical
actual-cycle/parity data therefore cannot support universal cycle exclusion.

The current Level 4 equivalence does **not** commit the converse error: under
explicit $0<\Lambda$ and $0<S$, it proves that positive natural-image
membership of its coherent periodic state is equivalent to an actual positive
accelerated cycle with the prescribed parity word. That theorem's coherence,
integrality, and parity-realization arguments are part of its hypotheses/proof,
not a consequence of rational quotient membership alone.

## 4. Lagarias: $2$-adic dynamics and its measure-zero boundary

### Verified primary statements [L]

J. C. Lagarias, *The $3x+1$ problem and its generalizations*, American
Mathematical Monthly **92**(1) (1985), 3–23,
[DOI](https://doi.org/10.1080/00029890.1985.11971528),
[author's online text](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/paper.html).

In §2.8, Theorem K says that $T$ on $\mathbb Z_2$ is measure-preserving and
strongly mixing, hence ergodic; Lagarias identifies it as a special case of a
Matthews–Watts result. Theorem L says that the parity-encoding map $Q_\infty$
on $\mathbb Z_2$ is continuous, one-to-one, onto, and measure-preserving.
See [§2.8](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node10.html).

Lagarias immediately warns that the integers have $2$-adic measure zero, so
Theorem K implies nothing about their behavior. The map $Q_\infty$ encodes the
**accelerated-orbit parity vector**. It is not the ordinary binary digit map
$n\mapsto(\mathrm{Nat.testBit}\ n\ j)_{j\ge0}$.

### Existing Lean boundary [P/X]

The Level 4 `binaryBits` stream on a coherent natural image is proved to equal
ordinary `Nat.testBit`; its finitary Cesàro frequency and `liminf` are zero.
The m6 audit proves `binary_digits_are_not_accelerated_parityVector`: already
at $n=1$, accelerated parity at time $2$ is `true` while `Nat.testBit 1 2` is
`false`.

Therefore:

- **[X]** $2$-adic ergodic typicality does not transfer to every natural.
- **[X]** Zero ordinary binary frequency does not prove low accelerated-orbit
  odd `limsup`, finite-prefix rigidity, Lyapunov descent, or boundedness.
- **[X]** The old binary `FinitaryCarryObstruction` must not be cited as a
  proof of accelerated `DiophantineFinitePrefixRigidity`.

## 5. Steiner and Simons–de Weger: restricted cycle classes

### Steiner [L]

Ray P. Steiner, *A Theorem on the Syracuse Problem*, Proceedings of the 7th
Manitoba Conference on Numerical Mathematics and Computing (1977), Congressus
Numerantium **XX** (1978), 553–559.

The result concerns a **circuit**: one increasing run of odd numbers followed
by one decreasing run of even numbers. The only positive circuit that is a
cycle is $\{1,2\}$. Equivalently, the positive integer solutions of
$$(2^{k+\ell}-3^k)h=2^\ell-1$$
are only $(k,\ell,h)=(1,1,1)$. The proof uses continued fractions and Baker's
method of linear forms in logarithms. These statements are recorded in
[Lagarias's annotated bibliography, entry 158](https://arxiv.org/pdf/math/0309224v13)
and as [Theorem J in his survey](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node8.html#theorem_J),
and in the historical account in Simons–de Weger (links below).

**[X] Terminology warning.** Steiner's “1-cycle” (one local minimum/one odd
run) is not the Lean predicate `cycleOdds n k = 1`. The existing Lean theorem
`single_odd_cycle_values` classifies closed orbits with exactly one odd step;
that is a different, elementary restriction.

### Simons–de Weger [L]

John L. Simons and Benne M. M. de Weger, *Theoretical and computational bounds
for $m$-cycles of the $3n+1$ problem*, Acta Arithmetica **117**(1) (2005),
51–70, [DOI](https://doi.org/10.4064/aa117-1-3),
[EUDML](https://eudml.org/doc/278746),
[author's journal-version PDF](https://deweger.net/papers/%5B35%5DSidW-3n%2B1-ActaArith%5B2005%5D.pdf).

Here an $m$-cycle is a periodic orbit with $m$ local minima, equivalently $m$
odd-increasing/even-decreasing blocks. The **published 2005 version** excludes
nontrivial $m$-cycles for $1\le m\le68$. It does not exclude arbitrary cycles,
arbitrary periods, or arbitrary odd counts.

The later author manuscript
[version 1.44, 31 August 2010](https://deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf)
states the stronger bound $1\le m\le75$ and explicitly identifies version 1.3
as the 2005 journal article. The bounds $68$ and $75$ must therefore not be
attached indiscriminately to the same citation.

Their method combines chain equations, continued fractions for
$\delta=\log3/\log2$, computational Diophantine approximation, and explicit
linear-form estimates. The numerical exclusions also use a verified lower
bound $X_0$ on the least cycle element current in the manuscript. They do not
supply a universal effective rank $L(k,S)$ for arbitrary natural cycles, nor a
bound $n<2^{L(k,S)}$ without the required height/computational input.

## 6. Baker and Rhin: what the linear-form estimate supplies

Alan Baker, *Linear forms in the logarithms of algebraic numbers (IV)*,
Mathematika **15** (1968), 204–216,
[DOI](https://doi.org/10.1112/S0025579300002588), is the reference used by
Steiner's method for effective lower bounds on nonvanishing linear forms in
logarithms.

Georges Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, in
*Séminaire de Théorie des Nombres, Paris 1985–86*, Progress in Mathematics 71,
Birkhäuser (1987), 155–164,
[DOI](https://doi.org/10.1007/978-1-4757-4267-1_11), supplies the specialized
bound used by Simons–de Weger.

In version 1.44, §5, Simons–de Weger apply Rhin's proposition at p. 160 with
$u_0=0$, $H=u_1=K+L$, $u_2=-K$ and derive, for
$$\Delta=(K+L)\log2-K\log3,$$
the estimate
$$\Delta>\exp\!\bigl(-13.3(0.46057+\log K)\bigr).$$
Here $K$ is the total number of odd numbers in the $m$-cycle and $L$ the total
number of even numbers. Their $\Delta$ is a logarithmic gap, not the integer
periodic denominator $\Lambda=2^k-3^S$.

### Existing Lean boundary [H/C]

Level 3 does **not** instantiate numerical Baker/Rhin constants. Its
`BakerEffectiveGapHypothesis A D` is the explicit assumption
$$0<A\ \land\ \forall k,S,\ 0<k\to2^k\ne3^S\to
\frac{A}{(\max(k,S)+1)^D}\le|k\log2-S\log3|.$$
The strict cycle-equation upper bound then yields an inequality. A separate
witness-specific `NontrivialCycleExclusionBound` reverses that inequality for
the same canonical periodic witness. Only the conjunction gives
`no_nontrivial_cycle_of_diophantine_gap` [C].

Thus a linear-form lower bound is one side of the argument. It does not by
itself prove the correction-exclusion bound, `OnlyTrivialPositiveCycles`, or a
uniform rank for all $(k,S)$. The Lean theorem
`baker_incompatible_with_universal_nontrivial_exclusion` proves that lifting
the exclusion bound to arbitrary abstract integer solutions, including scaled
spurious solutions, is inconsistent with the effective-gap hypothesis.

## 7. Tao 2019/2022: almost bounded minima, not Collatz convergence

### Verified primary statement [L]

Terence Tao, *Almost all orbits of the Collatz map attain almost bounded
values*, arXiv:1909.03562 (2019), published in Forum of Mathematics, Pi **10**
(2022), e12, 1–56,
[DOI](https://doi.org/10.1017/fmp.2022.8),
[arXiv record](https://arxiv.org/abs/1909.03562),
[published PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1008CC2DF91AF87F66D190C5E01C907F/S2050508622000087a.pdf/div-class-title-almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values-div.pdf).

Published Theorem 1.3 states: if $f:\mathbb N_{>0}\to\mathbb R$ tends to
$+\infty$, then
$$\operatorname{Col}_{\min}(N)<f(N)$$
for almost all $N$ in the sense of **logarithmic density**. Here
$\operatorname{Col}_{\min}(N)=\inf_{j\ge0}\operatorname{Col}^j(N)$ for the
unaccelerated Collatz map. Passing to the accelerated map preserves the orbit
minimum, although it omits each unaccelerated odd image $3n+1$; every omitted
value is larger than its current predecessor, which remains in the accelerated
orbit. This identification is a separate elementary bridge if formalized.

Tao also formulates an equivalent statement: for every $\delta>0$ there is a
$C_\delta$ such that $\operatorname{Col}_{\min}(N)\le C_\delta$ on a set of
lower logarithmic density at least $1-\delta$. The constant depends on
$\delta$; the theorem does not provide one absolute $C_0$.

### Boundaries

- **[X]** Logarithmic density must not be replaced by natural density.
- **[X]** The theorem does not say that every orbit is bounded, that every
  orbit descends below its initial value, or that every orbit reaches $1$.
- **[X]** It does not discharge `DiophantineFinitePrefixRigidity`,
  `LyapunovDescentHypothesis`, or `OnlyTrivialPositiveCycles` in Level 6.
- **[X]** A density-zero exceptional set need not be empty or finite, and
  density-one conclusions on successive scales cannot simply be concatenated:
  later iterates can land in the next exceptional set. Tao emphasizes this
  obstruction in the introduction.

## 8. Source verification provenance

The following sources were read directly in full text or the relevant complete
sections: Korec's primary PDF (Theorem 1 and the horizon remark); Simons–de
Weger v1.44 (abstract, §§1, 3, 5–6 and references); Tao's 2022 arXiv v5 PDF
(Theorem 1.3, Remarks 1.2/1.4 and references, with the journal metadata checked
separately); Lagarias's author HTML §§2.5 and
2.8; Lagarias's annotated bibliography v13 entries 26, 158, 164–165 and the
Möller discussion; the Mathdoc abstract and EUDML metadata for Böhm–Sontacchi;
publisher/search metadata and DOI records for Baker and Rhin. Crossref records
were also checked for Baker, Rhin, Simons–de Weger, and Tao; they confirm the
DOIs, titles, authors, years, volumes, and page/article ranges printed above.

Access limitations, stated to avoid overstating verification:

- The 1976 Terras publisher landing page and bibliographic record were read,
  but its PDF download presented a CAPTCHA/automated-access refusal. The exact
  stopping-time and density statements above were cross-checked against
  Korec's primary paper, Tao's published introduction, and Lagarias's primary
  survey and annotated bibliography; the 1976 scan itself was not read here.
- Steiner's original conference scan was not located at a stable official URL.
  Its exact circuit statement and exponential equation were checked in
  Lagarias's annotated bibliography and his survey, and against Simons–de
  Weger's later primary historical account.
- The full Böhm–Sontacchi scan was not fetched because the linked BDIM HTTPS
  endpoint had a certificate hostname mismatch. The original abstract and
  metadata were read at Mathdoc/EUDML; the formula and finite-candidate account
  were checked in Lagarias and independently against the exact prefix identity.
- Rhin's original chapter was verified bibliographically through its Springer
  DOI page. The numerical estimate quoted here was read in Simons–de Weger's
  primary application, not transcribed from an unread Rhin page image.
- The TU/e research portal presented a Cloudflare human check and was not
  retried. The Simons–de Weger author's own PDFs and EUDML record were used
  instead.
- Wiley's Baker article page likewise presented a Cloudflare human check and
  was not retried; its DOI and journal metadata were cross-checked against the
  publisher search excerpt and Simons–de Weger's reference list. Springer's
  Rhin chapter URL redirected to its authorization endpoint, so no full Rhin
  text is claimed to have been read.
