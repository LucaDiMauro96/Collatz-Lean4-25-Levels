# Direction F — primary-source Baker/Rhin and Tau Ceti audit

## Outcome

Two distinct questions must not be conflated.

1. **A polynomial lower bound for the nonzero two-logarithm form is a
   defensible external mathematical input.** Matveev's theorem has exactly the
   exponential-in-`log B` shape which becomes a polynomial bound in `B`.
   Rhin's specialized result gives a much better exponent in the actual
   `m`-cycle application of Simons–de Weger. Neither theorem is proved by the
   present Mathlib-only component.
2. **That lower bound, the Level 6 correction bound, and finite small-`k`
   exclusion do not imply `OnlyTrivialPositiveCycles` as written.** The missing
   ingredient is a reverse comparison for the *same actual cycle witness*.
   There are abstract Diophantine data satisfying all the displayed scalar
   hypotheses and a polynomial lower bound on an arbitrary tail. These data are
   not Collatz cycles and do not refute Collatz.

The compiled artifact is `BakerRhinInterfaceAudit.lean`; its clean log is
`BakerRhinInterfaceAudit.log`. The minimal repaired comparison is made
syntactically explicit by `SharpCorrectionComparison`.

## 1. Exact literature statements and provenance

### 1.1 Matveev: primary statement

E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers. II*, Izvestiya: Mathematics **64**:6
(2000), 1217–1269, DOI
[`10.1070/IM2000v064n06ABEH000314`](https://doi.org/10.1070/IM2000v064n06ABEH000314).
The author-hosted MathNet PDF was read at §§1–2, especially Corollary 2.3:

- `K` is a degree-`D` algebraic number field embedded in `ℂ`, with `κ=1` if
  `K⊆ℝ`, otherwise `κ=2`;
- the `α_j` are nonzero, with fixed nonzero logarithms and integer coefficients
  `b_j`;
- the form `Λ` is **nonzero**;
- `A_j ≥ max{D h(α_j), |log α_j|, 0.16}` (condition (2.4));
- `B=max{1,max_j |b_j| A_j/A_n}`, and the statement explicitly permits replacing
  it by `B*=max_j |b_j|`.

Then
\[
\log|\Lambda|> -C_1(n)D^2(A_1\cdots A_n)\log(eD)\log(eB).
\]
The original PDF is
<https://www.mathnet.ru/links/4bde8bfc80fd317f1c61b18908bb34d1/im314_eng.pdf>,
SHA-256
`e395e4698837950b683362558441e1e75298ad28cb0cc8cf260a556c93093574`.
The nonvanishing and `0.16` admissibility hypotheses are essential; a numerical
bound near zero is not a proof of nonvanishing.

### 1.2 The `8·10^8` specialization is a Tau Ceti calculation, not a number
### independently recomputed here

At commit
[`784cd2cc8ac9536e166532a3edf15cba0e5e7fff`](https://github.com/TauCetiProject/TauCetiRoadmap/tree/784cd2cc8ac9536e166532a3edf15cba0e5e7fff),
the roadmap
[`EffectiveDiophantineMethods`](https://github.com/TauCetiProject/TauCetiRoadmap/blob/784cd2cc8ac9536e166532a3edf15cba0e5e7fff/TauCetiRoadmap/EffectiveDiophantineMethods/README.md),
§§2.2–2.3, specializes Matveev to `α=(2,3)`, `D=1`, real logarithms and an
admissible rational constant `c=8·10^8`. Its Check states, for every nonzero
integer pair `(b_1,b_2)`,
\[
|b_1\log2+b_2\log3|>
 \exp\!\left(-8\cdot10^8(1+\log\max(|b_1|,|b_2|))\right).
\]
The same section retains `Λ≠0` explicitly. The roadmap's `c=8·10^8` is an
outward upper bound for its exact Matveev constant datum; it is not attributed
here directly to Baker or presented as a constant recalculated from Matveev by
this audit.

For `B>0`, elementary algebra gives
\[
\exp(-A(1+\log B))=\frac{\exp(-A)}{B^A}.
\]
Consequently, on `1≤S≤k`, `B=max(k,S)=k`, and `3^S<2^k` supplies both `Δ>0`
and `Δ≠0`. Thus the displayed external input yields the requested tail with
\[
\boxed{c=\exp(-8\cdot10^8),\qquad \kappa=8\cdot10^8.}
\]
The exact exponential is positive even though a floating-point evaluation
underflows. Any `K0≥12` may be chosen. This supplies only the tail, not finite
actual-orbit exclusion through `K0`.

Lean declarations:
`exp_neg_mul_one_add_log`, `effectiveTail_of_exponential`, and
`effectiveTail_of_matveev_eight_eight`. The latter takes the literature-shaped
proposition as an argument; it does not inhabit it.

### 1.3 Rhin through the primary Simons–de Weger application

Georges Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, in
*Séminaire de Théorie des Nombres, Paris 1985–86*, Progress in Mathematics 71
(1987), 155–164, DOI
[`10.1007/978-1-4757-4267-1_11`](https://doi.org/10.1007/978-1-4757-4267-1_11).
The Springer URL redirected to its authorization endpoint; the original chapter
text is therefore **not claimed to have been read**. Its bibliography was
checked, and its exact application was read in the primary Simons–de Weger
author manuscript.

John L. Simons and Benne M. M. de Weger,
*Theoretical and computational bounds for `m`-cycles of the `3n+1` problem*,
version 1.44 (31 August 2010),
[author PDF](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf),
SHA-256
`974d861520e524c550e719fde5ebf5cb73234ed9fc4f5002befeee88256e99dd`.
In its notation `K` is the odd count and `K+L` the accelerated period, so the
translation here is `(S,k)=(K,K+L)`. Section 5, Lemma 12 states
\[
\Delta>\exp\!\bigl(-13.3(0.46057+\log S)\bigr)
 = aS^{-13.3},\qquad a=\exp(-13.3\cdot0.46057).
\]
The proof applies Rhin's Proposition at p. 160 with
`u_0=0`, `H=u_1=K+L=k`, `u_2=-K=-S`, **together with Lemma 8**.
Lemma 8 uses the actual nontrivial `m`-cycle context and its verified lower
bound on the cycle minimum; among other inequalities it gives
\[
(\log3/\log2)S<k<1.000001(\log3/\log2)S.
\]
This is not a universal assertion about arbitrary abstract `(n,k,S,C)` data.
The published 2005 and updated 2010 exclusion bounds must also not be confused;
no global cycle exclusion is inferred here.

For any odd-count input `Δ>aS^{-κ}`, the sign condition `3^S<2^k` gives
\[
\frac{k}{S}>\delta:=\frac{\log3}{\log2},
\]
and hence the safe `k`-normalization
\[
\Delta>a\delta^\kappa k^{-\kappa}.
\]
This is exactly `effectiveTail_of_oddCount` in the Lean component. The proof is
in `renormalize_oddCount`, which assumes the needed lower ratio `rS≤k`
explicitly. An upper ratio alone would not justify this conversion.

The identity checked by `rhin_normalizing_constant` is
\[
\exp(-13.3\cdot0.46057)
  \left(\exp(0.46057)\right)^{13.3}=1.
\]
It is only an exponential algebra identity. Since
`exp(0.46057) ≠ log 3 / log 2`, it does **not** justify replacing the constant
`aδ^13.3` by `1`. Numerically the latter is approximately `0.9998769586`, but
no rounded numerical equality is used in Lean.

### 1.4 Baker attribution boundary

Alan Baker, *Linear forms in the logarithms of algebraic numbers (IV)*,
Mathematika **15** (1968), 204–216, DOI
[`10.1112/S0025579300002588`](https://doi.org/10.1112/S0025579300002588),
is the historical reference used by Steiner and listed by Simons–de Weger. The
Wiley full text was not read in this audit. No numerical constant above is
attributed to that unread paper. The explicit form verified here comes from
Matveev's primary statement and the cited Tau Ceti calculation; the specialized
`13.3` application comes from Simons–de Weger's primary use of Rhin.

## 2. Tau Ceti roadmap audit

The repository-level
[`README.md`](https://github.com/TauCetiProject/TauCetiRoadmap/blob/784cd2cc8ac9536e166532a3edf15cba0e5e7fff/README.md)
says that each Markdown roadmap is the definitive specification, while Lean
prototypes are aids. Its writing rules require explicit `*Needs:*` inputs and
true, meaningful Checks. It also warns that an unstated mathematical condition
must not be hidden behind an empty `Prop` placeholder.

The related
[`DiophantineApproximationAndTranscendence`](https://github.com/TauCetiProject/TauCetiRoadmap/blob/784cd2cc8ac9536e166532a3edf15cba0e5e7fff/TauCetiRoadmap/DiophantineApproximationAndTranscendence/README.md)
roadmap, §3.6, states Baker's general effective lower bound and Matveev's
explicit theorem with heights, nonzero logarithms, `A_j` floors, and `B*`. It
distinguishes roadmap targets from declarations already at the pins.

Consequences for Level 7:

- A roadmap or literature citation is not a Lean proof under the required sole
  `import Mathlib`.
- Tau Ceti modules cannot be imported into this component.
- The Matveev/Rhin proposition must remain an explicit external hypothesis
  until an independent Mathlib proof is developed.
- The separate correction comparison must be a visible need, not absorbed into
  the name `Baker` or into a vacuous structure field.

Download provenance for the pinned public files:

| file | SHA-256 |
|---|---|
| repository `README.md` | `243641ea21dde884351df675c20acfa0dcbeaa0bbedb3babe3f4f1f4ae4e0cc2` |
| `DiophantineApproximationAndTranscendence/README.md` | `3ab754f7691ccdadc22aecc3caa8056eb9bbcc8b2d2768f0bfbc48903936dbf0` |
| `EffectiveDiophantineMethods/README.md` | `f9ac5b0c9bc8d93c3f8b5a553fb7caf70c702e361b0cd0d5a7435efd81d7445e` |

## 3. Fatal gap in the proposed unified cycle exclusion

Write `L=c/k^κ`. Level 3/6 supplies, for an actual closed orbit,
`0<Δ<C/(n3^S)`. A polynomial lower bound supplies `L≤Δ`. Even after inserting
an upper envelope `U`, the only conclusion is
\[
L\le\Delta<U.
\]
There is no contradiction unless one separately proves `U≤L` (when `Δ<U`) or
`U<L` (when only `Δ≤U` is available). Finite exclusion for `k≤K0` says nothing
about a witness with `k>K0`.

For a self-contained derivation of the sharp strict linear envelope, put
`A=2^k`, `B=3^S`, and `E=2^(k-S)`. From `n(A-B)=C` and `C+A≤BE` one obtains
\[
(n+1)(A-B)\le B(E-1).
\]
Since `A>B`, the quantity `x=(A-B)/B` is positive and
\[
0<x\le\frac{E-1}{n+1}\le\frac{E-1}{4}
\]
when `n≥3`. Finally `Δ=log(A/B)=log(1+x)<x`, so
\[
U(k,S)=\frac{2^{k-S}-1}{4},\qquad \Delta<U(k,S).
\]
Direction A independently checks the same estimate in Lean. Accordingly, the
minimal sufficient additional input for that route is exactly
```lean
∀ actual_nontrivial_cycle_witness n k S C,
  K0 < k → ((2 : ℝ) ^ (k - S) - 1) / 4 ≤ c / (k : ℝ) ^ κ
```
for the *same* witness. This is `SharpCorrectionComparison` after packaging the
actual-cycle predicate. It is sufficient, not a theorem derived from Rhin,
Matveev, Level 6, or the finite kernel.

### Exact abstract obstruction

For every `t≥3`, put
\[
(n,k,S,C)=(3,2t,t,3(4^t-3^t)).
\]
Then `3^S<2^k`, `n(2^k-3^S)=C`, and
`C+2^k≤3^S2^{k-S}`. At `t=3`, the correction check is `175≤216`.
Moreover
\[
\Delta=2t\log2-t\log3=t\log(4/3)>t/5.
\]
For any real `c>0`, `κ>0`, and cutoff `K0`, choose an integer
`t>max(3,K0/2,5c)`. Then `2t>K0`, `(2t)^κ≥1`, and
\[
\frac{c}{(2t)^κ}\le c<\frac t5<\Delta.
\]
Thus arbitrary finite exclusion plus the requested lower-bound tail cannot
create an asymptotic contradiction on this abstract interface. The upper
envelope `(2^t-1)/4` is exponentially large in this family, so it does not
supply the missing comparison either.

This is a countermodel to the **proposed inference from scalar Diophantine
data**, not an actual Collatz cycle and not a counterexample to
`OnlyTrivialPositiveCycles`. Additional actual-orbit/parity realization,
stronger correction information on realizable cycles, or a separate residual
exclusion is indispensable.

`audit_arithmetic.py` independently checks the exact integer hypotheses for
all `3≤t≤100`; its floating logarithms are sanity checks only. The general
tail argument above is exact algebra. Direction E's Lean component separately
checks the same family and its natural-exponent Baker tail; that independent
artifact was read but is not imported here.

### Honest interface repair

One of the following must be done:

1. strengthen the first open principle with `SharpCorrectionComparison` (and
   retain genuine finite actual-orbit exclusion), or
2. keep `OnlyTrivialPositiveCycles`/residual large-`k` exclusion as a separate
   explicit open field, or
3. prove additional actual-cycle structure that implies the same-witness
   comparison.

The unmodified two-principle statement must not claim that the Baker field
yields `OnlyTrivialPositiveCycles`. This says nothing about whether the second
carry principle independently implies Level 8; that is a separate reduction.

## 4. Component boundaries and verification

`BakerRhinInterfaceAudit.lean` contains only `import Mathlib` and sets
`warningAsError`. It proves:

- `logGap_pos_of_pow`: `3^S<2^k` gives a positive, hence nonzero, real gap;
- `exp_neg_mul_one_add_log`: exact exponential/rpow conversion;
- `renormalize_oddCount`: exact `S`-to-`k` normalization under `rS≤k`;
- `effectiveTail_of_exponential`: a literature-shaped input implies the
  requested tail, with no finite exclusion attached;
- `effectiveTail_of_matveev_eight_eight`: the `A=800000000` specialization,
  still explicitly conditional on its input;
- `effectiveTail_of_oddCount`: the safe Rhin-style normalization;
- `rhin_normalizing_constant`: the exact exponential identity, with no false
  identification of `exp(0.46057)` and `log 3 / log 2`;
- `no_gap_of_sameWitnessComparison`: the conditional contradiction once the
  extra comparison is supplied.

`ExponentialTwoLogBound` and `OddCountPolynomialBound` are proposition
definitions used only as arguments. They are not asserted or inhabited.
`SameWitnessComparison` and `SharpCorrectionComparison` expose the missing
interface. No actual orbit definition or actual-cycle exclusion is claimed.

From `.ultramath/smxxkpnol/m1/`:

```bash
lake env lean -DwarningAsError=true BakerRhinInterfaceAudit.lean \
  > BakerRhinInterfaceAudit.log 2>&1
python3 audit_arithmetic.py > audit_arithmetic.log 2>&1
```

Both commands exit `0`. All eight `#print axioms` reports in the Lean log list
only `propext`, `Classical.choice`, and `Quot.sound`. The source has no
`sorry`, `admit`, `native_decide`, `opaque`, or custom axiom. No project source
or Levels 1–6 were modified.
