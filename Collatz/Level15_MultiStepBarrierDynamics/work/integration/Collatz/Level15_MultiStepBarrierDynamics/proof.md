# Proof and scope notes

Write $I(n)$ for `bitIslands n`, $p(n)$ for `Nat.popCount n`, $s(n)$ for
`Nat.size n`, and

$$P(n)=s(n)+p(n)+I(n).$$

The accelerated map is $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd
$n$. Orbit index zero is the starting point. Every equality below is in
`Nat` unless `Int` is explicitly mentioned.

## 1. Binary recurrences and even steps

The declarations `popCount_bit` and `xor_shiftRight_one_bit` prove the
little-endian recurrence

$$I(\operatorname{Nat.bit}\ b\ n)=\operatorname{bne}(b,n.\mathrm{bodd}).\mathrm{toNat}+I(n).$$

In particular,

$$p(2m)=p(m),\qquad I(2m)=m.\mathrm{bodd}.\mathrm{toNat}+I(m).$$

For $m\ne0$, $s(2m)=s(m)+1$. Since `Nat.mod_two_of_bodd` identifies the low
bit with $m\bmod2$, this proves

$$P(m)+1+(m\bmod2)=P(2m).$$

`barrierPotential_div_two` rewrites a positive even input as $n=2m$.
`bitIslands_div_two` needs no positivity premise. If $n\bmod4=0$, the quotient
is even and the drop is one; if $n\bmod4=2$, it is odd and the drop is two.
The nonzeroness premise is necessary: `unguarded_even_potential_formula_refuted`
checks the failure at zero. The requested island invariance and exact drop-one
law fail at $n=2$, and again at $n=6$ in the positive range.

For $e\ge1$ and $m\ne0$, induction on the number of appended zero bits gives

$$P(m)+e+(m\bmod2)=P(m2^e).$$

Every intermediate quotient except the last is even, so only the last low bit
survives. `barrierPotential_div_two_pow` is the divisibility form with a
nonzero quotient. `barrierPotential_div_two_pow_uncorrected_iff` proves that
omitting the parity correction is equivalent to an even final quotient.
At $n=2,e=1$, divisibility holds but $P(1)+1=4\ne5=P(2)$, refuting the
literal unadjusted law.

A popcount-only correction for arbitrary non-divisibility is also refuted by
`not_barrierPotential_div_two_pow_popCount_only_correction`. A general
cross-cut one-run-merge formula has numerical support but is deliberately not
claimed as a Lean theorem in this release.

## 2. Odd-run collapse

For $m>0$, natural subtraction satisfies

$$2^{r+1}m-1=2(2^rm-1)+1.$$

Appending a low one-bit increments size and popcount. For islands it creates
one transition when the old low bit is zero and none when it is one.
Starting at $m-1$ with odd $m$, the first appended one therefore creates one
island and all subsequent ones merely extend that run. Induction proves, for
$r\ge1$ and odd $m$,

$$I(2^rm-1)=I(m-1)+1,$$

together with

$$p(2^rm-1)=p(m-1)+r,\qquad s(2^rm-1)=s(m-1)+r.$$

Consequently `barrierPotential_odd_run` gives

$$P(2^rm-1)=P(m-1)+2r+1.$$

The Mersenne case $m=1$ is included and gives $I(2^r-1)=1$. Thus the requested
`+2` equation is false at every admissible pair, not only at the six checked
numerical examples.

## 3. Exact block dynamics and potential

For the orbit identity, oddness of $m$ is unnecessary. The one-step auxiliary
equation is

$$T(2^{r+1}m-1)=2^r(3m)-1.$$

Iterating it $r$ times yields

$$T^r(2^rm-1)=3^rm-1.$$

At $m=0$, both displayed endpoints truncate to zero and $T(0)=0$, so the formula
still holds. Separately, induction gives $T^e(2^eq)=q$. If
$2^e\mid(3^rm-1)$, these compose to

$$T^{r+e}(2^rm-1)=(3^rm-1)/2^e.$$

This is `acceleratedOrbit_odd_then_even`. Applying the corrected divisibility
law to $N=3^rm-1$ proves `block_potential_corrected`:

$$P(N/2^e)+e+(N/2^e\bmod2)=P(N).$$

The original $r,e\ge1$ and odd-$m$ assumptions make the quotient nonzero.
They do not justify deleting the parity term; $r=m=e=1$ is the minimal block
counterexample.

For the actual orbit endpoint, `blockPotentialChange` is the `Int` difference
$\Delta P=P(T^{r+e}(2^rm-1))-P(2^rm-1)$. Put $N=3^rm-1$ and $q=N/2^e$.
`blockPotentialChange_eq` combines the odd-run and corrected telescoping laws:
$$\Delta P=P(N)-P(m-1)-\bigl(2r+e+1+(q\bmod2)\bigr).$$
Consequently `blockPotentialChange_sign` gives an exact threshold trichotomy:
growth, zero change, or drop according as $P(N)-P(m-1)$ is greater than, equal
to, or less than $2r+e+1+(q\bmod2)$.

This sign is not determined by the divisibility residue alone.
`smallBlock_residue_all_potential_signs` supplies 48 odd positive witnesses:
every one of the 16 valid residues has a drop, a zero-change, and a growth
multiplier. At $m=0$, actual change and displayed formula differ ($0$ versus
$-4$ at $r=e=1$), preserving the truncated-subtraction edge case.

For positive $m$, the sixteen residue classes for $1\le r,e\le4$ are
explicitly listed by `smallBlockResidue` and `smallBlockTable`. The rows are

| $r\backslash e$ | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| 1 | 1 | 3 | 3 | 11 |
| 2 | 1 | 1 | 1 | 9 |
| 3 | 1 | 3 | 3 | 3 |
| 4 | 1 | 1 | 1 | 1 |

with residue understood modulo $2^e$. `smallBlock_dvd_iff_residue` proves the
iff in all sixteen cases. Positivity matters because at $m=0$ truncated
subtraction makes divisibility true while the listed residue can be false.
The table itself has ordinary-kernel validity and completeness proofs.

`scaled_block_difference` states the corresponding value balance in `Int`,
with a nontruncating divisibility witness $2^eq=3^rm-1$. Its orbit corollary
rewrites the endpoint by the exact block theorem. No signed conclusion is
inferred from natural truncated subtraction.

## 4. Double-zero barriers

Define `hasDoubleZeroAt n p` by $(n/2^p)\bmod4=0$. Division associativity
immediately gives the equivalence

$$\operatorname{hasDoubleZeroAt}(n/2,p)
\iff\operatorname{hasDoubleZeroAt}(n,p+1).$$

No parity hypothesis is needed. The requested implication with `Even n` is a
corollary, and `shift_does_not_require_even` gives the odd witness $n=9$.
The test-bit characterization says precisely that bits $p$ and $p+1$ are
false. Divisibility by $2^{p+2}$ is sufficient, while the converse fails
because the predicate also holds in the implicit leading-zero region.
Similarly, $n\bmod8=0$ is equivalent to barriers at positions zero and one.
Same-position halving persistence and position monotonicity are refuted at
$n=4,p=0$; only the exact shift laws are asserted.

## 5. Finite replacement

The main module includes the finite certificate using

$$\operatorname{DropWithin}(c,n):=
\exists k\in[1,c\,s(n)],\quad P(T^k(n))<P(n).$$

At $n=31$, $s(31)=5$, $P(31)=11$, ordinary kernel reduction excludes every
$1\le k\le61$, and $T^{62}(31)=10$ has $P(10)=10$. Hence $c=12$ fails both on
the finite range and globally.

The $c=13$ certificate has 256 balanced chunks covering every start exactly
once. Independent replay of all 65,533 explicit witnesses finds the earliest
drop at exactly the supplied time, verifies $k\le13s(n)$, and reproduces the
unique $c=12$ failure $n=31$. The largest first-drop time is 133 at $45127$;
the largest ratio $k/s(n)$ is $62/5$ at $31$.

`finite_c13` is the kernel theorem for the whole range. The integration's
`finite_c13_isLeast` proves minimality among natural constants: if every start
has a witness within $c\,s(n)$ but $c\le12$, then the witness at $31$ lies in
$[1,60]\subseteq[1,61]$, contradicting the checked absence of drops there.
This is a finite-range theorem only.

## 6. Conditional closure and the interface distinction

`BoundedBarrierPotentialDrop c` universally quantifies over **all** $n\ge3$
and requires a positive witness within $c\,s(n)$. It is never inferred from
the finite certificate. Given it, strong induction on $P(n)$ proves
accelerated convergence: below 3 the bases are explicit; above 2, a strict
potential descent supplies a smaller induction instance. Exact iteration
addition concatenates witnesses.

Each accelerated step is simulated by one standard step in the even case and
two in the odd case. Thus accelerated convergence implies standard
convergence, and `collatzConjectures_of_boundedBarrierPotentialDrop` packages
both conclusions while retaining $c\ge1$ and the global premise as arguments.

The separate `BitPotentialDriftHypothesis` has the exact Level-12 shape

$$\exists\alpha,\beta,c\ge1,\ \forall n\ge3,\ \exists k\in[1,c\,s(n)],
\quad \alpha s(T^k(n))+\beta p(T^k(n))<\alpha s(n)+\beta p(n).$$

A direct strong induction on that weighted potential proves the same two
conditional conclusions. It is not the same predicate as
`BarrierPotentialDriftHypothesis`. At $27$, time three gives $31$: the barrier
potential falls $12\to11$, but size stays 5 and popcount rises $4\to5$.
Therefore every weighted potential with $\beta\ge1$ rises at that same time.
This refutes same-time witness reuse, not every conceivable global implication.
No derivation of the weighted linear-window predicate from bounded $P$-drop is
claimed, and no unconditional convergence theorem is present.
