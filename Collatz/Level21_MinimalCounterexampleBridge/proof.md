# Level 21 — Minimal Counterexample Bridge

**Status:** `PROVED #8. The argument was checked by: lean, model.` Il modulo dimostra i risultati elencati, senza dimostrare né assumere Collatz. `FiniteSupportNonTrapping` resta OPEN nella voce #7 del ledger; soltanto le sue implicazioni logiche sono dimostrate.

Il gate completo è in `checks/siege-gate.log`; la tabella reale degli assiomi è in `VERIFICATION.md`. Nessuna ricerca bibliografica esterna è stata usata. Nessuna revisione umana indipendente è stata effettuata.


## Statement

In pure Lean 4/Mathlib, with no project imports or nonstandard axioms, the module proves:

1. the affine descent criteria, the correction cap, the minimal-counterexample lower bound and shell exclusion;
2. odd-count divergence for every positive no-descent orbit;
3. the signed Gauss residue, its congruence and bound, and reconstruction of every sufficiently long orbit parity word;
4. for exactly $1\le L\le k\le12$, all 78 realized rebel-word shell cardinalities and all 30 empty pairs, using List/Nat computation with a proved Finset equivalence;
5. conditionally on `FiniteSupportNonTrapping`, finiteness of a minimal counterexample's rebel times and infinitude of its corrected non-rebel times.

The truth of `FiniteSupportNonTrapping` itself is not asserted. No global Collatz statement is made.

## 1. Affine arithmetic and bounded odds

Write $T^k(n)$ for the accelerated orbit, $S_k$ for its odd count and $C_k$ for its correction. Induction on the two step equations gives

$$2^kT^k(n)=3^{S_k}n+C_k.$$

Since $2^k>0$, multiplying $T^k(n)<n$ by $2^k$ yields the exact equivalence

$$T^k(n)<n\iff C_k+3^{S_k}n<2^kn.$$

When $3^{S_k}\le2^k$, natural subtraction is controlled by $(2^k-3^{S_k})n+3^{S_k}n=2^kn$, giving the equivalent strict correction bound. For a minimal counterexample, positive-time non-drop and the affine identity give

$$(2^k-3^{S_k})n\le C_k.$$

The correction recursion also proves $C_k\le(3^{S_k}-2^{S_k})2^{k-S_k}$. If $2^{L-1}\le n$, multiplication by the nonnegative gap and transitivity give the shell-gap/cap inequality; hence a step with cap strictly below the shell-scaled gap is impossible.

For divergence, $S_k$ is monotone. If it were bounded, a bounded monotone natural sequence would eventually be constant. The successor recurrence would then make every later input even, so $C_k$ and the affine numerator $A=3^{S_k}n+C_k$ would also be eventually constant after some $N$. For $n\ge1$, choose $k=N+\operatorname{Nat.size}(A)+1$. Then

$$A<2^{\operatorname{Nat.size}(A)}\le2^k\le2^kn,$$

so the additive criterion forces a descent. Therefore a positive no-descent orbit has no global odd-count bound; monotonicity gives $S_k\to+\infty$. No monotonicity claim about $C_k/2^k$ is used.

## 2. Signed Gauss residue

For a chronological Boolean word $w$, let $m=2^{|w|}$, $a=3^{\#true(w)}$, and let $C(w)$ be the fold correction. Since $a$ and $m$ are coprime, Bézout's identity gives $a\,\operatorname{gcdA}(a,m)\equiv1\pmod m$. Define

$$R(w)=\operatorname{ZMod.val}\bigl(-\operatorname{gcdA}(a,m)C(w)\bigr).$$

The canonical `val` bound gives $R(w)<m$, including $m=1$, and algebra in `ZMod` proves $aR(w)+C(w)\equiv0\pmod m$. Any second solution below $m$ is equal to $R(w)$ by cancellation of the coprime factor $a$.

The word fold agrees with the orbit correction. If $\operatorname{Nat.size}(n)\le k$, then $n<2^k$, and the affine identity shows that $n$ is a solution for $w=\operatorname{parityWord}(n,k)$. Thus $R(w)=n$. The usual size bounds place it in shell $L=\operatorname{Nat.size}(n)$, and all bits at or above $L$ vanish. A minimal counterexample has $L\ge2$.

## 3. Finite word certificates

`realizedParityWords k` is the image of the canonical residues below $2^k$. The semantic Gauss shell set filters these words by rebellion and by $2^{L-1}\le R(w)<2^L$. Independently, `gaussRebelWordNatCount L k` counts natural $n$ in `List.range' (2^(L-1)) (2^(L-1))` satisfying $2^k\le3^{S_k(n)}$.

`List.Nodup.card_eq_countP` identifies the natural count with the filtered natural Finset. For $1\le L\le k$, `Finset.card_bij` with $n\mapsto\operatorname{parityWord}(n,k)$ and inverse $R$ identifies that Finset with the realized rebel-word shell set. Gauss reconstruction proves both directions of membership and injectivity; shell bounds prove surjectivity onto the set.

Moreover, parity vectors form a map $\operatorname{Fin}(2^k)\to(\operatorname{Fin}k\to\mathrm{Bool})$. Gauss reconstruction makes it injective, and the two finite types have equal cardinality, so it is surjective. Consequently every length-$k$ Boolean word is realized and $w=\operatorname{parityWord}(R(w),|w|)$. The counted realized words are therefore exactly the arbitrary words satisfying the displayed membership formula.

Ordinary `decide` evaluates the 78 natural shell counts for $1\le L\le k\le12$, and the semantic equality transfers each to the word count. Thirty resulting zero counts are also exported as explicit empty-Finset theorems. The two extra edges $(L,k)=(0,0)$ and $(1,0)$ are proved from empty-set semantics, not by trying to reduce the Gauss computation. No monolithic `Fin.univ` filtering or `native_decide` occurs.

The independent exact-integer audit compares complete residue lists, not just totals, against Level 20. Its row totals for $k=0,\dots,12$ are $1,1,1,4,5,6,22,29,37,130,176,562,794$; these are finite checks only.

## 4. Conditional NonTrapping consequences

`FiniteSupportNonTrapping` says that for every $L\ge2$ there is $K_1\ge L$ such that, for every $k\ge K_1$, no rebel word of length $k$ has Gauss residue in shell $L$.

Assume it and let $n$ be a minimal counterexample, $L=\operatorname{Nat.size}(n)$. For every $k\ge K_1$, reconstruction gives $R(\operatorname{parityWord}(n,k))=n$, which lies in shell $L$. Hence every such word is non-rebel, equivalently $3^{S_k}<2^k$. Non-drop simultaneously gives the correction lower bound. The rebel-time set is therefore contained in $\{0,\dots,K_1\}$ and is finite.

For every $a$, the time $k=\max(K_1,a+1)$ is positive, exceeds $a$, and carries both the strict growth inequality and lower bound. Thus the corrected non-rebel-time set is infinite; the bare non-rebel-time set is infinite by inclusion. These are implications with `FiniteSupportNonTrapping` as an explicit premise. Its truth remains open and is not used by the divergence or finite-certificate results.

## 5. Kernel and resource checks

The installed source has only `import Mathlib`, `warningAsError true`, and no forbidden proof constructs. Direct elaboration and `lake build Collatz` pass with zero errors or warnings. All 298 declarations have matching `#print axioms` reports, with only subsets of `propext`, `Classical.choice`, `Quot.sound`; 36 public `#check` statements pass. The highest measured final-build peak is 8,832,933,888 bytes, below 12 GB decimal.
