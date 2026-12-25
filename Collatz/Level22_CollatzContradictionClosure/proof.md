# Level 22 — Collatz Contradiction Closure

**Status:** `PROVED #9. The argument was checked by: lean, model.` Il modulo dimostra la dicotomia, le eliminazioni e i certificati descritti. Il teorema di Collatz è condizionato a `FiniteSupportNonTrapping` e `OscillatingNonCompensation`, che restano OPEN nelle voci #2 e #3. Nessuna prova incondizionata della congettura è affermata.

Il gate è in `checks/siege-gate.log`; la tabella completa degli assiomi è in `VERIFICATION.md`. Non sono stati usati risultati bibliografici esterni e nessuna revisione umana indipendente è stata effettuata.


## Statement

The autonomous module proves, in Lean 4/Mathlib with only the three standard axioms:

1. a minimal counterexample has either a definitive rebel branch or arbitrarily late compensated oscillating times;
2. `FiniteSupportNonTrapping` rules out the first alternative;
3. `FiniteSupportNonTrapping` and `OscillatingNonCompensation`, as explicit premises, rule out every minimal counterexample and imply `ReachesOne n` for every `n≥1`;
4. every `1≤n≤4096` reaches one, with uniform accelerated-time bound 150, so a hypothetical minimal counterexample is at least 4097 and has binary size at least 13;
5. an exact non-vacuous finite compatibility package through `k=12`.

Neither bridge premise is asserted. The final Collatz theorem is conditional, not an unconditional proof of the conjecture. Finite data do not prove global truth or consistency of either premise.

## 1. Dichotomy and removal of the definitive branch

Let $S_k=cycleOdds(n,k)$ and $C_k=cycleCorrection(n,k)$. The affine identity is

$$2^kT^k(n)=3^{S_k}n+C_k.$$

For a minimal counterexample, non-drop at positive times gives

$$(2^k-3^{S_k})n\le C_k;$$

at $k=0$ both sides are zero. If there is no definitive rebel cutoff, then for every $K_0$ put $K=\max(K_0,Nat.size(n))$. Since $K$ is not itself a definitive rebel cutoff, there is $k\ge K$ whose parity word is non-rebel, hence $3^{S_k}<2^k$. The lower bound above supplies compensation at that same time. This proves the inclusive dichotomy without any bridge premise.

For the definitive alternative, let $L=Nat.size(n)\ge2$. NonTrapping gives $K_1\ge L$ after which no rebel word has Gauss residue in shell $L$. At $k=\max(K_0,K_1)$, the definitive branch supplies a rebel word, while Gauss reconstruction gives $R(parityWord(n,k))=n\in[2^{L-1},2^L)$. This is exactly the excluded shell membership, a contradiction.

## 2. Conditional master closure

`OscillatingNonCompensation` says that every hypothetical minimal counterexample at least three has no compensated oscillating branch. Together with the previous contradiction, the dichotomy therefore gives

$$\text{FiniteSupportNonTrapping}\to\text{OscillatingNonCompensation}\to
\neg\exists n,\text{IsMinimalCounterexample}(n).$$

For the positive Collatz statement, fix $n\ge1$. The cases $n=1$ and $n=2$ reach one directly. Otherwise, if $n$ were nonreaching, it would provide a witness of `NonreachingFromThree`. Let $n_0$ be the `Nat.find` minimum of that predicate.

Suppose the orbit of $n_0$ dropped below $n_0$. If the endpoint were at least three, its nonreaching tail would contradict minimality. If it were below three, positivity of the accelerated orbit would make it one or two, and the original orbit would reach one, contradicting nonreaching. Thus $n_0$ has no positive-time descent. Every smaller integer at least three reaches one by `Nat.find_min`; because its initial value is at least three, the hitting time is positive and is the required descent witness. Hence $n_0$ satisfies the exact `IsMinimalCounterexample` predicate, contradicting the master nonexistence theorem.

## 3. The 4096-value kernel certificate

The Boolean function `reachesOneFuel n fuel` checks the current value and then recurses on `acceleratedStep n`. Fuel 150 therefore inspects exactly times $0,\dots,150$ and traverses each orbit only once. Induction on fuel proves soundness: a true result produces a hitting time, and the stronger optional theorem produces a time bounded by the fuel.

Sixteen separate ordinary-`decide` theorems certify `List.all` on `List.range' start 256`, with starts $1,257,\dots,3841$. `List.all_eq_true` and `List.mem_range'` turn each of the sixteen certificates into `ReachesOne` for its members. A case split on $n\le256,512,\dots,3840,4096$ proves every `1≤n≤4096`.

The independent exact audit computes all first hitting times by two methods. The maximum is 150, uniquely at $n=3711$; fuel 149 fails there and fuel 150 succeeds. The kernel contains the corresponding Boolean sharpness check, not an unproved semantic-firstness assertion.

If a minimal counterexample were at most 4096, the certificate would give a positive hitting time at one (time zero is excluded by $n\ge3$), contradicting non-drop. Therefore $n\ge4097$ and monotonicity of `Nat.size`, with $Nat.size(4096)=13$, gives $Nat.size(n)\ge13$.

## 4. Exact finite compatibility

For $L=2,3,4$, the finite cutoffs are respectively $4,7,8$. The List/Nat count tables and the all-words semantic equivalence show that `gaussRebelWordSet L k = ∅` for every $k$ from the chosen cutoff through 12. Thus no arbitrary rebel word in those ranges has its Gauss residue in shell $L$; this is a genuine non-vacuous checked interval.

For every $5\le L\le12$, the realized rebel-word set at $k=12$ is nonempty. Consequently no cutoff at most 12 can annihilate those shells throughout the window. The independent audit checks the stronger table fact that all 36 pairs $5\le L\le k\le12$ are positive. Choosing cutoff 13 would create only a vacuous empty interval and is explicitly excluded from the non-vacuous compatibility package.

`FiniteSupportCompatibilityThrough12` packages these low-shell exclusions and high-shell obstructions. It is not a model or consistency proof for global NonTrapping. Likewise, the small certificate eliminates only hypothetical minimal counterexamples below 4097; `OscillatingNonCompensation` remains an asymptotic obligation at large $n$, not a statement established by the finite window.

## 5. Kernel and resource checks

The installed source imports only Mathlib, uses `warningAsError`, has no proposition-valued `def`, and contains no forbidden construct. Direct elaboration, `lake env lean`, and `lake build Collatz` pass with zero errors/warnings. All 383 declarations have matching real `#print axioms` reports using only subsets of `propext`, `Classical.choice`, and `Quot.sound`; 40 public `#check` statements and the adversarial examples pass. The highest final-build peak is 8,847,908,864 bytes, below 13 GB decimal.
