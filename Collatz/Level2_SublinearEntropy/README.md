# Level 2 — Sublinear Korec contraction via entropy

The module [`CollatzSublinearEntropy.lean`](CollatzSublinearEntropy.lean) is
standalone (`import Mathlib`) and uses the namespace `CollatzSublinearEntropy`.
It proves the entropic-binomial bound, exact parity-prefix counting, the sublinear
Lyapunov estimate, exponential Korec decay, and dyadic modal operators. It contains
neither a proof of the Collatz conjecture nor hidden Diophantine hypotheses.

## Foundational scope

The entire module lives in the internal arithmetic fragment **$\Delta_{\mathrm{ZFC}}$**
($\Delta_{\mathbb{N}}$): its statements are ordinary ZFC/Lean theorems, and the
only axioms reported by `#print axioms` are `propext`,
`Classical.choice`, `Quot.sound`, or subsets thereof.

The meta-theory **$\Delta_{\mathrm{MK}}=\mathrm{MK}+\{\mathrm{ARA},\mathrm{AIR},
\mathrm{ADF}\}$** is neither used nor imported: no proper classes,
irreversibility principles, or multiverse models are assumed here. This is a
distinction of scope, not an additional hypothesis of the module.

## Results table

Legend: `def` = definition; `[P]` = proved unconditionally in ZFC;
`[C]` = theorem proved with explicit exponent/horizon premises;
`[H]` = open, unproved hypothesis.

| Declaration | Status | Content |
|---|:---:|---|
| `binaryShannonEntropy` | def | Entropy in natural units, zero outside `(0,1)`. |
| `binaryShannonEntropy_nonneg` | [P] | `0 ≤ H p` for every real `p`. |
| `binaryShannonEntropy_le_logTwo` | [P] | `H p ≤ log 2`. |
| `binaryShannonEntropy_half` | [P] | `H(1/2) = log 2`. |
| `choose_le_exp_mul_binaryShannonEntropy` | [P] | `choose k j ≤ exp(k H(j/k))`, including `j=0,k` and `k=0`. |
| `sum_upperTail_le_binaryShannonEntropy` | [C] | For `1/2<c<1`, the sum over the tail `j≥ck` is at most `(k+1)exp(kH(c))`. |
| `entropyGap`, `binaryEntropyGap` | def | `log 2 - H(c)` in the two equivalent APIs on `[0,1]`. |
| `entropyGap_pos_of_ne_half`, `binaryEntropyGap_pos` | [P] | Positivity of the gap when `c≠1/2`. |
| `parityPrefixZModEquiv` | def | `ZMod (2^k) ≃ (Fin k → Bool)`. |
| `card_dyadicBlock_oddCount_eq` | [P] | Exactly `Nat.choose k j` elements of the block have `j` odd steps. |
| `card_realUpperOddTail` | [P] | Exact count of the real tail via `Nat.ceil`. |
| `log_acceleratedOrbit_sub_log_le_sublinear` | [C] | Estimate with `S log 3-k log 2+S log(1+1/(3n^θ))`, under `n^θ≤T^m(n)` for `m∈Icc 1 k` and `θ≤1`. |
| `thetaKorec`, `beta`, `korecEntropyC` | def | `log3/(2log2)`, `θlog2/log3`, midpoint between `1/2` and `beta`. |
| `korecEntropyK0` | def | `ceil((beta-korecEntropyC)⁻¹)`, scale absorbing the finite `+1`. |
| `badBlockFraction_le_requestedEntropyGap_exp` | [C] | For `thetaKorec<theta<1` and `k≥k₀`, bad fraction `≤(k+1)exp(-γ(c)k)`. |
| `korec_dyadic_entropy_exp` | [C] | The same estimate with literal denominator `card(Ico(2^k,2^(k+1)))`. |
| `exists_korecEntropyDecay` | [C] | Explicit existence of `k₀` and `δ=γ(c)>0`. |
| `badBlockFraction_le_exp` | [C] | Second independent proof, with Chernoff rate `korecDelta`, valid for every `k`. |
| `tendsto_badBlockFraction` | [C] | The bad fractions tend to zero. |
| `tendsto_goodBlockFraction` | [C] | The fractions with sublinear descent tend to one. |
| `BoxQuantDyadic` | def | `p ≤ card{n∈I_k | P n}/2^k`. |
| `BoxAsDyadic` | def | Asymptotic necessity for a fixed predicate `P`, as in the brief. |
| `BoxAsDyadicFamily` | def | Variant for `P k`, required when the horizon `Icc 1 k` depends on `k`. |
| `exists_boxQuantDyadic_korec` | [C] | For every `p<1`, the fraction with descent in `Icc 1 k` is eventually at least `p`. |
| `boxAsDyadicFamily_korec` | [C] | Asymptotic necessity for the family with finite horizon. |
| `boxAsDyadic_korec` | [C] | For `thetaKorec < θ < 1`, asymptotic necessity for `∃m>0, T^m(n)<n^θ`. |
| Pointwise Diophantine rigidity | [H] | Not declared: it belongs to Level 3 and is not deduced from density. |

## Euler–Gauss–Korec method

1. **Euler.** In the expansion `(p+(1-p))^k=1`, every nonnegative term is at
   most one. With `p=j/k`, taking logarithms yields the exact binomial bound,
   without Stirling's formula or approximations.
2. **Entropy.** For `c>1/2`, `H` is decreasing on `[c,1]`; hence every term
   in the upper tail has the same bound `exp(kH(c))`. Division
   by `2^k` produces `exp(-γ(c)k)`, with `γ(c)=log2-H(c)>0`.
3. **Gauss.** The bijection modulo `2^k` and the subsets of cardinality `j`
   give exactly `choose k j` prefixes with `j` odd bits. Translation
   `r↦2^k+r` transfers the count to the dyadic interval.
4. **Korec.** Non-descent forces `βk<S+1`, with `β=θlog2/log3>1/2`.
   Choosing `c` between `1/2` and `β`, for `k≥ceil((β-c)⁻¹)` gives `c k<S`.
   The bad inputs are therefore contained in the rare entropic tail. The factor
   `k+1` is the maximum number of tail indices.

The relevant tail is therefore the one with **high odd-step frequency**. The auxiliary
parameter `(1-θ)log2/log3` is not confused with `β`.

## Verification

From the project root:

```bash
lake build Collatz
lake env lean Collatz/Level2_SublinearEntropy/CollatzSublinearEntropy.lean
python3 Collatz/Level2_SublinearEntropy/verify.py
python3 Collatz/Level2_SublinearEntropy/checks/recompute.py
```

Result: **0 errors, 0 warnings, 156/156 standard axiom reports**.
The [complete table](VERIFICATION.md) reproduces the actual output of
`#print axioms`. Finite tests cover the binomial bound (`k≤12`), tails,
dyadic fibers (`k≤8`), Lyapunov (`k≤6`), and a bad block with effective
`k₀` (`θ=0.999`, `k=16,17`).

To regenerate the module from the verified components:

```bash
python3 Collatz/Level2_SublinearEntropy/work/assemble.py
python3 Collatz/Level2_SublinearEntropy/verify.py
```

## Sources and attribution

- I. Korec, *A density estimate for the 3x+1 problem*, Math. Slovaca 44
  (1994), 85–89.
- R. Terras, *A stopping time problem on the positive integers*, Acta
  Arithmetica 30 (1976), 241–252.
- `azadveersingh/korec-lean`, commit
  `b3ebb745f4d2380c095a05e54d73d9b38e415c64`, Apache-2.0: arguments on
  residues, generating functions, and Chernoff tilting adapted and rechecked in
  Lean 4.33.1. Entropy, the sublinear estimate, the rate `γ(c)`, and the modal
  interface are integrated and verified in this module.
