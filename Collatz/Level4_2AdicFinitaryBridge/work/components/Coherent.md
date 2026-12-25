# Direction B verification

## Component

`Coherent.lean` is a 343-line Level 4 component in namespace
`CollatzFinitaryBridge`, using Lean 4.33.1 and the existing Level 1
`acceleratedStep`/`acceleratedOrbit` conventions. It proves:

- `Coherent2AdicInt`: full pairwise coherence for `ZMod (2 ^ k)` residues,
  including an explicit `ZMod 1` level-zero lemma;
- `natTo2Adic_injective`, using a positive modulus larger than both inputs;
- `isFinitary_iff_hasNaturalResidueTail`, by downward projection from
  `max k L`, and `isFinitary_iff_hasBoundedResidues`;
- `twoAdicStep`, whose even and odd branches use one extra residue digit and
  whose full coherence is proved by modular halving;
- `twoAdicStep_natTo2Adic` and `twoAdicOrbit_natTo2Adic`, agreeing exactly
  with Level 1 dynamics, plus preservation of finitariness;
- the coherent point `-1` as a counterexample to inferring finitariness from
  agreement with a natural residue at the single positive level `k = 1`.

## Exact check

Run from the repository root:

```bash
lake env lean .ultramath/smxxc14uh/m5/Coherent.lean \
  2>&1 | tee .ultramath/smxxc14uh/m5/Coherent.log
```

Final run: exit code 0; no errors and no warnings. `set_option
warningAsError true` is active in the source. The complete output, including
18 `#print axioms` reports, is in `Coherent.log`.

Every audited declaration uses only a subset of the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`. No other axiom appears.

A token scan of `Coherent.lean` for whole words `sorry`, `admit`,
`native_decide`, `opaque`, and `axiom` returned no matches. There are no custom
axioms or admitted declarations.

This is direction B only: it does not assert a Collatz convergence theorem,
an inverse dyadic-box transfer, or the Euler–Lagarias closed residue formula.
