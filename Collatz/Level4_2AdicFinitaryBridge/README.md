# Collatz — Level 4: 2-adic and finitary bridge

Standalone Lean 4/Mathlib module for the 2-adic bridge, finitary characterization, rational cycles, and the
**conditional** closure at Level 5. The sources of Levels 1–3 were not modified.

**This is not an unconditional proof of the Collatz conjecture.** Global convergence still requires three
explicit hypotheses: `FinitaryCarryObstruction`, `DiophantineFinitePrefixRigidity`, and
`LyapunovDescentHypothesis`.

## Main files

- `Collatz2AdicFinitaryBridge.lean`: the complete module, with only `import Mathlib`.
- `proof.md`: Siege status, argument, and limitations of the result.
- `VERIFICATION.md`: commands, outcomes, axioms, tests, and hashes.
- `checks/23-proof.md`: clean copy of the entire argument used for checking.
- `checks/Axioms.lean`: 386 `#print axioms` checks generated from the named public declarations.
- `checks/EdgeCases.lean`: kernel tests for `S = 0,1`, `ZMod 1`, and the distinction between the two parity types.
- `work/assemble.py`, `work/Integration.txt`: reproducible assembly sources.

## Main results

### Projective arithmetic [P]

`eulerLagariasResidue` is `-C(3^S)⁻¹` in `ZMod (2^k)`. The module contains the closed formula, prefix uniqueness,
all descending projections, and the degenerate `ZMod 1` case.

`Coherent2AdicInt` requires coherence for every `k ≤ l`. Injection of `ℕ`, restriction of the
accelerated dynamics to the natural image, and finitary characterization through stabilization of
minimal representatives are proved. The candidate is `(z.residue L).val`; lower levels are recovered using the full
projective coherence.

### Periodic bridge [P]

For a finite word, `periodicState` uses the residue `Λ⁻¹C`, with `Λ = 2^k-3^S`, and satisfies `Λz = C` at every
level. An integer has all canonical residues if and only if `Λ ∣ C`; the bridge uses the same integer witness and
all powers of two.

An integral affine fixed point realizes the actual parities: a wrong branch creates a form with an
odd numerator and even denominator that can no longer terminate in an integer. With `0 < Λ` and `0 < S` explicit,
divisibility characterizes both positive membership in the natural image and a positive accelerated cycle
with the prescribed word.

`parityState` and `periodicState` remain distinct: no arbitrary periodicity is invented to identify them.

### Finitary semantics [P/H]

`binaryBits z j = Nat.testBit (z.residue (j+1)).val j`. This is neither accelerated-orbit parity nor the residue
modulo two. On finitary programs, binary frequency and its `liminf` are zero; typicality with frequency
`1/2` is therefore excluded.

The strong `FinitaryCarryObstruction`, defined on **positive** finitary inputs and also containing exclusion of
nontrivial cycles, remains a hypothesis [H]. The theorem `nontrivialPeriodic_zero` shows why the domain including zero
would be unsatisfiable. `BoxFinitary ↔ BoxPointwise` follows only from the natural characterization with zero excluded;
it is not a converse of `BoxAsDyadic`.

### Closure at Level 5 [C]

The theorem `collatz_global_convergence_of_finitary_rigidity` combines:

1. exclusion of nontrivial cycles from `FinitaryCarryObstruction`;
2. finite-prefix rigidity and low frequency;
3. actual descent supplied separately by `LyapunovDescentHypothesis`;
4. boundedness, orbit repetition, and reduction to the `1 ↔ 2` cycle.

All three hypotheses remain visible in the theorem type and are not proved by the module.

## Quick verification

From the repository root:

```bash
lake env lean Collatz/Level4_2AdicFinitaryBridge/Collatz2AdicFinitaryBridge.lean
lake build Collatz
lake build
lake env lean Collatz/Level4_2AdicFinitaryBridge/checks/Axioms.lean
lake env lean Collatz/Level4_2AdicFinitaryBridge/checks/EdgeCases.lean
python3 Collatz/Level4_2AdicFinitaryBridge/work/check_axioms.py
python3 Collatz/Level4_2AdicFinitaryBridge/work/finite_tests.py
python3 .skill/siege-workflow/scripts/ledger.py gate Collatz/Level4_2AdicFinitaryBridge
```

Recorded outcomes: direct build without warnings, `Collatz` **8,710 jobs**, full build **8,722 jobs**, axioms
**386/386** containing only `propext`, `Classical.choice`, and `Quot.sound`, all finite tests `PASS`, and gate
**PROVED #23**.

To regenerate the module and audit:

```bash
python3 Collatz/Level4_2AdicFinitaryBridge/work/assemble.py
python3 Collatz/Level4_2AdicFinitaryBridge/work/generate_axioms.py
```
