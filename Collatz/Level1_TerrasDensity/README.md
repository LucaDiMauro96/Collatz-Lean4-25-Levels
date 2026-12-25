# Collatz — Level 1 in ZFC, with explicit limitations

The module [`Standalone/CollatzDeltaErgodic.lean`](Standalone/CollatzDeltaErgodic.lean)
is standalone (`import Mathlib`) and uses the namespace `CollatzDeltaErgodic`.
It neither proves nor assumes the Collatz conjecture.

## Results actually proved [P]

- Classical dynamics `collatzStep` and accelerated dynamics `acceleratedStep`, orbits,
  parity, and the `shift_parityVector` lemma;
- Bijections `parityPrefixFinEquiv` and `parityPrefixZModEquiv` between residues
  modulo `2^k` and binary words of length $k$, with fibers of cardinality 1;
- Exact identity `acceleratedOrbit_eq_eulerProduct` and logarithmic estimate
  `log_acceleratedOrbit_sub_log_le_cesaro`;
- Threshold `thetaCrit = log 2 / log 3`, with `thetaCrit_mem_Ioo`,
  `three_rpow_thetaCrit`, and `half_lt_thetaCrit`;
- Frequency $1/3$ of the classical cycle (`trivial_cycle_cesaro_frequency`) and
  frequency $1/2$ of the accelerated cycle;
- Fair Bernoulli measure, cylinder measure, measure-preserving shift, and
  almost-everywhere frequency $1/2$ (`ae_tendsto_birkhoffAverage`), obtained
  through Mathlib's strong law of large numbers;
- **`terras_density`**: the real proportion of $n \in [2,2^N)$ such that
  `∀ k ≤ N, n ≤ acceleratedOrbit n k` tends to zero;
- Boundedness by well-founded induction under the explicit hypothesis that every
  $n>1$ has a strictly smaller iterate (`collatz_bounded_of_descent`).

The density result is proved without using the open pointwise theorem: at odd steps,
`x ≥ 2` gives `T(x) ≤ 7x/4`. A prefix without descent therefore has odd-step
frequency `> 11/20`; the strong law, converted to convergence in measure, assigns
these events measure tending to zero. The prefix bijection transfers this
measure to the proportion of residues.

## What remains open [H]

1. **`lyapunov_descent_of_cesaro_lt_threshold` is not asserted.** The logarithmic
   estimate with `correctionSum ≤ N/3` controls the coefficient `3^S/2^N`,
   but is insufficient to prove actual descent at the threshold `log 2/log 3`.
   *Coefficient stopping time* and classical stopping time must not be
   identified: their general equality is Terras's conjecture.
2. A single descent does not imply that the orbit enters a cycle: iterated
   descents on every tail, or boundedness of the entire orbit, are required.
3. `DiophantineFinitePrefixRigidity` is a hypothesis structure introduced at Level 4.
   The theorems `collatz_bounded_of_diophantine_rigidity_and_descent` and
   `collatz_reachesOne_of_diophantine_rigidity_and_descent` also require
   **both** `LyapunovDescentHypothesis`; the rigidity-only version is not
   presented as proved.
4. The image of the integers in symbolic space is countable and therefore has
   measure zero: the almost-everywhere result does not transfer to every integer.

Correction: `1/2 < log 2/log 3` is **true** (since `log 3 < log 4 = 2 log 2`).
The value $1/3$ concerns the classical cycle, not the accelerated one.

## Reproducible verification

From the project root:

```bash
lake build Collatz
python3 Collatz/Level1_TerrasDensity/verify.py
```

Measured result: **0 errors, 0 warnings, 159/159 `#print axioms` reports**.
Every verified declaration depends only on `propext`,
`Classical.choice`, `Quot.sound`, or a subset thereof. No
`sorry`, `admit`, `native_decide`, or custom axioms appear.

- [Complete table of the 159 declarations](VERIFICATION.md)
- [Lean log](checks/build.log)
- [Lake log](checks/lake-build.log)
- [Gauss–Euler methodological note](METODO_GAUSS_EULERO.md)
- [Mathematical account and gaps](proof.md)

To regenerate the module from the verified components and repeat the check:

```bash
python3 Collatz/Level1_TerrasDensity/work/assemble.py
python3 Collatz/Level1_TerrasDensity/verify.py
```

## References

- R. Terras, *A stopping time problem on the positive integers*, Acta
  Arithmetica 30 (1976), 241–252, [DOI](https://doi.org/10.4064/aa-30-3-241-252).
- A. V. Kontorovich and J. C. Lagarias, *Stochastic Models for the 3x+1 and
  5x+1 Problems*, [arXiv:0910.1944](https://arxiv.org/abs/0910.1944),
  Theorems 2.1 and 2.2 (prefix encoding and stopping-time density).
- M. Winkler, *Deterministic Structures in the Stopping Time Dynamics of the
  3x+1 Problem*, [arXiv:1709.03385](https://arxiv.org/abs/1709.03385), §2:
  the coefficient condition alone does not imply actual descent.
