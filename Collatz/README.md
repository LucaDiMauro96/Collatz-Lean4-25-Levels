# Collatz — formalization by levels

This directory is organized by mathematical dependencies and proof status.

- [`Level1_TerrasDensity/`](Level1_TerrasDensity/): prefix encoding,
  Euler product, Bernoulli measure, and `terras_density`; includes the
  standalone module, verification of 159 declarations, and an account of the
  limitations of the pointwise theorem.
- [`Level2_SublinearEntropy/`](Level2_SublinearEntropy/): binary entropy,
  binomial tails, and sublinear Korec contraction, together with dyadic modal
  operators. The complete module and its 156 axiom checks are documented in
  the local README and verification table.
- [`Level3_DiophantineRigidity/`](Level3_DiophantineRigidity/): cycle equations, logarithmic reduction, and conditional rigidity. The complete
  module, 116 checks, and [P]/[C]/[H] separation are documented locally.

The `Standalone/`, `VERIFICATION.md`, `proof.md`,
`METODO_GAUSS_EULERO.md`, and `verify.py` links at the root of `Collatz/` preserve the
old Level 1 paths. The Lake target uses the new actual paths.

The repository root README contains the full index of all 25 levels. For mechanically generated line and declaration counts, see [`STATISTICS.md`](STATISTICS.md) and [`statistics.json`](statistics.json).

```bash
lake build Collatz
lake env lean Collatz/Level2_SublinearEntropy/CollatzSublinearEntropy.lean
lake env lean Collatz/Level3_DiophantineRigidity/CollatzDiophantineRigidity.lean
python3 Collatz/work/collect_statistics.py
```
