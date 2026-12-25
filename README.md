# Collatz-Lean4-25-Levels

[![DOI](https://zenodo.org/badge/github/1511285050.svg)](https://doi.org/10.5281/zenodo.25632923)

- **Author:** Luca Di Mauro
- **Language:** Lean 4 / Mathlib
- **Scope:** a machine-checked formalization, within the project's ZFC discipline, of a 25-level tower of reductions of the Collatz conjecture.

## Project status

This repository contains exclusively the Collatz formalization: Lean sources for Levels 1–25, proof documents, working scripts, and verification evidence. The modules are distributed without `sorry`; the audits included in each level report only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with no project-specific axioms.

The **[P]** label marks a result proved in the code. Frontiers that remain open are marked **OPEN** and are never implicitly promoted to theorems.

> **Essential mathematical limitation:** the tower produces a conditional reduction of the Collatz conjecture. It neither contains nor claims an unconditional proof of the conjecture.

## Code size at a glance

The following mechanically generated counts cover every tracked `.lean` file in the indicated level ranges, including `work/` and `checks/`:

| Scope | Lean files | Physical lines | `theorem` declarations | `lemma` declarations |
|---|---:|---:|---:|---:|
| Levels 1–25 | 396 | 872,031 | 32,507 | 1,332 |
| Levels 1–16 | 175 | 658,414 | 10,415 | 752 |
| Levels 17–25 | 221 | 213,617 | 22,092 | 580 |
| Lake root modules only | 26 | 217,870 | 7,738 | 505 |

Counts are syntactic and cumulative, not counts of unique mathematical results. See **[`Collatz/STATISTICS.md`](Collatz/STATISTICS.md)** for the per-level table, counting conventions, and reproduction command.

## Formalized results [P]: overview of the 25 levels

| Level | [P] results and verified content |
|---|---|
| 1 — Terras Density | Parity prefixes, classes modulo $2^k$, Bernoulli measures, and Terras density reductions. |
| 2 — Sublinear Entropy | Binary entropy, binomial tails, sublinear estimates, and Korec decay. |
| 3 — Diophantine Rigidity | Cycle equations, affine corrections, and conditional Diophantine rigidity. |
| 4 — 2-adic Finitary Bridge | 2-adic states and finitary bridges between dynamics and dyadic representations. |
| 5 — Frontier Architecture | Constructive reduction architecture and explicit separation of frontiers. |
| 6 — Continued Fractions | Cycle correction, continued fractions, and analysis of small periods. |
| 7 — Penultimate Bridge | Period bounds and the penultimate bridge toward global conditions. |
| 8 — Master / Bit-Run Sieve | Master architecture, bit runs, and certified finite sieves. |
| 9 — Residue Sieve 256 | Analysis of exceptional classes over 256 states and sieve certificates. |
| 10 — Survivor Tree 16 | Sixteen-step survivor tree and descent certificates. |
| 11 — Adaptive Sieve | Adaptive sieves, bit balancing, and refutation of the historically considered linear window. |
| 12 — Bit Entropy Potential | Binary potential, entropy estimates, and conditionally formulated drift. |
| 13 — Cycle Exclusion | Cycle equations, arithmetic constraints, and exclusion of finite cases. |
| 14 — Carry Barrier Isolation | Isolation of carry barriers and analysis of dynamic islands. |
| 15 — Multi-Step Barrier Dynamics | Multi-step dynamics, barriers, and finite contraction certificates. |
| 16 — Island / Zero Compensation | Island-zero compensation and the associated formal invariants. |
| 17 — Non-Descent Rigidity | Affine identity, parity words modulo $2^k$, and first-descent rigidity. |
| 18 — Transfer Operator | Preimages, duality, and mixing properties for $K=4,6$. |
| 19 — Weighted Transfer | Generating function, Chernoff bounds, rank-one approximation, and contraction. |
| 20 — Finite Support Truncation | Finite-support truncation, rings, quasi-rebel words, and the minimal counterexample. |
| 21 — Minimal Counterexample Bridge | Gauss reconstruction, divergence of odd counts, and NonTrapping implications. |
| 22 — Contradiction Closure | Minimal-counterexample dichotomy, double elimination, and conditional closure. |
| 23 — Eliminate Oscillating Branch | Euler's formula, even tails, critical thresholds, and the cyclotomic engine. |
| 24 — Cyclotomic Gauss–Euler Assault | Maximal order, Gauss-snoc laws, all-true suffixes, and uniform escape from bands. |
| 25 — Gauss Finite Support Closure | Prefix coherence, suffix escape, periodic rigidity, and dynamic FSNT equivalence. |

Each row summarizes the content actually documented in the corresponding level; any refutations and residual conditions remain part of the formal result and are described in the level READMEs.

## Conditional closure at Level 25

The theorem `collatz_master_theorem_25` in namespace `CollatzGaussClosure` has the form:

$$
\text{FiniteSupportNonTrappingDynamic}\to
\text{NoCompensatedDropWindow}\to
\forall n\ge 1,\ \mathrm{ReachesOne}(n).
$$

The theorem `no_minimalCounterexample_25` uses the same two explicit premises.

### Residual hypotheses

1. **`FiniteSupportNonTrappingDynamic`** — the dynamic finite-support non-trapping frontier. Level 25 proves `[P]` its equivalence with the FSNT formulation from Level 24, but proves neither formulation unconditionally.
2. **`NoCompensatedDropWindow`** — the frontier excluding compensation of the descent window required by the final bridge. It remains an open premise of the master theorem.

Consequently, the implication and the conditional absence of a minimal counterexample are `[P]` results; the unconditional truth of the two premises remains **OPEN**.

## Repository structure

```text
Collatz/
├── Audit/
├── STATISTICS.md
├── statistics.json
├── work/collect_statistics.py
├── Level1_TerrasDensity/
├── Level2_SublinearEntropy/
├── ...
└── Level25_GaussFiniteSupportClosure/
    ├── CollatzGaussClosure.lean
    ├── README.md
    ├── VERIFICATION.md
    ├── proof.md
    ├── checks/
    └── work/
```

`Collatz/Audit/` preserves provenance copies of cross-level audits already available in the individual levels; the coordinator error log is excluded. The canonical verification records remain those documented in each level's `checks/`.

`Collatz/STATISTICS.md`, `Collatz/statistics.json`, and `Collatz/work/collect_statistics.py` provide the code-size report, its raw data, and the deterministic generator.

In general, each level preserves its main Lean module, mathematical documentation, verification records, and working files needed for reproduction. Depending on the level, `checks/` contains build logs, key statements, `#print axioms` reports, audits, finite certificates, and SHA-256 manifests.

## Build

Prerequisites: the toolchain specified in `lean-toolchain` and a Mathlib distribution compatible with `lake-manifest.json`.

```bash
lake build Collatz
```

To elaborate the final module directly:

```bash
lake env lean Collatz/Level25_GaussFiniteSupportClosure/CollatzGaussClosure.lean
```

The published `lakefile.toml` uses the `/opt/mathlib` path from the original development environment. On another installation, adapt the `[[require]]` entry to the local Mathlib path without changing the module roots.

## Verification and reproducibility

Evidence is not concentrated in temporary root files: it remains next to the level that produced it. The entry points are `VERIFICATION.md`, `proof.md`, and `checks/` in each directory. The included logs and manifests record previous verification runs; a fresh verification must use the indicated toolchain and Mathlib dependency.

To regenerate the code statistics:

```bash
python3 Collatz/work/collect_statistics.py
```

## License and citation

The code is distributed under the terms of [`LICENSE`](LICENSE). To cite the project, use [`CITATION.cff`](CITATION.cff) or the following reference:

> Luca Di Mauro, *Collatz-Lean4-25-Levels: A Machine-Checked Reduction of the Collatz Conjecture in Lean 4*, https://github.com/LucaDiMauro96/Collatz-Lean4-25-Levels.
