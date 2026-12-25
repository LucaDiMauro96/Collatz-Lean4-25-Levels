# Volume III — Vector Complexity, Spectrality and Quantum Logic

Author: Luca Di Mauro. Preliminary edition 2026.

English edition of Volume III of *Fondamenti e Sviluppi della Δ-Logica*. The LaTeX structure, all mathematics and all Lean 4 code are preserved verbatim from the Italian edition; the prose, the chapter and section titles, the box titles and the table captions are in English.

## Contents

- `Chapters/Chapter_01_Analytic_Layer_Observables_Spectral_Decomposition.tex` — Chapter 1: the analytic layer (Δ-ALM): observables, spectral decomposition and atoms.
- `Chapters/Chapter_02_Dynamic_Entropy_Shannon_Non_Reconstructibility_Markov_Chains.tex` — Chapter 2: dynamic Shannon entropy, non-reconstructibility and Markov chains.
- `Chapters/Chapter_03_Vector_Complexity_Irreversibility_Chirality.tex` — Chapter 3: vector complexity, causal irreversibility and 2×2 chirality.
- `Chapters/Chapter_04_Finite_Dimensional_Chiral_Hierarchy.tex` — Chapter 4: the finite-dimensional chiral hierarchy (3×3, 4×4, n×n).
- `Chapters/Chapter_05_Weyl_Systems_Finite_Obstruction_Clock_and_Shift.tex` — Chapter 5: Weyl systems on Hilbert spaces, finite obstruction and clock-and-shift.
- `Chapters/Chapter_06_Open_Quantum_Dynamics_Lindblad_Equation_and_Classical_Limit.tex` — Chapter 6: open quantum dynamics, Lindblad equation and classical limit.
- `Appendices/Appendix_C_Lean4_Formalisation_Map_Volume_III.tex` — Appendix C: complete map to the Lean 4 modules of Volume III and synthesis of the trilogy.
- `Style/Preamble.tex` — shared preamble (English babel, tcolorbox, Lean 4 listings).
- `Style/Frontmatter.tex` — frontispiece, Methodological Note, table of contents, Introduction to the Volume.
- `Style/Bibliography.tex` — essential bibliography.
- `Style/assemble_volume.py` — assembles `Volume_03_Complete.tex`.
- `Volume_03_Complete.tex` — complete self-contained volume.
- `Volume_03_Complete.pdf` — compiled PDF.

## Compilation

```bash
python3 Style/assemble_volume.py
pdflatex Volume_03_Complete.tex   # twice
```
