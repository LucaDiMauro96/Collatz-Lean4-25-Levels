# Volume I — Dynamical Foundations, Measure Theory and the Fragility of the Continuum Hypothesis

Author: Luca Di Mauro. Preliminary edition 2026.

English edition of Volume I of *Fondamenti e Sviluppi della Δ-Logica*. The LaTeX structure, all mathematics and all Lean 4 code are preserved verbatim from the Italian edition; the prose, the chapter and section titles, the box titles and the table captions are in English.

## Contents

- `Chapters/Chapter_01_Preliminaries_Paradigm_Change.tex` — Chapter 1: from static truth to the dynamical systems of the multiverse.
- `Chapters/Chapter_02_Stratified_Architecture_of_the_Multiverse.tex` — Chapter 2: the stratified architecture of the multiverse.
- `Chapters/Chapter_03_Ordinal_Complexity_Irreversibility_Thresholds.tex` — Chapter 3: ordinal complexity, irreversibility and dynamical thresholds.
- `Chapters/Chapter_04_Cesaro_Means_Asymptotic_Stability_Attractors.tex` — Chapter 4: Cesàro means, asymptotic stability and logical attractors.
- `Chapters/Chapter_05_Measure_Theory_and_Ergodic_Theory.tex` — Chapter 5: measure theory and ergodic theory on the multiverse.
- `Chapters/Chapter_06_Main_Theorem_Asymptotic_Fragility_CH.tex` — Chapter 6: the main theorem (asymptotic fragility of CH).
- `Chapters/Chapter_07_Parity_Counterexample.tex` — Chapter 7: the parity counterexample.
- `Chapters/Chapter_08_Bernoulli_Model_and_Cardinal_Tower.tex` — Chapter 8: the non-degenerate Bernoulli model and the cardinal tower.
- `Appendices/Appendix_A_Lean4_Formalisation_Map.tex` — Appendix A: complete map to the Lean 4 formalisation and verification guide.
- `Style/Preamble.tex` — shared preamble (packages, tcolorbox, Lean 4 listings, English babel).
- `Style/Frontmatter.tex` — frontispiece, Methodological Note, table of contents, Introduction to the Volume.
- `Style/Bibliography.tex` — essential bibliography.
- `Style/assemble_volume.py` — assembles `Volume_01_Complete.tex`.
- `Volume_01_Complete.tex` — complete self-contained volume.
- `Volume_01_Complete.pdf` — compiled PDF.

## Compilation

```bash
python3 Style/assemble_volume.py
pdflatex Volume_01_Complete.tex   # twice
```
