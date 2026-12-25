# Volume II — Internal Transitive Models, Forcing with ℙ-Names and Dynamic Modal Logic (ΔML-D)

Author: Luca Di Mauro. Preliminary edition 2026.

English edition of Volume II of *Fondamenti e Sviluppi della Δ-Logica*. The LaTeX structure, all mathematics and all Lean 4 code are preserved verbatim from the Italian edition; the prose, the chapter and section titles, the box titles and the table captions are in English.

## Contents

- `Chapters/Chapter_01_Internal_Transitive_Models.tex` — Chapter 1: internal transitive models in the Zermelo–Fraenkel universe.
- `Chapters/Chapter_02_Forcing_Orders_Dense_Sets_Generic_Filters.tex` — Chapter 2: the forcing method: orders, dense sets and generic filters.
- `Chapters/Chapter_03_Forcing_Names_Interpretation_Generics.tex` — Chapter 3: forcing names, interpretation and generics.
- `Chapters/Chapter_04_Truth_Lemma_and_Forcing_Theorem.tex` — Chapter 4: truth lemma and forcing theorem.
- `Chapters/Chapter_05_Forcing_Generics_and_Names.tex` — Chapter 5: forcing, generics and names.
- `Chapters/Chapter_06_Dynamic_Modal_Logic_and_Kripke_Semantics.tex` — Chapter 6: dynamic modal logic and Kripke semantics.
- `Chapters/Chapter_07_Quantitative_Modalities_and_Program_Synthesis.tex` — Chapter 7: asymptotic quantitative modalities and program synthesis.
- `Chapters/Chapter_08_Modal_Logic_of_Forcing_S42.tex` — Chapter 8: the modal logic of forcing of Hamkins–Löwe (S4.2).
- `Appendices/Appendix_B_Lean4_Formalisation_Map_Volume_II.tex` — Appendix B: complete map to the Lean 4 modules of Volume II.
- `Style/Preamble.tex` — shared preamble (English babel, tcolorbox, Lean 4 listings).
- `Style/Frontmatter.tex` — frontispiece, Methodological Note, table of contents, Introduction to the Volume.
- `Style/Bibliography.tex` — essential bibliography.
- `Style/assemble_volume.py` — assembles `Volume_02_Complete.tex`.
- `Volume_02_Complete.tex` — complete self-contained volume.
- `Volume_02_Complete.pdf` — compiled PDF.

## Compilation

```bash
python3 Style/assemble_volume.py
pdflatex Volume_02_Complete.tex   # twice
```
