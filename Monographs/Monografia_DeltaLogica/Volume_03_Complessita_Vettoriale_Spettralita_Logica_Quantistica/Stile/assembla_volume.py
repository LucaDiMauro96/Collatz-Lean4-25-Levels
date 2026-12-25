#!/usr/bin/env python3
"""Assembla Volume_03_Completo.tex a partire dai file in Stile/, Capitoli/ e Appendici/."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PRE = (ROOT / "Stile" / "Preambolo.tex").read_text(encoding="utf-8")
FRONT = (ROOT / "Stile" / "Frontmatter.tex").read_text(encoding="utf-8")
BIB = (ROOT / "Stile" / "Bibliografia.tex").read_text(encoding="utf-8")
CHAPTERS = sorted((ROOT / "Capitoli").glob("Capitolo_*.tex"))
APPENDICES = sorted((ROOT / "Appendici").glob("Appendice_*.tex")) if (ROOT / "Appendici").is_dir() else []

HEADER = r"""\documentclass[11pt,a4paper,openany]{book}
% ============================================================
%  Volume III — Fondamenti e Sviluppi della Δ-Logica
%  File completo e auto-contenuto
%  Compilabile con pdflatex o lualatex (due passate):
%      pdflatex Volume_03_Completo.tex
%      lualatex Volume_03_Completo.tex
% ============================================================
"""

parts = [HEADER, PRE, "\n\n\\begin{document}\n\n\\frontmatter\n", FRONT,
         "\n\n\\mainmatter\n"]
for ch in CHAPTERS:
    parts.append("\n% ---- " + ch.name + " ----\n")
    parts.append(ch.read_text(encoding="utf-8"))
if APPENDICES:
    parts.append("\n\n\\appendix\n")
    for ap in APPENDICES:
        parts.append("\n% ---- " + ap.name + " ----\n")
        parts.append(ap.read_text(encoding="utf-8"))
parts.append("\n\n\\backmatter\n")
parts.append(BIB)
parts.append("\n\\end{document}\n")
out = ROOT / "Volume_03_Completo.tex"
out.write_text("".join(parts), encoding="utf-8")
print(f"Scritto {out} ({len(CHAPTERS)} capitoli, {len(APPENDICES)} appendici)")
