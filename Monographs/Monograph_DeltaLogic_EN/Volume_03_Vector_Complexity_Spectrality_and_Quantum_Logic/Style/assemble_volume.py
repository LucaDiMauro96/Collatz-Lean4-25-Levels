#!/usr/bin/env python3
"""Assemble Volume_03_Complete.tex from the files in Style/, Chapters/ and Appendices/."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PRE = (ROOT / "Style" / "Preamble.tex").read_text(encoding="utf-8")
FRONT = (ROOT / "Style" / "Frontmatter.tex").read_text(encoding="utf-8")
BIB = (ROOT / "Style" / "Bibliography.tex").read_text(encoding="utf-8")
CHAPTERS = sorted((ROOT / "Chapters").glob("Chapter_*.tex"))
APPENDICES = sorted((ROOT / "Appendices").glob("Appendix_*.tex")) if (ROOT / "Appendices").is_dir() else []

HEADER = r"""\documentclass[11pt,a4paper,openany]{book}
% ============================================================
%  Volume III — Foundations and Developments of Δ-Logic
%  Self-contained complete file
%  Compilable with pdflatex or lualatex (two passes):
%      pdflatex Volume_03_Complete.tex
%      lualatex Volume_03_Complete.tex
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
out = ROOT / "Volume_03_Complete.tex"
out.write_text("".join(parts), encoding="utf-8")
print(f"Scritto {out} ({len(CHAPTERS)} capitoli, {len(APPENDICES)} appendici)")
