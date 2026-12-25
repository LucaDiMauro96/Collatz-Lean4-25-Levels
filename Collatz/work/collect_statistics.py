#!/usr/bin/env python3
"""Generate reproducible line and declaration statistics for the Collatz tower."""
from __future__ import annotations

import json
import re
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COLLATZ = ROOT / "Collatz"
LEVEL_RE = re.compile(r"Level(\d+)_")
MODIFIERS = r"(?:(?:public|private|protected|noncomputable|unsafe|partial|scoped)\s+)*"
THEOREM_RE = re.compile(rf"^\s*{MODIFIERS}theorem\b", re.MULTILINE)
LEMMA_RE = re.compile(rf"^\s*{MODIFIERS}lemma\b", re.MULTILINE)
EXAMPLE_RE = re.compile(r"^\s*example\b", re.MULTILINE)


def sanitized(source: str) -> str:
    """Replace comments and string contents by spaces, preserving line structure."""
    out: list[str] = []
    i = 0
    block_depth = 0
    in_string = False
    while i < len(source):
        if block_depth:
            if source.startswith("/-", i):
                out.extend("  ")
                block_depth += 1
                i += 2
            elif source.startswith("-/", i):
                out.extend("  ")
                block_depth -= 1
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif in_string:
            if source[i] == "\\" and i + 1 < len(source):
                out.extend("  ")
                i += 2
            elif source[i] == '"':
                out.append(" ")
                in_string = False
                i += 1
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                out.append(" ")
                i += 1
        elif source.startswith("/-", i):
            out.extend("  ")
            block_depth = 1
            i += 2
        elif source[i] == '"':
            out.append(" ")
            in_string = True
            i += 1
        else:
            out.append(source[i])
            i += 1
    if block_depth or in_string:
        raise ValueError("Unterminated Lean comment or string")
    return "".join(out)


def measure(path: Path) -> dict[str, int]:
    source = path.read_text()
    code = sanitized(source)
    return {
        "lines": len(source.splitlines()),
        "theorems": len(THEOREM_RE.findall(code)),
        "lemmas": len(LEMMA_RE.findall(code)),
        "examples": len(EXAMPLE_RE.findall(code)),
    }


def total(measurements: list[dict[str, int]]) -> dict[str, int]:
    return {
        "files": len(measurements),
        "lines": sum(m["lines"] for m in measurements),
        "theorems": sum(m["theorems"] for m in measurements),
        "lemmas": sum(m["lemmas"] for m in measurements),
        "examples": sum(m["examples"] for m in measurements),
        "theorem_lemma_total": sum(m["theorems"] + m["lemmas"] for m in measurements),
    }


def main() -> None:
    by_level: dict[int, list[dict[str, int]]] = defaultdict(list)
    for path in sorted(COLLATZ.rglob("*.lean")):
        match = LEVEL_RE.search(path.as_posix())
        if match:
            by_level[int(match.group(1))].append(measure(path))
    if sorted(by_level) != list(range(1, 26)):
        raise SystemExit(f"Unexpected level set: {sorted(by_level)}")

    lake = (ROOT / "lakefile.toml").read_text()
    root_names = re.findall(r'^\s+"(Collatz\.[^"]+)"', lake, re.MULTILINE)
    lake_measurements = [measure(ROOT / (name.replace(".", "/") + ".lean")) for name in root_names]

    groups = {
        "Levels 1-25": total([m for level in range(1, 26) for m in by_level[level]]),
        "Levels 1-16": total([m for level in range(1, 17) for m in by_level[level]]),
        "Levels 17-25": total([m for level in range(17, 26) for m in by_level[level]]),
        "Lake root modules": total(lake_measurements),
    }
    levels = {str(level): total(by_level[level]) for level in range(1, 26)}
    payload = {"scope": "All tracked .lean files under each Level directory", "groups": groups, "levels": levels}
    (COLLATZ / "statistics.json").write_text(json.dumps(payload, indent=2) + "\n")

    def row(name: str, m: dict[str, int]) -> str:
        return f"| {name} | {m['files']:,} | {m['lines']:,} | {m['theorems']:,} | {m['lemmas']:,} | {m['theorem_lemma_total']:,} |"

    lines = [
        "# Collatz code statistics",
        "",
        "This document reports the size of the Lean 4 formalization. The figures are generated mechanically by [`work/collect_statistics.py`](work/collect_statistics.py); the underlying data are in [`statistics.json`](statistics.json).",
        "",
        "## Headline figures",
        "",
        "| Scope | Lean files | Physical lines | `theorem` declarations | `lemma` declarations | Total theorems + lemmas |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    lines.extend(row(name, groups[name]) for name in ("Levels 1-25", "Levels 1-16", "Levels 17-25"))
    lines += [
        "",
        "The three ranges cover every `.lean` file shipped in the corresponding level directories, including `work/` and `checks/`. The **Levels 1–25** row is therefore the requested total for the complete repository tower.",
        "",
        "## Installed Lake roots",
        "",
        "The following separate figure covers only the 26 modules listed as roots in `lakefile.toml` (Level 8 has two roots):",
        "",
        "| Scope | Lean files | Physical lines | `theorem` declarations | `lemma` declarations | Total theorems + lemmas |",
        "|---|---:|---:|---:|---:|---:|",
        row("Lake root modules", groups["Lake root modules"]),
        "",
        "## Per-level breakdown",
        "",
        "| Level | Lean files | Physical lines | `theorem` declarations | `lemma` declarations | Total theorems + lemmas |",
        "|---:|---:|---:|---:|---:|---:|",
    ]
    lines.extend(row(str(level), levels[str(level)]) for level in range(1, 26))
    lines += [
        "",
        "## Counting conventions",
        "",
        "- **Physical lines** include code, blank lines and comments, as reported by `len(source.splitlines())` for each file.",
        "- **All Lean files** means every tracked `.lean` file below `Collatz/LevelN_*`, including assembly inputs, integration variants and checks.",
        "- Theorem and lemma counts include only explicit declarations introduced by the keywords `theorem` and `lemma`, after removing comments and string literals. Optional visibility and computation modifiers are accepted.",
        "- `example` declarations, definitions, abbreviations, instances and automatically generated declarations are not counted as theorems or lemmas.",
        "- Counts are syntactic and cumulative: repeated or assembled declarations in different files count once per occurrence. They are **not** counts of unique mathematical results, unique fully qualified names or independent proofs.",
        "- The two residual hypotheses `FiniteSupportNonTrappingDynamic` and `NoCompensatedDropWindow` remain open. These size figures do not change the conditional status of the Level 25 closure.",
        "",
        "## Reproduce",
        "",
        "From the repository root:",
        "",
        "```bash",
        "python3 Collatz/work/collect_statistics.py",
        "```",
        "",
        "The command rewrites `Collatz/statistics.json` and `Collatz/STATISTICS.md` deterministically from the checked-out sources.",
        "",
    ]
    (COLLATZ / "STATISTICS.md").write_text("\n".join(lines))
    print(json.dumps(groups, indent=2))


if __name__ == "__main__":
    main()
