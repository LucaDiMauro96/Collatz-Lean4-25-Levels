# Collatz code statistics

This document reports the size of the Lean 4 formalization. The figures are generated mechanically by [`work/collect_statistics.py`](work/collect_statistics.py); the underlying data are in [`statistics.json`](statistics.json).

## Headline figures

| Scope | Lean files | Physical lines | `theorem` declarations | `lemma` declarations | Total theorems + lemmas |
|---|---:|---:|---:|---:|---:|
| Levels 1-25 | 396 | 872,031 | 32,507 | 1,332 | 33,839 |
| Levels 1-16 | 175 | 658,414 | 10,415 | 752 | 11,167 |
| Levels 17-25 | 221 | 213,617 | 22,092 | 580 | 22,672 |

The three ranges cover every `.lean` file shipped in the corresponding level directories, including `work/` and `checks/`. The **Levels 1–25** row is therefore the requested total for the complete repository tower.

## Installed Lake roots

The following separate figure covers only the 26 modules listed as roots in `lakefile.toml` (Level 8 has two roots):

| Scope | Lean files | Physical lines | `theorem` declarations | `lemma` declarations | Total theorems + lemmas |
|---|---:|---:|---:|---:|---:|
| Lake root modules | 26 | 217,870 | 7,738 | 505 | 8,243 |

## Per-level breakdown

| Level | Lean files | Physical lines | `theorem` declarations | `lemma` declarations | Total theorems + lemmas |
|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 4,675 | 143 | 186 | 329 |
| 2 | 6 | 4,420 | 91 | 206 | 297 |
| 3 | 9 | 3,755 | 249 | 15 | 264 |
| 4 | 11 | 7,529 | 432 | 61 | 493 |
| 5 | 10 | 5,593 | 416 | 18 | 434 |
| 6 | 12 | 6,772 | 464 | 0 | 464 |
| 7 | 13 | 5,757 | 386 | 0 | 386 |
| 8 | 18 | 24,569 | 1,463 | 206 | 1,669 |
| 9 | 6 | 7,056 | 506 | 0 | 506 |
| 10 | 7 | 6,043 | 969 | 0 | 969 |
| 11 | 9 | 9,334 | 1,120 | 0 | 1,120 |
| 12 | 9 | 3,860 | 344 | 0 | 344 |
| 13 | 3 | 4,310 | 521 | 0 | 521 |
| 14 | 25 | 9,848 | 590 | 33 | 623 |
| 15 | 17 | 345,339 | 1,647 | 15 | 1,662 |
| 16 | 12 | 209,554 | 1,074 | 12 | 1,086 |
| 17 | 57 | 31,921 | 2,598 | 0 | 2,598 |
| 18 | 14 | 11,986 | 837 | 186 | 1,023 |
| 19 | 24 | 27,423 | 1,698 | 394 | 2,092 |
| 20 | 18 | 15,405 | 2,039 | 0 | 2,039 |
| 21 | 16 | 8,844 | 1,268 | 0 | 1,268 |
| 22 | 29 | 21,353 | 2,693 | 0 | 2,693 |
| 23 | 23 | 29,569 | 3,645 | 0 | 3,645 |
| 24 | 23 | 42,140 | 4,893 | 0 | 4,893 |
| 25 | 17 | 24,976 | 2,421 | 0 | 2,421 |

## Counting conventions

- **Physical lines** include code, blank lines and comments, as reported by `len(source.splitlines())` for each file.
- **All Lean files** means every tracked `.lean` file below `Collatz/LevelN_*`, including assembly inputs, integration variants and checks.
- Theorem and lemma counts include only explicit declarations introduced by the keywords `theorem` and `lemma`, after removing comments and string literals. Optional visibility and computation modifiers are accepted.
- `example` declarations, definitions, abbreviations, instances and automatically generated declarations are not counted as theorems or lemmas.
- Counts are syntactic and cumulative: repeated or assembled declarations in different files count once per occurrence. They are **not** counts of unique mathematical results, unique fully qualified names or independent proofs.
- The two residual hypotheses `FiniteSupportNonTrappingDynamic` and `NoCompensatedDropWindow` remain open. These size figures do not change the conditional status of the Level 25 closure.

## Reproduce

From the repository root:

```bash
python3 Collatz/work/collect_statistics.py
```

The command rewrites `Collatz/statistics.json` and `Collatz/STATISTICS.md` deterministically from the checked-out sources.
