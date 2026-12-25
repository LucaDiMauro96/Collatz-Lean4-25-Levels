# Repository layout cleanup

The cleanup on 2026-12-21 grouped related material without deleting files.
Lean module roots and Lake configuration were left in place.

| Previous location | Current location |
|---|---|
| `Papers CH (pdf)/` | `Papers/CH_PDF/` |
| `Papers_CH_TeX/` | `Papers/CH_TeX/` |
| `papers/` | `Papers/Standalone/` |
| `Monografia_DeltaLogica/` | `Monographs/Monografia_DeltaLogica/` |
| `Monograph_DeltaLogic_EN/` | `Monographs/Monograph_DeltaLogic_EN/` |
| `Drafts_Italian/` | `Archives/Drafts_Italian/` |
| `Lean4_TXT_Backups/` | `Archives/Lean4_TXT_Backups/` |

The Collatz Level 1 work has its own `Collatz/` directory. References in the
root README, citation metadata, roadmaps and the Paper 1 identifier audit were
updated to the new paths. Scratch directories and original user attachments
were not rewritten.

## Collatz levels

The Collatz artifacts are now grouped as `Collatz/Level1_TerrasDensity/`,
`Collatz/Level2_SublinearEntropy/`, and `Collatz/Level3_DiophantineRigidity/`.
The real Level 1 module moved to
`Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean`; its checks,
verification script, notes and proof documents moved with it. Compatibility
links at the old Collatz paths were retained, while the `Collatz` Lake target
uses the new module paths.
