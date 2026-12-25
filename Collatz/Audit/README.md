# Cross-level Collatz audits

This directory collects numerical audits and logs that were previously scattered across the workspace root. The original files were **moved without changing their contents**; `SHA256SUMS` records their integrity after the move.

In the Open Math OS working copy, only configuration and metadata remain in the root: `.gitignore`, `CITATION.cff`, `LICENSE`, `LICENSE-DOCS`, `README.md`, `REORGANIZATION.md`, `lake-manifest.json`, `lakefile.toml`, and `lean-toolchain`.

## Publication in the GitHub repository

This directory is published as a **provenance archive**. It includes ten audit files; `certificate_audit.coordinator.log` remains only in the cloud and is explicitly excluded from the repository because it records an execution error, not a successful verification. Eight included files are byte-identical duplicates of evidence already present in the levels, and two are aggregates of the same Level 13 data. This redundancy is deliberate and does not change the canonical reference provided by each level's `checks/`.

| File | Level and relationship to already published evidence | Decision |
|---|---|---|
| `StructuralAudit.json` | Level 16; byte-identical copy of `work/integration/data/StructuralAudit.json`. | Included as provenance. |
| `audit-results.json` | Level 13; aggregate of descent and one-peak data. Its `descent` component matches `checks/adversarial-descent-independent.log`, with the addition of `float_crosscheck`; the one-peak hashes match the included evidence. | Included as provenance. |
| `certificate_audit.coordinator.log` | Error: script `audit_certificate.py` not found. It is neither a certificate nor a PASS. | Excluded from the release; retained locally only for provenance. |
| `cycle-audit-results.json` | Level 13; semantically identical to `checks/adversarial-cycles-independent.log`. | Included as provenance. |
| `independent-checks.log` | Level 11; byte-identical copy of `checks/bit-balance-independent.log`. | Included as provenance. |
| `independent_audit.json` | Level 12; byte-identical copy of `work/adversarial_audit.json`. | Included as provenance. |
| `independent_b_audit.json` | Level 12; byte-identical copy of `checks/trailing-ones-independent.log` and `work/trailing_one_audit.json`. | Included as provenance. |
| `one_peak_gaps_2_64.csv` | Level 13; byte-identical copy of `work/one_peak_gaps_2_64.csv`. | Included as provenance. |
| `prefix_growth_audit.csv` | Level 16; byte-identical copy of `work/integration/data/prefix_growth_audit.csv`. | Included as provenance. |
| `prefix_growth_audit.json` | Level 16; byte-identical copy of `work/integration/data/prefix_growth_audit.json`. | Included as provenance. |
| `short_cycle_audit.json` | Level 13; byte-identical copy of `checks/short-cycles-independent-replay.log`. | Included as provenance. |

This classification concerns data redundancy, not mathematical validity: the canonical verification records remain those documented in each level's `checks/`.
