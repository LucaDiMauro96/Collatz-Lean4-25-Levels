# Coordinator final integration review

The canonical main is byte-identical to the H-reviewed candidate, SHA-256 a50e422f13033d513e1879ec3c2fd115f2cef1ef769dc9308b560f89687ebf5b. It contains 234 public declarations and uses only `import Mathlib`. Static H gates and the 16-chunk manifest pass.

Direct canonical build: 234/234 standard reports, zero diagnostics, 9.16s, 7198784 KiB. Lake builds: Collatz 8724 jobs, full project 8736 jobs, zero diagnostics. Installed import audit: 234/234 standard reports in 2.60s; KeyStatements 21/21 in 2.45s. The candidate's real release audit has one failure only: 7161832 KiB is not below 5GB. The import-only baseline is already 6751848 KiB, so the requested cap cannot be met under the required import model.

Statement review: affine identity and sharp correction bounds are unconditional; the parity-word equivalence covers both directions and k=0; non-descent gives only non-strict bounds; strict positive-time universality for n≥3 remains OPEN and is not hidden in another theorem. Finite firstness, the 12*size bound, maximum 81 at 703/1407, and the refutation of 27 as maximum are kernel-certified. Fully evaluated affine identities are included for all three extremal inputs.

Read-only release checks: 13/13 available manifests for Levels 4–16 pass; Levels 1–3 have no checks/SHA256SUMS. Sealed Level16 source remains SHA-256 fb42f1eb177393325ef2a1396fb86f498005b385c05cdfd586b0f95b62a7ebef. No global drift, cycle nonexistence, or Collatz convergence is asserted.
