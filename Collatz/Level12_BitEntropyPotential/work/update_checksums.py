#!/usr/bin/env python3
"""Write checks/SHA256SUMS for the verified Level-12 release artifacts."""
from hashlib import sha256
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
MANIFEST = LEVEL / "checks" / "SHA256SUMS"
ROOT_FILES = [
    ".ledger.sha256", "CollatzBitPotential.lean", "README.md", "VERIFICATION.md",
    "ledger.md", "notes.md", "problem.md", "proof.md",
]
WORK_FILES = [
    "CollatzBitPotential.assembled.lean", "DriftOnly.lean", "LinearToDrift.lean",
    "WindowCounterexample.lean", "adversarial_audit.json", "assemble_release.py",
    "audit24_summary.json", "audit_release.py", "audit_summary.json",
    "bit_window_profiles.csv", "bit_window_summary.json", "independent_checks.py",
    "test_audit_release.py", "trailing_one_audit.json", "update_axiom_table.py",
    "update_checksums.py",
]
CHECK_FILES = [
    "28-compute.md", "28-lean.md", "28-model.md", "28-proof.md",
    "33-compute.md", "33-lean.md", "33-model.md", "33-proof.md", "KeyStatements.lean",
    "alternate-integration-replay.log", "alternate-integration-replay.time",
    "alternate-source-audit.log", "adversarial-anchors-replay.log", "adversarial-anchors-replay.time",
    "adversarial-independent.log", "assembled-build.log", "assembled-build.time",
    "assembled-source-audit.log", "audit-unit-tests.log", "bit-potential-a-replay.log",
    "bit-potential-a-replay.time", "drift-only-axioms.log", "drift-only.log",
    "drift-only.time", "idempotence.log", "independent-checks.log",
    "initial-even-run-independent.log", "initial-even-run-integration.log",
    "initial-even-run-integration.time", "initial-even-run-replay.log",
    "initial-even-run-replay.time", "key-statements.log", "lake-all.log", "lake-all.time",
    "lake-collatz.log", "lake-collatz.time", "linear-to-drift.log", "linear-to-drift.time",
    "module-direct.log", "module-direct.time", "potential-e-independent.log",
    "potential-e-replay.log", "potential-e-replay.time", "previous-levels.log",
    "siege-gate.log", "source-audit.log", "standard-bridge-replay.log",
    "standard-bridge-replay.time", "trailing-ones-independent.log",
    "trailing-ones-replay.log", "trailing-ones-replay.time",
    "window-counterexample-axioms.log", "window-counterexample.log",
    "window-counterexample.time", "window-d-independent.log", "window-d-replay.log",
    "window-d-replay.time",
]
paths = {LEVEL / name for name in ROOT_FILES}
paths.update(LEVEL / "work" / name for name in WORK_FILES)
paths.update(LEVEL / "checks" / name for name in CHECK_FILES)
for path in (LEVEL / "checks" / "release").rglob("*"):
    if path.is_file() and "__pycache__" not in path.parts and path.suffix != ".olean":
        paths.add(path)
# `audit24_summary.json` belongs to Level 11, not this release.
paths.discard(LEVEL / "work" / "audit24_summary.json")
for path in sorted(paths):
    if not path.is_file():
        raise SystemExit(f"missing artifact: {path.relative_to(LEVEL)}")
lines = [
    f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(LEVEL).as_posix()}"
    for path in sorted(paths, key=lambda p: p.relative_to(LEVEL).as_posix())
]
temporary = MANIFEST.with_name("SHA256SUMS.tmp")
temporary.write_text("\n".join(lines) + "\n")
temporary.replace(MANIFEST)
print(f"Wrote {len(lines)} checksum entries")
