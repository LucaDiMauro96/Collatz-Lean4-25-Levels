#!/usr/bin/env python3
"""Write checks/SHA256SUMS for the verified Level-13 release artifacts."""
from hashlib import sha256
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
MANIFEST = LEVEL / "checks" / "SHA256SUMS"
ROOT_FILES = [
    ".ledger.sha256", "CollatzCycleExclusion.lean", "README.md", "VERIFICATION.md",
    "ledger.md", "notes.md", "problem.md", "proof.md",
]
WORK_FILES = [
    "audit_release.py", "audit_summary.json", "cycle_bounds.json",
    "descent_profiles.csv", "descent_summary.json", "independent_checks.py",
    "independent_release_checks.json", "independent_release_checks.py",
    "integration-timings.json", "one_peak_gaps_2_64.csv", "one_peak_intervals.json",
    "test_audit_release.py", "update_axiom_table.py", "update_checksums.py",
]
CHECK_FILES = [
    "22-compute.md", "22-lean.md", "22-model.md", "22-proof.md", "KeyStatements.lean",
    "adversarial-cycles-independent.log", "adversarial-descent-independent.log",
    "adversarial-lean-replay.log", "adversarial-lean-replay.time",
    "affine-blocks-independent.log", "affine-blocks-replay.log", "affine-blocks-replay.time",
    "audit-unit-tests.log", "finite-descent-replay.log", "finite-descent-replay.time",
    "general-cycles-replay.log", "general-cycles-replay.time", "idempotence.log",
    "independent-checks.log",
    "independent-release-checks.log", "integrated-replay.log", "integrated-replay.time",
    "kernel-audit-replay.log", "kernel-audit-replay.time", "key-statements.log",
    "lake-all.log", "lake-all.time", "lake-collatz.log", "lake-collatz.time",
    "module-direct.log", "module-direct.time", "one-peak-adapter-replay.log",
    "one-peak-adapter-replay.time", "previous-levels.log", "one-peak-independent.log",
    "one-peak-integrated-replay.log", "one-peak-integrated-replay.time",
    "one-peak-replay.log", "one-peak-replay.time", "short-cycles-independent-replay.log",
    "short-cycles-independent.log", "siege-gate.log", "source-audit.log",
    "unimodal-integration-replay.log", "unimodal-integration-replay.time",
    "unimodal-replay.log", "unimodal-replay.time",
]
paths = {LEVEL / name for name in ROOT_FILES}
paths.update(LEVEL / "work" / name for name in WORK_FILES)
paths.update(LEVEL / "checks" / name for name in CHECK_FILES)
for path in (LEVEL / "checks" / "release").rglob("*"):
    if path.is_file() and "__pycache__" not in path.parts and path.suffix != ".olean":
        paths.add(path)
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
