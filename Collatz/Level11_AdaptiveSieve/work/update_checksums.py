#!/usr/bin/env python3
"""Write checks/SHA256SUMS for the verified Level-11 release artifacts."""
from hashlib import sha256
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
MANIFEST = LEVEL / "checks" / "SHA256SUMS"
ROOT_FILES = [
    ".ledger.sha256", "CollatzAdaptiveSieve.lean", "README.md",
    "VERIFICATION.md", "ledger.md", "notes.md", "problem.md", "proof.md",
]
WORK_FILES = [
    "BitBalance.lean", "TreeCountBlocksSnippet.lean", "TreeCountOnly.lean",
    "audit24_summary.json", "audit_release.py", "chunk_totals.txt",
    "generate_tree_count_blocks.py", "independent_checks.py",
    "small_descents24.csv", "test_audit_release.py", "tree24_parents.csv",
    "tree_count_block_values.txt", "update_axiom_table.py", "update_checksums.py",
]
CHECK_FILES = [
    "10-compute.md", "10-lean.md", "10-model.md", "10-proof.md",
    "17-compute.md", "17-lean.md", "17-model.md", "17-proof.md",
    "KeyStatements.lean", "audit-unit-tests.log", "base-semantics-axioms.log",
    "base-semantics.log", "base-semantics.time", "bit-balance-independent.log",
    "bit-balance.log", "bit-balance.time", "full-census24.log", "idempotence.log",
    "independent-checks.log", "key-statements.log", "lake-all.log", "lake-all.time",
    "lake-collatz.log", "lake-collatz.time", "linear-closure-independent.log",
    "linear-closure-replay.log", "linear-closure-replay.time",
    "m4-release-axioms.log", "m4-release-axioms.time",
    "m4-release-source-audit.log", "m4-replay-direct.log", "m4-replay-direct.time",
    "m4-replay-source.sha256", "mersenne-runs-replay.log",
    "mersenne-runs-replay.time", "module-direct.log", "module-direct.time",
    "previous-levels.log", "siege-gate.log", "small-descent-canonical-axioms-replay.log",
    "small-descent-canonical-axioms-replay.time",
    "small-descent-canonical-replay.log", "small-descent-canonical-replay.time",
    "small-descent-independent.log", "source-audit.log", "statement-audit-replay.log",
    "statement-audit-replay.time", "statement-independent.log",
    "tree-count-generator.log", "tree-count-only.log", "tree-count-only.time",
]
paths = {LEVEL / name for name in ROOT_FILES}
paths.update(LEVEL / "work" / name for name in WORK_FILES)
paths.update(LEVEL / "checks" / name for name in CHECK_FILES)
for directory in (LEVEL / "checks" / "release", LEVEL / "checks" / "m4-release-replay"):
    for path in directory.rglob("*"):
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
