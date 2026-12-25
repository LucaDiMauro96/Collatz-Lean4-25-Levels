#!/usr/bin/env python3
"""Write checks/SHA256SUMS for the verified Level-10 release artifacts."""
from hashlib import sha256
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
MANIFEST = LEVEL / "checks" / "SHA256SUMS"
ROOT_FILES = [
    ".ledger.sha256", "CollatzSurvivorTree16.lean", "README.md",
    "VERIFICATION.md", "ledger.md", "notes.md", "problem.md", "proof.md",
]
EXCLUDED = {
    "checks/SHA256SUMS", "checks/sha256-check.log", "checks/probe.log",
    "work/TreeCountAdapter.lean", "work/TreeCountAdapter.olean",
}
paths = {LEVEL / name for name in ROOT_FILES}
for directory in (LEVEL / "work", LEVEL / "checks"):
    for path in directory.rglob("*"):
        if not path.is_file() or "__pycache__" in path.parts:
            continue
        if path.suffix == ".olean":
            continue
        relative = path.relative_to(LEVEL).as_posix()
        if relative in EXCLUDED:
            continue
        paths.add(path)
for path in sorted(paths):
    if not path.is_file():
        raise SystemExit(f"missing artifact: {path}")
lines = [f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(LEVEL).as_posix()}"
         for path in sorted(paths, key=lambda p: p.relative_to(LEVEL).as_posix())]
temporary = MANIFEST.with_name("SHA256SUMS.tmp")
temporary.write_text("\n".join(lines) + "\n")
temporary.replace(MANIFEST)
print(f"Wrote {len(lines)} checksum entries")
