#!/usr/bin/env python3
"""Hash deterministic audit sources/reports/data, excluding variable run logs."""
from hashlib import sha256
from pathlib import Path

base = Path(__file__).resolve().parent
suffixes = {".py", ".sh", ".md", ".txt", ".csv", ".json"}
paths = sorted(
    (p for p in base.rglob("*") if p.is_file() and p.suffix in suffixes
     and p.name != "SHA256SUMS" and "__pycache__" not in p.parts),
    key=lambda p: p.relative_to(base).as_posix(),
)
with (base / "SHA256SUMS").open("w", encoding="utf-8", newline="\n") as out:
    for path in paths:
        digest = sha256(path.read_bytes()).hexdigest()
        out.write(f"{digest}  {path.relative_to(base).as_posix()}\n")
print(f"wrote SHA256SUMS for {len(paths)} files")
