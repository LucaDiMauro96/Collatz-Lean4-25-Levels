#!/usr/bin/env python3
"""Write a deterministic manifest of all Level-17 release artifacts."""
from hashlib import sha256
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
MANIFEST = LEVEL / "checks" / "SHA256SUMS"
EXCLUDED_PARTS = {".scratch", "__pycache__", "oleans"}
paths = []
for path in LEVEL.rglob("*"):
    if not path.is_file():
        continue
    relative = path.relative_to(LEVEL)
    if any(part in EXCLUDED_PARTS for part in relative.parts):
        continue
    if path.suffix == ".olean" or path.name.endswith(".next.lean"):
        continue
    if path.name.endswith(".tmp") or relative.as_posix() == "checks/SHA256SUMS":
        continue
    paths.append(path)
lines = [
    f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(LEVEL).as_posix()}"
    for path in sorted(paths, key=lambda p: p.relative_to(LEVEL).as_posix())
]
temporary = MANIFEST.with_name("SHA256SUMS.tmp")
temporary.write_text("\n".join(lines) + "\n")
temporary.replace(MANIFEST)
print(f"Wrote {len(lines)} checksum entries")
