#!/usr/bin/env python3
"""Generate the Level 18 SHA256SUMS from a deterministic explicit file list."""
import argparse
import hashlib
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    names = (LEVEL / "checks" / "manifest-files.txt").read_text().splitlines()
    assert names == sorted(set(names)), "manifest file list is not sorted and unique"
    lines = []
    for name in names:
        assert name and not name.startswith("/") and ".." not in Path(name).parts
        path = ROOT / name
        assert path.is_file(), f"missing release file: {name}"
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        lines.append(f"{digest}  {name}\n")
    args.out.write_text("".join(lines))


if __name__ == "__main__":
    main()
