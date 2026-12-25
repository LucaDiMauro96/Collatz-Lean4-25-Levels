#!/usr/bin/env python3
"""Freeze hashes and machine-readable status for the integrated release."""
from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def included(path: Path) -> bool:
    rel = path.relative_to(ROOT)
    if any(part in {".scratch", "__pycache__"} for part in rel.parts):
        return False
    if rel.as_posix() in {
            "checks/SHA256SUMS", "checks/release-manifest.json",
            "checks/manifest.log", "checks/checksums-verify.log"}:
        return False
    if rel.parts[0] == "Collatz":
        return path.suffix in {".lean", ".md"}
    if rel.parts[0] == "components":
        return path.suffix == ".lean" and ".pending." not in path.name
    if rel.parts[0] == "data":
        return path.suffix in {".py", ".json", ".csv", ".txt"} or path.name == "SHA256SUMS"
    if rel.parts[0] == "checks":
        return path.suffix in {".json", ".log", ".time", ".txt"}
    return len(rel.parts) == 1 and (path.suffix == ".py" or path.name == "verify.sh")


def main() -> None:
    paths = sorted((path for path in ROOT.rglob("*") if path.is_file() and included(path)),
                   key=lambda path: path.relative_to(ROOT).as_posix())
    records = []
    lines = []
    for path in paths:
        rel = path.relative_to(ROOT).as_posix()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        records.append({"path": rel, "bytes": path.stat().st_size, "sha256": digest})
        lines.append(f"{digest}  {rel}")
    (ROOT / "checks/SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")
    gates = {}
    for name in ["release-gate.json", "finite-certificate-structure.json", "assembly.json"]:
        path = ROOT / "checks" / name
        if path.exists():
            gates[name] = json.loads(path.read_text(encoding="utf-8"))
    version = subprocess.run(["lean", "--version"], check=True, text=True,
                             capture_output=True).stdout.strip()
    manifest = {
        "lean_version": version,
        "file_count": len(records),
        "files": records,
        "gates": gates,
        "scope": "Standalone Level16 components only; no project build and no global drift/Collatz claim.",
    }
    (ROOT / "checks/release-manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"lean_version": version, "file_count": len(records),
                      "release_gate": gates.get("release-gate.json"),
                      "finite_status": gates.get("finite-certificate-structure.json", {}).get("status")},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
