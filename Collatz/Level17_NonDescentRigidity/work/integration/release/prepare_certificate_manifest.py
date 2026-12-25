#!/usr/bin/env python3
"""Derive m6's release-gate manifest from D's actual ordinary-decide chunks."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

from lean_audit import audit_certificate_manifest, sanitize_lean

CHUNK_RE = re.compile(
    r"\btheorem\s+([A-Za-z0-9_']+)\s*:\s*"
    r"descentChunkCertified\s+([0-9]+)\s+([0-9]+)\s*=\s*true\s*:=\s*by\s+decide\b"
)


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path,
                   default=Path("../m4/generated/FiniteDescentComponent.inc.lean"))
    p.add_argument("--out", type=Path, default=Path("checks/certificate-manifest.json"))
    args = p.parse_args()
    raw = args.source.read_bytes()
    text = raw.decode("utf-8")
    clean = sanitize_lean(text)
    chunks = []
    for match in CHUNK_RE.finditer(clean):
        name, start, length = match.group(1), int(match.group(2)), int(match.group(3))
        chunks.append({
            "start": start,
            "length": length,
            "theorem": f"CollatzNonDescentRigidity.Finite.{name}",
            "method": "ordinary_decide",
        })
    chunks.sort(key=lambda chunk: chunk["start"])
    starts = [chunk["start"] for chunk in chunks]
    if len(starts) != len(set(starts)):
        raise SystemExit("duplicate chunk starts")
    lower = min(starts) if starts else None
    upper = max(chunk["start"] + chunk["length"] for chunk in chunks) if chunks else None
    report = {
        "lower": lower,
        "upper": upper,
        "chunks": chunks,
        "source": str(args.source),
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "derivation": "theorem declarations parsed from sanitized Lean source",
        "lean_invoked": False,
    }
    failures = audit_certificate_manifest(report)
    if failures:
        raise SystemExit("invalid generated certificate: " + "; ".join(failures))
    if len(chunks) != 16:
        raise SystemExit(f"expected exactly 16 generated chunks, got {len(chunks)}")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"pass": True, "out": str(args.out), "chunks": len(chunks),
                      "inputs": sum(chunk["length"] for chunk in chunks),
                      "max_chunk": max(chunk["length"] for chunk in chunks),
                      "source_sha256": report["source_sha256"]}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
