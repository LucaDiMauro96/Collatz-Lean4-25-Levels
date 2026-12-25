#!/usr/bin/env python3
"""Reassemble the frozen components and require byte-identical installed source."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

LEVEL = Path(__file__).resolve().parents[1]
INTEGRATION = LEVEL / "work" / "integration"
MAIN = LEVEL / "CollatzCarryBarrier.lean"
ASSEMBLED = INTEGRATION / "results/Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean"

result = subprocess.run(
    [sys.executable, "assemble_release.py"], cwd=INTEGRATION,
    check=True, text=True, capture_output=True,
)
print(result.stdout, end="")
main_bytes = MAIN.read_bytes()
if main_bytes != ASSEMBLED.read_bytes():
    raise SystemExit("Installed source differs from the freshly assembled source")
digest = sha256(main_bytes).hexdigest()
manifest = json.loads((INTEGRATION / "results/integration-manifest.json").read_text())
if digest != manifest["output_sha256"]:
    raise SystemExit("Installed hash differs from integration manifest")
subprocess.run(["sha256sum", "-c", "data/SHA256SUMS"], cwd=INTEGRATION, check=True)
print(f"PASS installed source is byte-identical: {digest}")
