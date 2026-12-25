#!/usr/bin/env python3
"""Reassemble Level-15 components and verify byte-identical installed source."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

LEVEL = Path(__file__).resolve().parents[1]
INTEGRATION = LEVEL / "work/integration"
MAIN = LEVEL / "CollatzBarrierDynamics.lean"
ASSEMBLED = INTEGRATION / "Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean"
EXPECTED = "d5865436ab7d10e5a94e55dc3a2e61c9f42ed59ade117c30e86d6a923cf5aa7b"

result = subprocess.run([sys.executable, "assemble.py"], cwd=INTEGRATION,
                        check=True, text=True, capture_output=True)
print(result.stdout, end="")
main_bytes = MAIN.read_bytes()
assert main_bytes == ASSEMBLED.read_bytes(), "installed source differs from assembler"
digest = sha256(main_bytes).hexdigest()
assert digest == EXPECTED, (digest, EXPECTED)
subprocess.run(["sha256sum", "-c", "checks/SHA256SUMS"], cwd=INTEGRATION, check=True)
print(f"PASS installed source and 63 integration artifacts: {digest}")
