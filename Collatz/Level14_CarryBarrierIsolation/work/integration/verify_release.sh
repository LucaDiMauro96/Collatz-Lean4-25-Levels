#!/usr/bin/env bash
# Reassemble and verify only the Level-14 integration directory; never run Lake.
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$ROOT"
SOURCE=results/Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean
mkdir -p results checks/release .scratch

python3 -m py_compile audit_release.py audit_finite_certificate.py assemble_release.py siege_gate.py
bash -n verify_component.sh
python3 test_audit_release.py >checks/release/audit-unit-tests.log 2>&1
sha256sum -c data/SHA256SUMS >checks/release/data-sha256.log
python3 assemble_release.py >results/assembly.log
python3 audit_finite_certificate.py "$SOURCE" data/all_starts.csv \
  --out checks/release/chunk-structure.json \
  --extra-decide acceleratedStep_pos=2 >checks/release/chunk-structure.log

if pgrep -x lean >/dev/null; then
  echo 'Refusing to start a concurrent Lean check; rerun when pgrep -x lean is empty.' >&2
  pgrep -a -x lean >&2
  exit 1
fi
/usr/bin/time -f 'verify_wall=%e maxrss_kb=%M' -o checks/release/verify.time \
  ./verify_component.sh "$SOURCE" CollatzCarryBarrier checks/release \
  >checks/release/replay.log 2>&1

sha256sum "$SOURCE" results/integration-manifest.json \
  audit_release.py audit_finite_certificate.py assemble_release.py siege_gate.py \
  verify_component.sh verify_release.sh >results/SHA256SUMS
python3 siege_gate.py >checks/release/siege-gate.log
cat checks/release/replay.log
cat checks/release/verify.time
cat checks/release/siege-gate.log
