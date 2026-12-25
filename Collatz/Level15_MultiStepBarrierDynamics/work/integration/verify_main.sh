#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 assemble.py > checks/assembly.log
SOURCE=Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean
sha256sum "$SOURCE" > checks/main-replay-source.sha256
set +e
/usr/bin/time -f 'ELAPSED=%e MAXRSS_KB=%M EXIT=%x' nice -n 10 lean "$SOURCE" > checks/build.log 2>&1
status=$?
set -e
cat checks/build.log
if [ "$status" -ne 0 ]; then exit "$status"; fi
python3 audit_release.py > checks/audit-release.stdout
python3 independent_audit.py > checks/independent-numerical.stdout
python3 audit_finite_certificate.py > checks/finite-structure.stdout
python3 siege_gate.py > checks/siege-gate.stdout
cat checks/siege-gate.stdout
