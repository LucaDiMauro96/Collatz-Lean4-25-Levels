#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if ps -C lean -o pid= | grep -q '[0-9]'; then
  echo 'refusing concurrent finite replay: another Lean process is active' >&2
  ps -C lean -o pid,etime,pcpu,rss,args >&2
  exit 75
fi
SOURCE=Collatz/Level15_MultiStepBarrierDynamics/FiniteC13.lean
sha256sum "$SOURCE" > checks/finite-c13-replay-source.sha256
set +e
/usr/bin/time -f 'ELAPSED=%e MAXRSS_KB=%M EXIT=%x' nice -n 10 lean "$SOURCE" > checks/finite-c13-build.log 2>&1
status=$?
set -e
cat checks/finite-c13-build.log
if [ "$status" -ne 0 ]; then exit "$status"; fi
python3 - <<'PY'
import json
from pathlib import Path
p = Path('status.json')
s = json.loads(p.read_text())
s['finiteModule']['localReplay'] = 'VERIFIED'
p.write_text(json.dumps(s, indent=2) + '\n')
PY
python3 audit_finite_certificate.py > checks/finite-structure.stdout
python3 siege_gate.py > checks/siege-gate.stdout
cat checks/siege-gate.stdout
