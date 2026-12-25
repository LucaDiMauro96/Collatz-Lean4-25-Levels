#!/usr/bin/env bash
set -euo pipefail

# Run from .ultramath/smy0ap7pj/m7. Exactly one targeted Lean compilation;
# no Lake command and no project source is touched.
python3 assemble.py > checks/assembly.log
before=$(sha256sum Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean | cut -d' ' -f1)
python3 assemble.py > .scratch/assembly-replay.json
after=$(sha256sum Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean | cut -d' ' -f1)
test "$before" = "$after"
cmp .scratch/assembly-replay.json checks/assembly.log
{
  printf 'idempotent=true\nsha256=%s\n' "$after"
  printf 'assembly_log_replay_identical=true\n'
} > checks/idempotence.log

set +e
/usr/bin/time -v nice -n 10 lean \
  Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean \
  > checks/build.log 2> checks/build.time
status=$?
set -e
if [ "$status" -ne 0 ]; then
  cat checks/build.log
  cat checks/build.time
  exit "$status"
fi
python3 audit_release.py > checks/release-gate.log
python3 audit_finite_certificate.py > checks/finite-certificate-structure.log

# Exact-integer independent numerical replays (no Lean/native evaluation).
python3 data/audit_growth.py > checks/growth-audit.log
python3 independent_audit_G.py > checks/independent-G.log
python3 audit_reg.py --out data/reg_audit > checks/reg-audit-replay.log
(cd data && python3 audit_structural.py) > checks/structural-audit.log
(cd data && python3 prefix_audit.py) > checks/prefix-audit.log
(cd data && python3 verify_prefix_audit.py) > checks/prefix-independent.log

cat checks/release-gate.json
cat checks/idempotence.log
sha256sum data/reg_audit/first_drops.csv data/StructuralAudit.json \
  data/prefix_growth_audit.json
