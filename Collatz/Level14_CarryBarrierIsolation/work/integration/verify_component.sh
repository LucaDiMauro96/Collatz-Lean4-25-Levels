#!/usr/bin/env bash
# Replay one autonomous component, then audit every public declaration's axioms.
# No Lake invocation and no project source writes are performed.
set -euo pipefail

if [[ $# -ne 3 ]]; then
  echo "usage: $0 SOURCE MODULE OUT_DIR" >&2
  exit 2
fi
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$ROOT"
SOURCE=$1
MODULE=$2
OUT=$3
mkdir -p "$OUT" .scratch

python3 audit_release.py "$SOURCE" --module "$MODULE" --out "$OUT" \
  >"$OUT/source-audit.log" 2>&1

# A per-integration lock prevents accidental concurrent Lean runs by this script.
exec 9>.scratch/lean-component.lock
flock 9

run_lean() {
  local log=$1
  shift
  if ! nice -n 10 "$@" >"$log" 2>&1; then
    cat "$log" >&2
    return 1
  fi
  if rg -n '(^|[[:space:]])(warning|error)(\[|:)' "$log"; then
    echo "diagnostic found in $log" >&2
    return 1
  fi
}

OLEANS=$OUT/oleans
mkdir -p "$OLEANS"
run_lean "$OUT/build.log" lean -o "$OLEANS/$MODULE.olean" "$SOURCE"

# The generated file imports only the just-built module.  Prepending this
# component's output directory avoids resolving any project module of the same name.
run_lean "$OUT/axioms.log" env LEAN_PATH="$ROOT/$OLEANS:${LEAN_PATH}" \
  lean "$OUT/Axioms.lean"
python3 audit_release.py "$SOURCE" --module "$MODULE" --out "$OUT" \
  --check-log "$OUT/axioms.log" >>"$OUT/source-audit.log" 2>&1
sha256sum "$SOURCE" "$OUT/Axioms.lean" >"$OUT/SHA256SUMS"
cat "$OUT/source-audit.log"
printf 'PASS compile: zero errors/warnings; logs: %s and %s\n' \
  "$OUT/build.log" "$OUT/axioms.log"
