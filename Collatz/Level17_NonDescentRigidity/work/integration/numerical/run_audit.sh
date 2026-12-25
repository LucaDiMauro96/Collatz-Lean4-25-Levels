#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 primary_audit.py 2>&1 | tee primary_audit.log
python3 secondary_residue_audit.py 2>&1 | tee secondary_residue_audit.log
python3 make_manifest.py
sha256sum -c SHA256SUMS | tee hash_check.log
