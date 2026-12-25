#!/usr/bin/env python3
"""Report measured baseline/final RSS without inventing a certificate-only RSS."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path


def measurement(path: Path) -> dict:
    text = path.read_text(encoding="utf-8")
    match = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", text)
    if not match:
        raise SystemExit(f"no maximum RSS field in {path}")
    status = re.search(r"^[ \t]*Exit status:\s*(\d+)\s*$", text, re.M)
    kib = int(match.group(1))
    return {
        "log": str(path),
        "kib": kib,
        "bytes": kib * 1024,
        "lt_5GB_decimal": kib * 1024 < 5_000_000_000,
        "lt_5GiB": kib * 1024 < 5 * 1024**3,
        "exit_status": int(status.group(1)) if status else None,
    }


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--baseline-time", type=Path, required=True)
    p.add_argument("--final-time", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    baseline = measurement(args.baseline_time)
    final = measurement(args.final_time)
    report = {
        "baseline_import_mathlib": baseline,
        "final_module": final,
        "observed_final_minus_baseline_bytes": final["bytes"] - baseline["bytes"],
        "warning": "The difference is descriptive, not a certificate-only maximum RSS measurement.",
        "release_gate_uses": "final_module.bytes < 5000000000",
        "lean_invoked_by_this_report": False,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
