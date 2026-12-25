#!/usr/bin/env python3
"""Run exactly one real Lean build with honest logs; coordinator use only.

The research swarm must not run this script. It never invokes Lake and never
writes outside the explicitly selected output directory. The source is read,
not modified. stdout/stderr are kept separate: Lean diagnostics and #print
axioms go to build.log; /usr/bin/time diagnostics and RSS go to time.log.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("source", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--lean", default="lean")
    args = p.parse_args()
    source = args.source.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    data = source.read_bytes()
    command = ["/usr/bin/time", "-v", "nice", "-n", "10", args.lean, str(source)]
    started = datetime.now(timezone.utc).isoformat()
    with (out / "build.log").open("w", encoding="utf-8") as stdout, \
         (out / "time.log").open("w", encoding="utf-8") as stderr:
        completed = subprocess.run(command, stdout=stdout, stderr=stderr, check=False)
    meta = {
        "source": str(source),
        "source_sha256": hashlib.sha256(data).hexdigest(),
        "command": command,
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "lean_invoked": True,
        "lake_invoked": False,
        "exit_status": completed.returncode,
    }
    (out / "build-meta.json").write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(meta, indent=2, sort_keys=True))
    raise SystemExit(completed.returncode)


if __name__ == "__main__":
    main()
