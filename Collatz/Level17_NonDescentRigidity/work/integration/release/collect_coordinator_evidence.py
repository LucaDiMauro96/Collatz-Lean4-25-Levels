#!/usr/bin/env python3
"""Snapshot coordinator-owned Level 17 logs without running Lean or editing them."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from audit_release import ALLOWED_AXIOMS, diagnostics, parse_axiom_reports

REPO = Path.cwd().parents[2]
LEVEL = REPO / "Collatz/Level17_NonDescentRigidity"
COMPONENTS = {
    "A": ("component-A", REPO / ".ultramath/smy0fiec6/m1/AffineCorrection.lean"),
    "C": ("component-C", REPO / ".ultramath/smy0fiec6/m7/NonDescentCore.lean"),
    "F_repaired": ("component-F-repaired", REPO / ".ultramath/smy0fiec6/m3/OrbitWordInfrastructure.lean"),
    "D_repaired": ("component-D-repaired", REPO / ".ultramath/smy0fiec6/m4/generated/FiniteDescentCertificate.lean"),
}


def sha(path: Path) -> str | None:
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def main() -> None:
    report = {
        "scope": "READ_ONLY_COORDINATOR_LOG_SNAPSHOT_NOT_AN_M6_BUILD",
        "m6_lean_or_lake_invoked": False,
        "components": {},
        "axiom_logs": {},
        "resource_gate_note": (
            "These are component process measurements, not an import-only baseline and not "
            "a final-module measurement. Values above 5 GB are reported without adjustment."
        ),
    }
    for name, (stem, source) in COMPONENTS.items():
        log = LEVEL / f"checks/{stem}.log"
        time = LEVEL / f"checks/{stem}.time"
        log_text = log.read_text(encoding="utf-8") if log.exists() else ""
        time_text = time.read_text(encoding="utf-8") if time.exists() else ""
        status = re.search(r"^[ \t]*Exit status:\s*(\d+)\s*$", time_text, re.M)
        rss = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", time_text)
        elapsed = re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*([^\n]+)", time_text)
        rss_bytes = int(rss.group(1)) * 1024 if rss else None
        report["components"][name] = {
            "source": str(source.relative_to(REPO)),
            "source_sha256_at_snapshot": sha(source),
            "source_newer_than_log": (
                source.exists() and log.exists() and source.stat().st_mtime > log.stat().st_mtime),
            "log": str(log.relative_to(REPO)),
            "log_sha256": sha(log),
            "time_sha256": sha(time),
            "exit_status": int(status.group(1)) if status else None,
            "diagnostics": diagnostics(log_text),
            "elapsed": elapsed.group(1).strip() if elapsed else None,
            "maximum_rss_kib": int(rss.group(1)) if rss else None,
            "maximum_rss_bytes": rss_bytes,
            "maximum_rss_lt_5GB_decimal": rss_bytes < 5_000_000_000 if rss_bytes is not None else None,
        }
    for name, filename in (("A", "component-A-axioms.log"), ("D_key", "component-D-key-axioms.log")):
        path = LEVEL / "checks" / filename
        text = path.read_text(encoding="utf-8") if path.exists() else ""
        reports = parse_axiom_reports(text) if text else {}
        nonstandard = {n: [a for a in xs if a not in ALLOWED_AXIOMS]
                       for n, xs in reports.items() if any(a not in ALLOWED_AXIOMS for a in xs)}
        report["axiom_logs"][name] = {
            "path": str(path.relative_to(REPO)),
            "sha256": sha(path),
            "report_count": len(reports),
            "nonstandard": nonstandard,
        }
    final_source = LEVEL / "CollatzNonDescentRigidity.lean"
    report["coordinator_final_module"] = {
        "path": str(final_source.relative_to(REPO)),
        "exists_at_snapshot": final_source.exists(),
        "sha256": sha(final_source),
    }
    out = Path("checks/coordinator-evidence.json")
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
