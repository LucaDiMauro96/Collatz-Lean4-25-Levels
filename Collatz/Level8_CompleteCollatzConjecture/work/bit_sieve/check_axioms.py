#!/usr/bin/env python3
"""Validate completeness and standard dependencies of the Level 8 axiom log."""
from pathlib import Path
import json
import re

LEVEL = Path(__file__).resolve().parents[2]
data = json.loads((LEVEL / "checks" / "bit_sieve" / "declarations.json").read_text())
records = data["declarations"]
log = (LEVEL / "checks" / "bit_sieve" / "axioms.log").read_text()
expected = [r["name"] for r in records]
pattern = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
reports = [(m.group(1), m.group(2) or "") for m in pattern.finditer(log)]
names = [name for name, _ in reports]
if len(names) != len(set(names)):
    raise SystemExit("Duplicate axiom reports")
missing = sorted(set(expected) - set(names))
extra = sorted(set(names) - set(expected))
if missing or extra or len(names) != len(expected):
    raise SystemExit(f"Coverage failure: expected={len(expected)} reports={len(names)} missing={missing} extra={extra}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = set()
for name, deps in reports:
    found = {x.strip() for x in deps.split(",") if x.strip()}
    bad = found - allowed
    if bad:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(bad)}")
    used |= found
for forbidden in ("sorryAx", "admit", "native_decide"):
    if forbidden in log:
        raise SystemExit(f"Forbidden marker: {forbidden}")
summary = {"declarations": len(expected), "reports": len(reports),
           "coverage": f"{len(reports)}/{len(expected)}",
           "allowed_axioms_seen": sorted(used), "unexpected_axioms": [],
           "private_declarations_checked_by_module_build": data.get("private_count", 0)}
(LEVEL / "checks" / "bit_sieve" / "axioms-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(f"PASS: {len(reports)}/{len(expected)} named public declaration reports")
print("PASS: only standard axioms:", ", ".join(sorted(used)))
print(f"PASS: {data.get('private_count', 0)} private declarations also checked by the module build")
