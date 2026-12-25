#!/usr/bin/env python3
"""Insert the real #print axioms reports into VERIFICATION.md deterministically."""
import json
import re
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
CHECKS = LEVEL / "checks"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
declarations = json.loads((LEVEL / "work" / "axiom-declarations.json").read_text())
log = (CHECKS / "axioms-build.log").read_text()
pattern = re.compile(r"'(.+?)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
reports = {}
order = []
for match in pattern.finditer(log):
    axioms = [] if match.group(3) is None else [
        item.strip() for item in match.group(3).replace("\n", " ").split(",") if item.strip()
    ]
    name = match.group(1)
    assert name not in reports, f"duplicate axiom report: {name}"
    assert not set(axioms) - ALLOWED, (name, axioms)
    reports[name] = axioms
    order.append(name)
expected = [decl["full_name"] for decl in declarations]
assert order == expected, "axiom report order/coverage differs from declarations"
assert "sorryAx" not in log
rows = [
    "| # | Dichiarazione | Tipo | Riga | Assiomi |",
    "|---:|---|---|---:|---|",
]
for index, decl in enumerate(declarations, 1):
    axioms = reports[decl["full_name"]]
    rendered = ", ".join(axioms) if axioms else "—"
    rows.append(
        f"| {index} | `{decl['full_name']}` | {decl['kind']} | {decl['line']} | {rendered} |"
    )
table = "\n".join(rows) + "\n"
(CHECKS / "axiom-table.md").write_text(table)
verification = LEVEL / "VERIFICATION.md"
text = verification.read_text()
start = "<!-- AXIOM_TABLE_START -->"
end = "<!-- AXIOM_TABLE_END -->"
assert text.count(start) == text.count(end) == 1
text = re.sub(
    re.escape(start) + r".*?" + re.escape(end),
    start + "\n" + table + end,
    text,
    flags=re.S,
)
verification.write_text(text)
summary = {
    "status": "PASS",
    "declarations": len(declarations),
    "reports": len(reports),
    "without_axioms": sum(not axioms for axioms in reports.values()),
    "allowed_axioms": sorted(ALLOWED),
    "sorryAx_present": False,
}
(CHECKS / "axioms-summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
print(json.dumps(summary, sort_keys=True))
