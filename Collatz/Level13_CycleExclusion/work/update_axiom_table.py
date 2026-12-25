#!/usr/bin/env python3
"""Insert the complete, real public axiom report into VERIFICATION.md."""
from pathlib import Path
import json
import re

LEVEL = Path(__file__).resolve().parents[1]
OUT = LEVEL / "checks" / "release"
DOCUMENT = LEVEL / "VERIFICATION.md"
START = "<!-- AXIOM_TABLE_START -->"
END = "<!-- AXIOM_TABLE_END -->"
manifest = json.loads((OUT / "declarations.json").read_text())
records = manifest["declarations"]
log = (OUT / "axioms.log").read_text()
pattern = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
reports = {m.group(1): re.sub(r"\s+", " ", m.group(2) or "").strip()
           for m in pattern.finditer(log)}
expected = [record["name"] for record in records]
if set(reports) != set(expected) or len(reports) != len(expected):
    raise SystemExit("Axiom log and declaration manifest differ")
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [
    "| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |",
    "|---:|---|---|---|---:|---|",
]
for index, record in enumerate(records, 1):
    dependencies = {item.strip() for item in reports[record["name"]].split(",") if item.strip()}
    unexpected = dependencies - allowed
    if unexpected:
        raise SystemExit(f"Unexpected axioms for {record['name']}: {unexpected}")
    axioms = reports[record["name"]] or "Nessuno"
    attrs = record.get("attributes", [])
    attributes = ", ".join(f"@[{attr}]" for attr in attrs) if attrs else "—"
    lines.append(f"| {index} | `{record['name']}` | {attributes} | {record['kind']} | "
                 f"{record['line']} | {axioms} |")
table = "\n".join(lines)
text = DOCUMENT.read_text()
if text.count(START) != 1 or text.count(END) != 1:
    raise SystemExit("VERIFICATION.md must contain exactly one axiom-table marker pair")
prefix = text.split(START, 1)[0]
temporary = DOCUMENT.with_name(DOCUMENT.name + ".tmp")
temporary.write_text(f"{prefix}{START}\n{table}\n{END}\n")
temporary.replace(DOCUMENT)
print(f"Inserted {len(records)} verified axiom rows into VERIFICATION.md")
