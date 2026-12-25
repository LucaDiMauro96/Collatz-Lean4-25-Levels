#!/usr/bin/env python3
"""Replace VERIFICATION.md's marked section with the complete real axiom table."""
from pathlib import Path
import json
import re

LEVEL = Path(__file__).resolve().parents[2]
DOCUMENT = LEVEL / "VERIFICATION_SIEVE.md"
START = "<!-- AXIOM_TABLE_START -->"
END = "<!-- AXIOM_TABLE_END -->"
records = json.loads((LEVEL / "checks" / "bit_sieve" / "declarations.json").read_text())["declarations"]
log = (LEVEL / "checks" / "bit_sieve" / "axioms.log").read_text()
pattern = re.compile(
    r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.M)
reports = {m.group(1): re.sub(r"\s+", " ", m.group(2) or "").strip()
           for m in pattern.finditer(log)}
expected = [record["name"] for record in records]
if set(reports) != set(expected) or len(reports) != len(expected):
    raise SystemExit("Axiom log and declaration manifest differ")
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [
    "| # | Declaration | Attributes | Kind | Source line | Axioms |",
    "|---:|---|---|---|---:|---|",
]
for index, record in enumerate(records, 1):
    dependencies = {item.strip() for item in reports[record["name"]].split(",")
                    if item.strip()}
    unexpected = dependencies - allowed
    if unexpected:
        raise SystemExit(f"Unexpected axioms for {record['name']}: {unexpected}")
    axioms = reports[record["name"]] or "None"
    attributes = f"`{record['attributes']}`" if record.get("attributes") else "—"
    lines.append(f"| {index} | `{record['name']}` | {attributes} | {record['kind']} | "
                 f"{record['line']} | {axioms} |")
table = "\n".join(lines)
text = DOCUMENT.read_text()
if text.count(START) != 1 or text.count(END) != 1:
    raise SystemExit("VERIFICATION_SIEVE.md must contain exactly one axiom-table marker pair")
prefix = text.split(START, 1)[0]
DOCUMENT.write_text(f"{prefix}{START}\n{table}\n{END}\n")
print(f"Inserted {len(records)} verified axiom rows into {DOCUMENT.name}")
