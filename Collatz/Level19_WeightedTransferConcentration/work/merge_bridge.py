#!/usr/bin/env python3
"""Deduplicate the standalone bridge against the integrated ABP source."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
abp = (ROOT / "IntegrationABP.lean").read_text()
bridge = (ROOT / "BridgeStandalone.lean").read_text()
bridge = bridge[bridge.index("namespace CollatzWeightedTransfer"):]
declaration = re.compile(r"^[ \t]*(?:@\[[^\n]+\]\s*)?(?:private\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)", re.M)
anchor = re.compile(r"^(?=/--|@\[|namespace\b|end\b|open\b|set_option\b|(?:private\s+)?(?:theorem|lemma|def|abbrev)\b)", re.M)
a_names = set(declaration.findall(abp))
removed = []
keep = []
position = 0
for match in list(declaration.finditer(bridge)):
    name = match.group(1)
    if name not in a_names:
        continue
    start = match.start()
    doc = bridge.rfind("/--", 0, start)
    if doc >= 0:
        close = bridge.find("-/", doc, start)
        if close >= 0 and not bridge[close + 2:start].strip():
            start = doc
    next_anchor = anchor.search(bridge, match.end())
    end = next_anchor.start() if next_anchor else len(bridge)
    keep.append(bridge[position:start])
    removed.append(name)
    position = end
keep.append(bridge[position:])
filtered = "".join(keep)
remaining = set(declaration.findall(filtered))
overlap = sorted(a_names & remaining)
assert not overlap, f"unremoved duplicates: {overlap}"
assert len(removed) == 18, removed
(ROOT / "BridgeDeduplicated.inc.lean").write_text(filtered)
(ROOT / "IntegrationABPD.lean").write_text(abp + "\n\n" + filtered)
print("removed:", ", ".join(removed))
print("bridge declarations retained:", len(set(declaration.findall(filtered))))
