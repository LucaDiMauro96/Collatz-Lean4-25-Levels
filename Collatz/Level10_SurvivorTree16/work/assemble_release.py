#!/usr/bin/env python3
"""Assemble the Level-10 release from frozen, independently checked components."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
PARTS = [
    LEVEL / "work" / "components" / "IntegratedBase.lean",
    LEVEL / "work" / "components" / "SurvivorTree16Table.lean",
    LEVEL / "work" / "KernelApiAdapter.lean",
    LEVEL / "work" / "components" / "AuditCounterexamples.lean",
]
OUTPUT = LEVEL / "CollatzSurvivorTree16.lean"

texts = []
for index, path in enumerate(PARTS):
    text = path.read_text()
    if index:
        text = re.sub(r"(?m)^import\s+\S+\s*\n", "", text)
    text = re.sub(r"(?m)^#print\s+axioms\s+.*\n", "", text)
    texts.append(text.strip())
result = "\n\n".join(texts) + "\n"
temporary = OUTPUT.with_name(OUTPUT.name + ".tmp")
temporary.write_text(result)
temporary.replace(OUTPUT)
print(f"Wrote {OUTPUT} ({len(result.splitlines())} lines)")
