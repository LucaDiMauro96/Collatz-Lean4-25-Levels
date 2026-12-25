#!/usr/bin/env python3
"""Assemble the frozen Level-9 base, canonical adapters and countermodels."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
BASE = LEVEL / "work" / "components" / "CollatzResidueSieve256Base.lean"
EXTRA = LEVEL / "work" / "ApiExtra.lean"
COUNTERMODELS = LEVEL / "work" / "Countermodels.lean"
OUTPUT = LEVEL / "CollatzResidueSieve256.lean"

base = BASE.read_text()
extra = EXTRA.read_text()
countermodels = COUNTERMODELS.read_text()
countermodels = re.sub(r"(?m)^import\s+\S+\s*\n", "", countermodels, count=1)
countermodels = re.sub(r"(?m)^#print\s+axioms\s+.*\n", "", countermodels)
result = base.rstrip() + "\n\n" + extra.strip() + "\n\n" + countermodels.strip() + "\n"
temporary = OUTPUT.with_name(OUTPUT.name + ".tmp")
temporary.write_text(result)
temporary.replace(OUTPUT)
print(f"Wrote {OUTPUT} ({len(result.splitlines())} lines)")
