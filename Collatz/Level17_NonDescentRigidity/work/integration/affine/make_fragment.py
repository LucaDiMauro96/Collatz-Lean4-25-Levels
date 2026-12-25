#!/usr/bin/env python3
"""Generate the header-free integration fragment from the autonomous source."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
source = (HERE / "AffineCorrection.lean").read_text(encoding="utf-8")
body = source[source.index("/-!") :]
needle = "namespace CollatzNonDescentRigidity\n"
assert body.count(needle) == 1
body = body.replace(needle, needle + "\nopen scoped BigOperators\n", 1)
assert not any(line.startswith(("import ", "set_option ")) for line in body.splitlines())
assert body.count("namespace CollatzNonDescentRigidity") == 1
assert body.count("end CollatzNonDescentRigidity") == 1
(HERE / "AffineCorrection.fragment.lean").write_text(body, encoding="utf-8")
print("Generated AffineCorrection.fragment.lean (header-free, namespace-balanced).")
