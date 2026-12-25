#!/usr/bin/env python3
"""Package the abstract first-descent component without invoking Lean."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "FirstDescentSearch.lean"
FRAGMENT = HERE / "FirstDescentSearch.fragment.lean"
WRAPPER = HERE / "FirstDescentAccelerated.fragment.lean"
MANIFEST = HERE / "first_descent_manifest.json"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    lines = SOURCE.read_text(encoding="utf-8").splitlines()
    assert lines[0] == "import Mathlib"
    kept = [line for line in lines[1:] if not line.startswith("set_option ")]
    fragment = "\n".join(kept).lstrip() + "\n"
    FRAGMENT.write_text(fragment, encoding="utf-8")
    wrapper = WRAPPER.read_text(encoding="utf-8")
    for name, text in [("generic", fragment), ("wrapper", wrapper)]:
        assert not re.search(r"^import\s|^set_option\s", text, re.M), name
        assert text.count("namespace CollatzNonDescentRigidity.FirstDescent") == 1, name
        assert text.count("end CollatzNonDescentRigidity.FirstDescent") == 1, name
        for token in ["sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom"]:
            assert not re.search(rf"\b{token}\b", text), (name, token)
    files = [SOURCE, FRAGMENT, WRAPPER, HERE / "audit_first_descent.py",
             HERE / "audit_first_descent.json", HERE / "audit_first_descent.log", Path(__file__)]
    manifest = {
        "format": 1,
        "namespace": "CollatzNonDescentRigidity.FirstDescent",
        "header": {"imports": ["Mathlib"], "options": ["warningAsError true", "autoImplicit false"]},
        "ordered_fragments": [
            {"path": FRAGMENT.name, "role": "abstract predicate, uniqueness, least witness, sound and complete ascending search"},
            {"path": WRAPPER.name, "role": "acceleratedOrbit instantiation", "requires": ["canonical acceleratedOrbit", FRAGMENT.name]},
        ],
        "finite_D_relation": "Complements Finite.descentSearch with generic uniqueness, completeness, bounded existence, and exact none characterization; namespaces and declaration names are disjoint.",
        "claims": {"numeric_certificate": False, "global_descent": False, "global_drift": False, "collatz_conjecture": False},
        "verification": {
            "lean_or_lake_invoked": False,
            "kernel_elaboration": "pending coordinator",
            "resource_measurement": "not performed; no RSS claim",
            "commands": ["python3 audit_first_descent.py", "python3 package_first_descent.py"],
        },
        "sha256": {path.name: digest(path) for path in files},
    }
    MANIFEST.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "generic_fragment": FRAGMENT.name,
        "generic_fragment_sha256": digest(FRAGMENT),
        "wrapper_sha256": digest(WRAPPER),
        "manifest": MANIFEST.name,
        "lean_or_lake_invoked": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
