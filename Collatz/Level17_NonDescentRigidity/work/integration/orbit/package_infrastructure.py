#!/usr/bin/env python3
"""Create header-free integration fragments and an honest local manifest."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "OrbitWordInfrastructure.lean"
FRAGMENT = HERE / "OrbitWordInfrastructure.fragment.lean"
GLUE = HERE / "WordCorrectionGlue.fragment.lean"
MANIFEST = HERE / "infrastructure_manifest.json"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    lines = text.splitlines()
    assert lines[0] == "import Mathlib"
    kept = [line for line in lines[1:] if not line.startswith("set_option ")]
    fragment = "\n".join(kept).lstrip() + "\n"
    assert not re.search(r"^import\s|^set_option\s", fragment, re.M)
    assert fragment.count("namespace CollatzNonDescentRigidity") == 1
    assert fragment.count("end CollatzNonDescentRigidity") == 1
    FRAGMENT.write_text(fragment, encoding="utf-8")

    for path in [SOURCE, FRAGMENT, GLUE]:
        body = path.read_text(encoding="utf-8")
        for token in ["sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom"]:
            assert not re.search(rf"\b{token}\b", body), (path.name, token)

    files = [
        SOURCE,
        FRAGMENT,
        GLUE,
        HERE / "audit_infrastructure.py",
        HERE / "audit_infrastructure.json",
        HERE / "audit_word_glue.py",
        HERE / "audit_word_glue.json",
        Path(__file__),
    ]
    manifest = {
        "format": 1,
        "namespace": "CollatzNonDescentRigidity",
        "header": {
            "imports": ["Mathlib"],
            "options": ["warningAsError true", "autoImplicit false"],
        },
        "ordered_local_fragments": [
            {
                "path": FRAGMENT.name,
                "role": "canonical orbit/parity/list base and elementary lemmas",
                "namespace_balanced": True,
            },
            {
                "path": GLUE.name,
                "role": "word-only affine data and shared-word invariance",
                "namespace_balanced": True,
                "requires_from_direction_A": ["cycleCorrection"],
                "requires_from_local_base": [
                    "acceleratedOrbit", "cycleOdds", "parityBit", "parityVector",
                    "parityWord", "parityWord_succ", "parityWord_length",
                    "cycleOdds_eq_count_true",
                ],
            },
        ],
        "duplicates_with_direction_A": [
            "acceleratedStep", "acceleratedOrbit", "cycleOdds",
            "acceleratedOrbit_zero", "acceleratedOrbit_succ", "cycleOdds_zero",
            "cycleOdds_le", "two_mul_acceleratedStep_of_even",
            "two_mul_acceleratedStep_of_odd",
        ],
        "integration_note": "Retain each duplicate once. A and the local base use the same Even-branch cycleOdds recursion and the same odd-step doubling signature `(h : Odd n)`.",
        "verification": {
            "lean_or_lake_invoked": False,
            "kernel_elaboration": "pending coordinator; no success claim",
            "resource_measurement": "not performed; no RSS claim",
            "python_commands": [
                "python3 audit_infrastructure.py",
                "python3 audit_word_glue.py",
                "python3 package_infrastructure.py",
            ],
        },
        "sha256": {path.name: digest(path) for path in files},
    }
    MANIFEST.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "fragment": FRAGMENT.name,
        "fragment_sha256": digest(FRAGMENT),
        "glue_sha256": digest(GLUE),
        "manifest": MANIFEST.name,
        "duplicates_with_A": len(manifest["duplicates_with_direction_A"]),
        "lean_or_lake_invoked": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
