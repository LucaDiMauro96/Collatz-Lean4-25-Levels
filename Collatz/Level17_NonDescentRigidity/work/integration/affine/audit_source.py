#!/usr/bin/env python3
"""Static release audit; this script intentionally does not invoke Lean/Lake."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "AffineCorrection.lean"


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    lines = text.splitlines()
    imports = [line for line in lines if line.startswith("import ")]
    assert imports == ["import Mathlib"], imports
    assert lines.count("set_option warningAsError true") == 1
    options = [line for line in lines if line.startswith("set_option ")]
    assert options == ["set_option warningAsError true"], options

    forbidden = [
        "sorry", "admit", "native_decide", "opaque", "unsafe", "partial",
        "axiom", "axioms", "kernel-skip", "#print", "#eval", "#reduce",
    ]
    hits = {
        token: [i + 1 for i, line in enumerate(lines) if token in line]
        for token in forbidden
        if any(token in line for line in lines)
    }
    assert not hits, hits

    canonical = [
        "def acceleratedStep (n : ℕ) : ℕ :=",
        "if Even n then n / 2 else (3 * n + 1) / 2",
        "def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n",
        "def cycleOdds (n : ℕ) : ℕ → ℕ",
        "def cycleCorrection (n : ℕ) : ℕ → ℕ",
    ]
    for fragment in canonical:
        assert fragment in text, fragment

    declarations = re.findall(
        r"^(?:@\[simp\] )?(def|theorem) ([A-Za-z0-9_]+)", text, re.MULTILINE
    )
    names = [name for _, name in declarations]
    assert len(names) == len(set(names)), "duplicate declarations"
    required = {
        "two_pow_mul_orbit_eq_three_pow_mul_add_correction",
        "cycleCorrection_pos_iff_cycleOdds_pos",
        "cycleCorrection_eq_sum",
        "cycleCorrection_scaled_bound",
        "cycleCorrection_add_two_pow_bound",
        "cycleCorrection_bound",
        "cycleCorrection_bound_eq_of_oddSuffix",
    }
    assert required <= set(names), required - set(names)
    assert text.count("namespace CollatzNonDescentRigidity") == 1
    assert text.count("end CollatzNonDescentRigidity") == 1

    report = {
        "source": SOURCE.name,
        "sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "lines": len(lines),
        "imports": imports,
        "options": options,
        "forbidden_hits": hits,
        "declaration_count": len(declarations),
        "definitions": [name for kind, name in declarations if kind == "def"],
        "theorems": [name for kind, name in declarations if kind == "theorem"],
        "sealed_source_imports": [],
        "lean_or_lake_invoked": False,
        "scope": "Static audit only; elaboration, warnings, axioms and RSS require coordinator build.",
    }
    (HERE / "source_audit.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
