#!/usr/bin/env python3
"""Static source/API audit. This script never invokes Lean or Lake."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import resource
import time

ROOT = Path(__file__).resolve().parent
STANDALONE = ROOT / "EdgeArithmetic.lean"
FRAGMENT = ROOT / "Counterexamples.inc.lean"
BANNED = (
    "sorry", "admit", "native_decide", "opaque", "unsafe", "partial",
    "axiom", "implemented_by", "extern", "set_option debug.skipKernelTC",
)


def strip_lean(text: str) -> str:
    """Remove nested block comments, line comments and strings for token scans."""
    out: list[str] = []
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_string:
            if text[i] == "\\" and i + 1 < len(text):
                i += 2
            elif text[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            in_string = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0 and not in_string
    return "".join(out)


def namespaces(code: str) -> list[str]:
    stack: list[str] = []
    for line in code.splitlines():
        m = re.match(r"\s*namespace\s+([A-Za-z0-9_'.]+)\s*$", line)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r"\s*end\s+([A-Za-z0-9_'.]+)\s*$", line)
        if m:
            assert stack and stack[-1] == m.group(1), (stack, m.group(1))
            stack.pop()
    assert not stack, stack
    return stack


def declarations(code: str) -> list[str]:
    return re.findall(r"(?m)^\s*(?:@\[[^\n]*\]\s*)?(?:theorem|def)\s+([A-Za-z0-9_'.]+)", code)


def audit_file(path: Path, fragment: bool) -> dict[str, object]:
    text = path.read_text(encoding="utf-8")
    code = strip_lean(text)
    namespaces(code)
    imports = re.findall(r"(?m)^\s*import\s+([^\s]+)\s*$", code)
    options = re.findall(r"(?m)^\s*set_option\s+([^\n]+)$", code)
    if fragment:
        assert imports == []
        assert options == []
    else:
        assert imports == ["Mathlib"]
        assert options == ["warningAsError true"]
    found = [token for token in BANNED if re.search(r"(?<![A-Za-z0-9_])" + re.escape(token) + r"(?![A-Za-z0-9_])", code)]
    assert not found, found
    assert "#print" not in code and "#eval" not in code and "#reduce" not in code
    decls = declarations(code)
    assert len(decls) == len(set(decls))
    if fragment:
        for canonical in ("acceleratedStep", "acceleratedOrbit", "cycleOdds", "cycleCorrection"):
            assert canonical not in decls
    ordinary_decide = len(re.findall(r"(?<![A-Za-z0-9_])decide(?![A-Za-z0-9_])", code))
    return {
        "file": path.name,
        "bytes": len(text.encode("utf-8")),
        "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
        "imports": imports,
        "set_options": options,
        "declarations": decls,
        "declaration_count": len(decls),
        "ordinary_decide_tokens": ordinary_decide,
        "banned_tokens_found": found,
        "namespace_balance": "pass",
        "comment_string_stripped_token_scan": "pass",
        "lean_invoked": False,
    }


def main() -> None:
    started = time.perf_counter()
    reports = [audit_file(STANDALONE, False), audit_file(FRAGMENT, True)]
    # Hash binding to the mathematical audit's three source hashes.
    edge = json.loads((ROOT / "edge_audit.json").read_text(encoding="utf-8"))
    for report in reports:
        if report["file"] in edge["source_hashes_sha256"]:
            assert report["sha256"] == edge["source_hashes_sha256"][report["file"]]
    result = {
        "schema": "level17-edge-source-audit-v1",
        "status": "static-pass-not-a-compile",
        "files": reports,
        "external_api_findings": [
            {
                "source": "../m7/NonDescentCore.lean (at audit time)",
                "declarations": ["ratio_le_iff_le_of_affine", "ratio_lt_iff_lt_of_affine"],
                "issue": "direct use of mul_{le,lt}_mul_iff_left₀ has p*n versus n*p factor order",
                "repair": "simpa [mul_comm] using the iff theorem, or use the matching right-factor lemma",
                "mathematical_statement_valid": True,
            }
        ],
        "reference_declarations_checked": {
            "Nat.sub_le_of_le_add": "{a b c : ℕ} → a ≤ c + b → a - b ≤ c",
            "Nat.le_sub_of_add_le": "{a b c : ℕ} → a + b ≤ c → a ≤ c - b",
            "Nat.le_div_iff_mul_le": "0 < k → (x ≤ y / k ↔ x * k ≤ y)",
            "Nat.mul_lt_mul_left": "0 < a → (a * b < a * c ↔ b < c)",
            "mul_le_mul_iff_left₀": "0 < a → (b * a ≤ c * a ↔ b ≤ c)",
            "mul_lt_mul_iff_left₀": "0 < a → (b * a < c * a ↔ b < c)",
            "mul_left_cancel₀": "a ≠ 0 → a * b = a * c → b = c",
            "div_le_div_iff_of_pos_right": "0 < c → (a / c ≤ b / c ↔ a ≤ b)",
            "div_lt_div_iff_of_pos_right": "0 < c → (a / c < b / c ↔ a < b)",
        },
        "limitations": [
            "No Lean or Lake process was invoked; elaboration and warnings remain for the coordinator.",
            "The standalone generic file duplicates C theory and is for independent audit only.",
            "Counterexamples.inc.lean is the intended integration fragment.",
            "Static scans are not kernel checks.",
        ],
    }
    (ROOT / "source_audit.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    for report in reports:
        print(
            f"PASS {report['file']}: {report['declaration_count']} declarations, "
            f"sha256={report['sha256']}, ordinary_decide={report['ordinary_decide_tokens']}"
        )
    print("PASS external API factor-order audit recorded in source_audit.json")
    print("STATIC PASS ONLY: no Lean or Lake process was invoked")
    print(f"elapsed_seconds={time.perf_counter() - started:.6f}")
    print(f"max_rss_kib={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}")


if __name__ == "__main__":
    main()
