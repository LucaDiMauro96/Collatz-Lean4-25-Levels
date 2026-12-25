#!/usr/bin/env python3
"""Independent read-only Level22 integrated-source audit; never runs Lean/Lake."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = json.loads((HERE / "audit_results.json").read_text())["gauss"][
    "counts_rebel_and_residue_in_shell"
]
EXPECTED_COUNTS = {
    (int(L), int(k)): value
    for L, row in EXPECTED.items() for k, value in row.items()
}


def code_only(text: str) -> str:
    """Remove nested Lean comments and string contents, retaining newlines."""
    out = []
    i = 0
    block_depth = 0
    in_string = False
    while i < len(text):
        if block_depth:
            if text.startswith("/-", i):
                block_depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                block_depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif in_string:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            elif text[i] == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            block_depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text[i] == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    assert block_depth == 0, "unterminated block comment"
    assert not in_string, "unterminated string"
    return "".join(out)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("sources", nargs="+", type=Path)
    parser.add_argument("--output", type=Path, default=HERE / "integrated_audit.json")
    args = parser.parse_args()

    raw_parts = []
    source_info = []
    for path in args.sources:
        raw = path.read_text()
        raw_parts.append(raw)
        source_info.append({
            "path": str(path),
            "sha256": hashlib.sha256(raw.encode()).hexdigest(),
            "bytes": len(raw.encode()),
        })
    raw = "\n".join(raw_parts)
    code = code_only(raw)
    flat = re.sub(r"\s+", " ", code)

    imports = re.findall(r"(?m)^\s*import\s+([^\s]+)\s*$", code)
    assert imports == ["Mathlib"], imports
    for option in (
        "warningAsError true", "autoImplicit false",
        "maxRecDepth 1000000", "maxHeartbeats 0",
    ):
        assert f"set_option {option}" in code, option

    forbidden = re.compile(
        r"\b(sorry|admit|native_decide|opaque|unsafe|partial|axiom|constant)\b"
        r"|debug\.skipKernelTC|kernel\.checking\s+false|\bλ\b"
    )
    hits = sorted(set(match.group(0) for match in forbidden.finditer(code)))
    assert not hits, hits
    assert "Fin.univ" not in code and "Finset.univ" not in code
    prop_defs = re.findall(
        r"(?m)^\s*(?:noncomputable\s+)?def\s+[^\n:=]+(?:[^\n]|\n(?!\S))*?\bProp\s*:=",
        code,
    )
    assert not prop_defs, prop_defs

    count_pattern = re.compile(
        r"theorem\s+gaussRebelWordNatCount_(\d+)_(\d+)\s*:\s*"
        r"gaussRebelWordNatCount\s+\1\s+\2\s*=\s*(\d+)\s*:=\s*by\s+decide"
    )
    actual_counts = {
        (int(L), int(k)): int(value)
        for L, k, value in count_pattern.findall(code)
    }
    assert len(actual_counts) == 78, len(actual_counts)
    assert actual_counts == EXPECTED_COUNTS

    expected_starts = [1 + 256 * i for i in range(16)]
    actual_starts = []
    for start in expected_starts:
        pattern = (
            f"theorem reachesOneFuel_all_{start}_256 : "
            f"(List.range' {start} 256).all (fun n => reachesOneFuel n 150) = true := by decide"
        )
        assert pattern in flat, pattern
        actual_starts.append(start)
    extra_chunks = re.findall(r"theorem\s+reachesOneFuel_all_(\d+)_256\b", code)
    assert sorted(map(int, extra_chunks)) == expected_starts
    assert actual_starts[-1] + 255 == 4096

    required_theorems = [
        "minimal_counterexample_dichotomy",
        "no_definitive_rebel_branch_of_nonTrapping",
        "no_minimal_counterexample_of_bridge",
        "collatz_reaches_one_of_bridge",
        "reachesOne_of_pos_of_le_4096",
        "minimalCounterexample_4097_le",
        "minimalCounterexample_thirteen_le_size",
        "finiteSupportCompatibilityThrough12",
        "gaussRebelWordSet_nonempty_at_twelve_of_five_le",
    ]
    for name in required_theorems:
        assert re.search(rf"\btheorem\s+{re.escape(name)}\b", code), name
    for name in ("FiniteSupportNonTrapping", "OscillatingNonCompensation"):
        assert re.search(rf"\babbrev\s+{name}\b", code), name
        assert not re.search(rf"\btheorem\s+{name}\b", code), name
    assert "∀ n : ℕ, 1 ≤ n → ReachesOne n" in flat
    assert not re.search(r"(?i)\b(?:global|joint)_\w*consistency\w*\b", code)

    result = {
        "schema": 1,
        "status": "PASS_STATIC_AND_EXACT_DATA_ONLY",
        "sources": source_info,
        "sole_import": "Mathlib",
        "forbidden_constructs": [],
        "monolithic_universe_tokens": [],
        "shell_counts_exact": 78,
        "shell_count_zero_entries": sum(v == 0 for v in actual_counts.values()),
        "shell_count_nonzero_entries": sum(v != 0 for v in actual_counts.values()),
        "fuel_chunks_exact": actual_starts,
        "fuel_per_start": 150,
        "covered_start_range": [1, 4096],
        "required_theorems_present": required_theorems,
        "bridge_predicates_are_abbrev_not_theorems": True,
        "final_reaches_statement_has_positive_premise": True,
        "global_or_joint_consistency_declaration": False,
        "not_checked_by_python": [
            "Lean elaboration and name resolution",
            "zero warnings, including unused simp arguments",
            "kernel axiom dependencies",
            "peak RSS and final-build success",
            "semantic adequacy beyond the checked source/data invariants",
        ],
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
