#!/usr/bin/env python3
"""Fail-closed structural/data audit for the Level-14 chunked certificate.

This does not treat the CSV as a proof.  It checks that the Lean file contains
exactly the CSV witness list, that consecutive 128--256-entry chunks cover every
start precisely once, and that ordinary `decide` occurs only in the per-row
checker, individual chunks, and the six explicit numerical anchors.
"""
from __future__ import annotations

import argparse
import ast
import csv
import hashlib
import json
from pathlib import Path
import re
import sys

from audit_release import DECL_RE, strip_comments_and_strings

CHUNK_RE = re.compile(
    r"^def (chunk\d{3}) : List Nat :=\s*"
    r"(\[[^\]]*\])\s*"
    r"^theorem \1_check : checkChunk (\d+) \1 = true := by\s*"
    r"^  decide\s*$", re.M)
EXPECTED_OTHER_DECIDE = {
    "checkChunk", "test_19", "test_27", "test_850",
    "warning_19_k8", "warning_35_k3", "warning_850_k3",
}
MANDATORY = {
    "test_19", "test_27", "test_850",
    "warning_19_k8", "warning_35_k3", "warning_850_k3",
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decide_declarations(code: str) -> list[str]:
    """Associate every decide token outside comments/strings with its declaration."""
    result: list[str] = []
    current: str | None = None
    for raw in code.splitlines():
        line = raw.strip()
        match = DECL_RE.match(line)
        if match:
            current = match.group("name")
        if re.search(r"(?<![A-Za-z0-9_])decide(?![A-Za-z0-9_])", line):
            if current is None:
                raise ValueError(f"decide outside a named declaration: {raw}")
            result.append(current)
    return result


def audit(source: Path, csv_path: Path,
          extra_decide: dict[str, int] | None = None) -> dict:
    extra_decide = extra_decide or {}
    if set(extra_decide) & EXPECTED_OTHER_DECIDE or any(
            count < 1 for count in extra_decide.values()):
        raise ValueError(f"invalid extra decide inventory: {extra_decide}")
    code = strip_comments_and_strings(source.read_text())
    matches = list(CHUNK_RE.finditer(code))
    defs = re.findall(r"(?m)^def (chunk\d{3}) : List Nat :=", code)
    checks = re.findall(r"(?m)^theorem (chunk\d{3})_check\b", code)
    if len(matches) != len(defs) or len(matches) != len(checks):
        raise ValueError(
            f"unparsed chunk data/proof: defs={len(defs)} checks={len(checks)} "
            f"matched={len(matches)}")
    expected_names = [f"chunk{i:03d}" for i in range(len(matches))]
    if [m.group(1) for m in matches] != expected_names:
        raise ValueError("chunk names are not consecutive from chunk000")
    if sorted(checks) != expected_names:
        raise ValueError("chunk check names do not match chunk data")

    chunks: list[dict] = []
    start = 3
    for match in matches:
        name = match.group(1)
        values = ast.literal_eval(match.group(2))
        if (not isinstance(values, list) or
                any(type(value) is not int for value in values)):
            raise ValueError(f"{name}: data is not a flat integer list")
        if not 128 <= len(values) <= 256:
            raise ValueError(f"{name}: illegal length {len(values)}")
        if any(value < 1 for value in values):
            raise ValueError(f"{name}: nonpositive witness time")
        if int(match.group(3)) != start:
            raise ValueError(
                f"{name}: gap/overlap, expected start {start}, got {match.group(3)}")
        chunks.append({"name": name, "start": start, "values": values})
        start += len(values)
    if start != 16384 or sum(len(c["values"]) for c in chunks) != 16381:
        raise ValueError(f"range coverage ends at {start}, not 16384")
    sizes = [len(c["values"]) for c in chunks]
    if max(sizes) - min(sizes) > 1:
        raise ValueError(f"unbalanced chunk sizes: {min(sizes)}..{max(sizes)}")

    all_match = re.search(
        r"def allChunks : List \(List Nat\) :=\s*\[(.*?)\]", code, re.S)
    if not all_match:
        raise ValueError("missing allChunks")
    all_names = re.findall(r"chunk\d{3}", all_match.group(1))
    if all_names != expected_names:
        raise ValueError("allChunks order/coverage differs from chunk declarations")

    with csv_path.open(newline="") as handle:
        rows = list(csv.DictReader(handle))
    if len(rows) != 16381:
        raise ValueError(f"CSV has {len(rows)} rows, expected 16381")
    if [int(row["n"]) for row in rows] != list(range(3, 16384)):
        raise ValueError("CSV does not cover exactly n=3..16383 in order")
    csv_times = [int(row["earliest_drop_k"]) for row in rows]
    lean_times = [value for chunk in chunks for value in chunk["values"]]
    if lean_times != csv_times:
        bad = next(i for i, (a, b) in enumerate(zip(lean_times, csv_times), 3)
                   if a != b)
        raise ValueError(f"Lean/CSV witness mismatch at n={bad}")
    for row, k in zip(rows, lean_times):
        n = int(row["n"])
        bound = 15 * n.bit_length()  # Nat.size n = bit_length for n>0.
        if int(row["K"]) != bound or not 1 <= k <= bound:
            raise ValueError(f"bad time bound at n={n}: k={k}, K={row['K']}")

    decides = decide_declarations(code)
    chunk_decides = [name + "_check" for name in expected_names
                     if name + "_check" in decides]
    if chunk_decides != [name + "_check" for name in expected_names]:
        raise ValueError("not every chunk has exactly one classified decide proof")
    if any(decides.count(name + "_check") != 1 for name in expected_names):
        raise ValueError("duplicate decide token in a chunk proof")
    other = sorted(set(decides) - set(chunk_decides))
    expected_other = EXPECTED_OTHER_DECIDE | set(extra_decide)
    if set(other) != expected_other:
        raise ValueError(f"unexpected/non-chunk decide declarations: {other}")
    for name in other:
        expected_count = extra_decide.get(name, 1)
        if decides.count(name) != expected_count:
            raise ValueError(
                f"{name}: decide count {decides.count(name)}, expected {expected_count}")
    if not MANDATORY.issubset(set(re.findall(
            r"(?m)^theorem ([A-Za-z0-9_']+)\b", code))):
        raise ValueError("missing mandatory explicit numerical theorem")
    if "theorem all_chunks_valid" not in code or "checkChunk_sound" not in code:
        raise ValueError("chunk soundness composition is missing")
    if "theorem finite_barrier_contraction_below_16384" not in code:
        raise ValueError("finite contraction theorem is missing")

    return {
        "source": str(source), "source_sha256": sha256(source),
        "csv": str(csv_path), "csv_sha256": sha256(csv_path),
        "coverage": {"first": 3, "past_last": 16384, "entries": 16381,
                     "contiguous_without_overlap": True},
        "chunks": len(chunks),
        "chunk_size_histogram": {str(size): sizes.count(size) for size in sorted(set(sizes))},
        "balanced": True,
        "allChunks_order_checked": True,
        "lean_times_equal_csv_earliest_drop_times": True,
        "time_bounds_checked_from_nat_size": True,
        "ordinary_chunk_decide_proofs": len(chunk_decides),
        "other_single_row_or_anchor_decide_declarations": other,
        "other_decide_token_counts": {name: decides.count(name) for name in other},
        "global_decide_in_composition_or_final_theorem": False,
        "mandatory_lean_anchors": sorted(MANDATORY),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("csv", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--extra-decide", action="append", default=[], metavar="NAME=COUNT",
                        help="allow a named non-certificate declaration with small decide tokens")
    args = parser.parse_args()
    try:
        extra: dict[str, int] = {}
        for item in args.extra_decide:
            name, separator, count = item.partition("=")
            if not separator or not name or not count.isdigit() or name in extra:
                raise ValueError(f"bad --extra-decide entry: {item}")
            extra[name] = int(count)
        report = audit(args.source, args.csv, extra)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report, indent=2))
    except (OSError, ValueError, SyntaxError, KeyError, csv.Error) as exc:
        print(f"CERTIFICATE AUDIT FAILURE: {exc}", file=sys.stderr)
        raise SystemExit(1) from exc


if __name__ == "__main__":
    main()
