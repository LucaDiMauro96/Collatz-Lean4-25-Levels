#!/usr/bin/env python3
"""Audit generated source, hashes and stored arithmetic without invoking Lean.

The census's first-descent values are produced by generate_certificate.py.
Direction G supplies the separate independent numerical implementation; this
script checks source shape and internal arithmetic, and replays the three
trajectory files to validate their recursive correction data.
"""
from __future__ import annotations

import csv
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "generated"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def strip_lean_comments_and_strings(source: str) -> str:
    """Remove nested block comments, line comments and strings for token audit."""
    out: list[str] = []
    i = 0
    depth = 0
    in_string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_string:
            if source[i] == "\\" and i + 1 < len(source):
                i += 2
            elif source[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue
        if source.startswith("/-", i):
            depth = 1
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            in_string = True
            i += 1
        else:
            out.append(source[i])
            i += 1
    assert depth == 0 and not in_string
    return "".join(out)


def read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def integers(row: dict[str, str]) -> dict[str, int]:
    return {key: int(value) for key, value in row.items()}


def check_affine_row(row: dict[str, int], n: int, k: int, orbit: int) -> None:
    actual_orbit = row["orbit"] if "orbit" in row else row["drop_value"]
    assert row["n"] == n and actual_orbit == orbit
    assert row["affine_lhs"] == 2 ** k * orbit
    assert row["affine_rhs"] == 3 ** row["odds"] * n + row["correction"]
    assert row["affine_lhs"] == row["affine_rhs"]
    assert row["correction"] == row["correction_sum"]
    upper = (3 ** row["odds"] - 2 ** row["odds"]) * 2 ** (k - row["odds"])
    assert upper >= 0 and row["correction_upper"] == upper
    assert row["correction"] <= upper


def audit_manifest() -> None:
    manifest = json.loads((OUT / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["algorithm"] == "sha256"
    paths = set()
    for entry in manifest["files"]:
        path = ROOT / entry["path"]
        assert path.is_file(), path
        assert path.stat().st_size == entry["bytes"], path
        assert sha256(path) == entry["sha256"], path
        assert entry["path"] not in paths
        paths.add(entry["path"])
    required = {
        "generate_certificate.py", "audit_certificate.py", "FiniteComponent.template.txt",
        "generated/FiniteDescentCertificate.lean",
        "generated/FiniteDescentComponent.inc.lean",
        "generated/first_descent_3_4095.csv", "generated/trajectory_27.csv",
        "generated/extremal_703.csv", "generated/extremal_1407.csv",
        "generated/summary.json", "generated/certificate_manifest.json",
    }
    assert required <= paths, required - paths
    print(f"PASS manifest: {len(paths)} hashes and byte counts")


def audit_source() -> None:
    path = OUT / "FiniteDescentCertificate.lean"
    source = path.read_text(encoding="utf-8")
    component = (OUT / "FiniteDescentComponent.inc.lean").read_text(encoding="utf-8")
    assert source.endswith(component)
    imports = re.findall(r"(?m)^\s*import\s+(.+?)\s*$", source)
    assert imports == ["Mathlib"], imports
    assert "set_option warningAsError true" in source
    stripped = strip_lean_comments_and_strings(source)
    forbidden = [
        "sorry", "admit", "native_decide", "opaque", "unsafe", "partial",
        "axiom", "run_tac", "implemented_by", "extern", "set_option debug.skipKernelTC",
    ]
    for token in forbidden:
        if token.startswith("set_option"):
            assert token not in stripped, token
        else:
            assert not re.search(rf"(?<![A-Za-z0-9_]){re.escape(token)}(?![A-Za-z0-9_])",
                                 stripped), token
    pattern = re.compile(
        r"theorem descent_chunk_(\d{3}) : descentChunkCertified (\d+) (\d+) = true := by decide"
    )
    chunks = [(int(i), int(start), int(length))
              for i, start, length in pattern.findall(stripped)]
    assert len(chunks) == 16, len(chunks)
    assert [i for i, _, _ in chunks] == list(range(16))
    expected_start = 3
    total = 0
    for i, start, length in chunks:
        assert start == expected_start, (i, start, expected_start)
        assert 1 <= length <= 256
        expected_start += length
        total += length
    assert expected_start == 4096 and total == 4093
    assert chunks[-1] == (15, 3843, 253)
    assembly = stripped.split("theorem descentCertified_3_4093", 1)[1]
    assembly = assembly.split("theorem smallDescent_below_4096", 1)[0]
    assert "decide" not in assembly
    assert assembly.count("descentCertified_union") == 15
    assert assembly.count("descentChunkCertified_sound") == 16
    assert "theorem firstDescent_27_not_unique_maximum" in stripped
    assert "theorem firstDescent_maximum_81" in stripped
    assert "k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407)" in stripped
    assert "have hraw : k ≤ 81 ∧ (¬ k = 81 ∨ n = 703 ∨ n = 1407)" in stripped
    assert "rcases hraw.2 with hne | hn" in stripped
    assert "exact (hne hk81).elim" in stripped
    affine_source = strip_lean_comments_and_strings(
        (OUT / "ExtremalAffineChecks.inc.lean").read_text(encoding="utf-8")
    )
    assert "by decide" not in affine_source
    assert affine_source.count("two_pow_mul_orbit_eq_three_pow_mul_add_correction") == 3
    assert affine_source.count("cycleCorrection_bound") == 3
    print("PASS source: sole Mathlib import, warningAsError, no forbidden tokens")
    print("PASS chunks: 16 ordinary-decide certificates, ≤256 inputs each, contiguous 3..4095")
    print("PASS assembly: balanced union interface with 15 unions and no monolithic decide")
    print("PASS affine fragment: six generic theorem instances, no extra numerical decide")


def audit_census() -> None:
    rows = [integers(row) for row in read_csv(OUT / "first_descent_3_4095.csv")]
    assert len(rows) == 4093
    assert [row["n"] for row in rows] == list(range(3, 4096))
    for row in rows:
        n = row["n"]
        k = row["first_j"]
        assert row["nat_size"] == n.bit_length()
        assert row["bound_12_size"] == 12 * n.bit_length()
        assert 1 <= k <= row["bound_12_size"]
        assert row["drop_value"] < n
        check_affine_row(row, n, k, row["drop_value"])
    maximum = max(row["first_j"] for row in rows)
    maximizers = [row["n"] for row in rows if row["first_j"] == maximum]
    assert maximum == 81 and maximizers == [703, 1407]
    row27 = rows[27 - 3]
    assert row27["first_j"] == 59 and row27["drop_value"] == 23
    assert maximum > row27["first_j"]
    slacks = [row["bound_12_size"] - row["first_j"] for row in rows]
    assert min(slacks) == 1
    assert [row["n"] for row, slack in zip(rows, slacks) if slack == 1] == [27]
    max_ratio = max(Fraction(row["first_j"], row["nat_size"]) for row in rows)
    assert max_ratio == Fraction(59, 5)
    assert [row["n"] for row in rows
            if Fraction(row["first_j"], row["nat_size"]) == max_ratio] == [27]
    print("PASS census: 4093 rows; size bounds and stored affine/correction arithmetic")
    print("PASS extremality: maximum 81 at [703, 1407]; 27 has first descent 59, not maximum")
    print("PASS size bound: minimum slack 1 and maximum j/size ratio 59/5, both only at 27")


def audit_trajectory(filename: str, n: int, last: int, drop_value: int) -> None:
    rows = [integers(row) for row in read_csv(OUT / filename)]
    assert len(rows) == last + 1
    current = n
    odds = 0
    correction = 0
    odd_records: list[tuple[int, int]] = []
    for k, row in enumerate(rows):
        assert row["k"] == k and row["n"] == n
        assert row["orbit"] == current and row["odds"] == odds
        assert row["correction"] == correction
        correction_sum = sum(
            3 ** (odds - prefix_odds) * 2 ** elapsed
            for elapsed, prefix_odds in odd_records
        )
        assert row["correction_sum"] == correction_sum
        check_affine_row(row, n, k, current)
        descended = current < n
        assert row["is_descent"] == int(descended)
        assert descended == (k == last), (n, k, current)
        if k < last:
            if current % 2 == 0:
                current //= 2
            else:
                current = (3 * current + 1) // 2
                correction = 3 * correction + 2 ** k
                odds += 1
                odd_records.append((k, odds))
    assert current == drop_value
    print(f"PASS {filename}: first descent at {last}, value {drop_value}; "
          f"{last + 1} affine/correction prefixes")


def audit_summary() -> None:
    summary = json.loads((OUT / "summary.json").read_text(encoding="utf-8"))
    assert summary["range"] == {"lower_inclusive": 3, "upper_exclusive": 4096, "count": 4093}
    assert summary["chunk_count"] == 16 and summary["chunk_size_max"] == 256
    assert summary["max_first_j"] == 81
    assert summary["max_first_j_inputs"] == [703, 1407]
    assert summary["n27_unique_maximum"] is False
    assert summary["n27_is_maximum"] is False
    assert summary["first_descent_27"] == 59
    assert summary["maximum_first_j_per_nat_size"] == "59/5"
    assert summary["maximum_first_j_per_nat_size_inputs"] == [27]
    assert summary["minimum_bound_slack"] == 1
    assert summary["minimum_bound_slack_inputs"] == [27]
    assert summary["all_generator_checks_passed"] is True
    assert summary["lean_or_lake_invoked_by_member"] is False
    assert summary["compilation_and_kernel_rss_verified_by_member"] is False
    certificate = json.loads((OUT / "certificate_manifest.json").read_text(encoding="utf-8"))
    assert certificate["lower"] == 3 and certificate["upper"] == 4096
    assert len(certificate["chunks"]) == 16
    expected_start = 3
    for i, chunk in enumerate(certificate["chunks"]):
        assert chunk["start"] == expected_start
        assert 1 <= chunk["length"] <= 256
        assert chunk["theorem"] == f"CollatzNonDescentRigidity.Finite.descent_chunk_{i:03d}"
        expected_start += chunk["length"]
    assert expected_start == 4096
    print("PASS summary: truthful n=27 status and member-only compilation/RSS flags")
    print("PASS certificate manifest: H integration schema and fully qualified theorem names")


if __name__ == "__main__":
    audit_manifest()
    audit_source()
    audit_census()
    audit_trajectory("trajectory_27.csv", 27, 59, 23)
    audit_trajectory("extremal_703.csv", 703, 81, 628)
    audit_trajectory("extremal_1407.csv", 1407, 81, 1256)
    audit_summary()
    print("ALL AUDITS PASSED (Python/source only; no Lean or Lake process was run by m4)")
