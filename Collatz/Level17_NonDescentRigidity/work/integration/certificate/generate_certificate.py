#!/usr/bin/env python3
"""Generate the balanced ordinary-decide certificate and its reproducible data.

This script never invokes Lean or Lake.  Its numerical checks validate the data
encoded by the generated certificate; they are not a second independent audit.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

LOW = 3
HIGH = 4096
CHUNK_SIZE = 256
MAX_CHUNKS = 16
SIZE_MULTIPLIER = 12
EXPECTED_MAX = 81
MAXIMIZERS = (703, 1407)
CANDIDATE_N = 27

CENSUS_FIELDS = [
    "n", "nat_size", "bound_12_size", "first_j", "drop_value",
    "odds", "correction", "correction_sum", "affine_lhs", "affine_rhs",
    "correction_upper",
]
EXTREMAL_FIELDS = [
    "n", "k", "orbit", "is_descent", "odds", "correction",
    "correction_sum", "affine_lhs", "affine_rhs", "correction_upper",
]


def accelerated_step(n: int) -> int:
    """The canonical accelerated map, including n=0."""
    if n < 0:
        raise ValueError("natural inputs only")
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def checked_row(
    n: int,
    k: int,
    orbit: int,
    odds: int,
    correction: int,
    odd_records: list[tuple[int, int]],
) -> dict[str, int]:
    """Check affine, odd-sum, positivity and correction-bound identities."""
    assert 0 <= odds <= k
    correction_sum = sum(
        3 ** (odds - prefix_odds) * 2 ** elapsed
        for elapsed, prefix_odds in odd_records
    )
    assert correction == correction_sum
    assert (correction == 0) == (odds == 0)
    affine_lhs = 2 ** k * orbit
    affine_rhs = 3 ** odds * n + correction
    assert affine_lhs == affine_rhs, (n, k, affine_lhs, affine_rhs)
    correction_upper = (3 ** odds - 2 ** odds) * 2 ** (k - odds)
    assert correction_upper >= 0
    assert correction <= correction_upper, (n, k, correction, correction_upper)
    return {
        "n": n,
        "k": k,
        "orbit": orbit,
        "odds": odds,
        "correction": correction,
        "correction_sum": correction_sum,
        "affine_lhs": affine_lhs,
        "affine_rhs": affine_rhs,
        "correction_upper": correction_upper,
    }


def trajectory_prefix(n: int, k: int) -> dict[str, int]:
    """Compute a prefix with the same recursions as the Lean certificate."""
    current = n
    odds = 0
    correction = 0
    odd_records: list[tuple[int, int]] = []
    for elapsed in range(k):
        if current % 2 == 0:
            following = current // 2
        else:
            following = (3 * current + 1) // 2
            correction = 3 * correction + 2 ** elapsed
            odds += 1
            odd_records.append((elapsed, odds))
        current = following
    return checked_row(n, k, current, odds, correction, odd_records)


def first_descent(n: int, fuel: int) -> dict[str, int] | None:
    """Fused first-descent search, carrying correction data for self-checks."""
    current = n
    odds = 0
    correction = 0
    odd_records: list[tuple[int, int]] = []
    for elapsed in range(fuel):
        if current % 2 == 0:
            following = current // 2
        else:
            following = (3 * current + 1) // 2
            correction = 3 * correction + 2 ** elapsed
            odds += 1
            odd_records.append((elapsed, odds))
        current = following
        if current < n:
            k = elapsed + 1
            row = checked_row(n, k, current, odds, correction, odd_records)
            assert 1 <= k <= fuel
            return row
    return None


def self_test_search() -> None:
    """Edge and fixed-point tests for the generator's concrete semantics."""
    assert accelerated_step(0) == 0
    assert accelerated_step(1) == 2
    assert accelerated_step(2) == 1
    assert accelerated_step(3) == 5
    assert accelerated_step(27) == 41
    for n in range(8):
        for fuel in range(5):
            result = first_descent(n, fuel)
            current = n
            expected: int | None = None
            for elapsed in range(fuel):
                current = accelerated_step(current)
                if current < n:
                    expected = elapsed + 1
                    break
            assert (result is None) == (expected is None), (n, fuel)
            if result is not None:
                assert result["k"] == expected, (n, fuel, result["k"], expected)
    assert first_descent(0, 20) is None
    assert first_descent(1, 20) is None
    assert first_descent(2, 1)["k"] == 1
    assert trajectory_prefix(3, 0)["correction"] == 0


def build_chunks() -> list[dict[str, int]]:
    starts = list(range(LOW, HIGH, CHUNK_SIZE))
    assert len(starts) == MAX_CHUNKS
    chunks = []
    for index, start in enumerate(starts):
        length = min(CHUNK_SIZE, HIGH - start)
        assert 1 <= length <= CHUNK_SIZE
        chunks.append({
            "index": index,
            "start": start,
            "len": length,
            "end_exclusive": start + length,
        })
    assert sum(chunk["len"] for chunk in chunks) == HIGH - LOW == 4093
    assert chunks[-1]["start"] == 3843 and chunks[-1]["len"] == 253
    for left, right in zip(chunks, chunks[1:]):
        assert left["end_exclusive"] == right["start"]
    return chunks


def emit_chunk_theorems(chunks: list[dict[str, int]]) -> str:
    blocks = []
    for chunk in chunks:
        i = chunk["index"]
        start = chunk["start"]
        length = chunk["len"]
        end = chunk["end_exclusive"]
        blocks.append(
            f"/-- Ordinary `decide` certificate for `{start} ≤ n < {end}` "
            f"({length} inputs). -/\n"
            f"theorem descent_chunk_{i:03d} : "
            f"descentChunkCertified {start} {length} = true := by decide"
        )
    return "\n\n".join(blocks)


def emit_assembly(chunks: list[dict[str, int]]) -> str:
    def expression(lo: int, hi: int) -> str:
        if hi - lo == 1:
            return f"(descentChunkCertified_sound descent_chunk_{lo:03d})"
        mid = (lo + hi) // 2
        left = expression(lo, mid).replace("\n", "\n  ")
        right = expression(mid, hi).replace("\n", "\n  ")
        return f"(descentCertified_union\n  {left}\n  {right})"

    total = sum(chunk["len"] for chunk in chunks)
    tree = expression(0, len(chunks)).replace("\n", "\n  ")
    return (
        f"/-- Balanced logical union of the sixteen small certificates; this is not a\n"
        f"monolithic enumeration.  The length 4093 gives `3 + 4093 = 4096`. -/\n"
        f"theorem descentCertified_3_4093 : DescentCertified 3 {total} :=\n  {tree}"
    )


def write_csv(path: Path, fields: list[str], rows: list[dict[str, Any]]) -> None:
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, extrasaction="ignore",
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def write_json(path: Path, value: Any) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def generate(out_dir: Path) -> None:
    root = Path(__file__).resolve().parent
    out_dir.mkdir(parents=True, exist_ok=True)
    self_test_search()
    chunks = build_chunks()

    census: list[dict[str, Any]] = []
    for n in range(LOW, HIGH):
        bound = SIZE_MULTIPLIER * n.bit_length()
        row = first_descent(n, bound)
        assert row is not None, f"no certified descent for n={n}, fuel={bound}"
        assert row["k"] <= bound
        assert row["k"] <= EXPECTED_MAX, (n, row["k"])
        assert row["k"] < EXPECTED_MAX or n in MAXIMIZERS, (n, row["k"])
        census.append({
            "n": n,
            "nat_size": n.bit_length(),
            "bound_12_size": bound,
            "first_j": row["k"],
            "drop_value": row["orbit"],
            "odds": row["odds"],
            "correction": row["correction"],
            "correction_sum": row["correction_sum"],
            "affine_lhs": row["affine_lhs"],
            "affine_rhs": row["affine_rhs"],
            "correction_upper": row["correction_upper"],
        })

    assert len(census) == 4093
    maximum = max(row["first_j"] for row in census)
    maximizers = [row["n"] for row in census if row["first_j"] == maximum]
    assert maximum == EXPECTED_MAX and maximizers == list(MAXIMIZERS)
    candidate = next(row for row in census if row["n"] == CANDIDATE_N)
    assert candidate["first_j"] == 59 and candidate["drop_value"] == 23
    assert candidate["nat_size"] == 5 and candidate["bound_12_size"] == 60
    maximum_rows = {n: next(row for row in census if row["n"] == n) for n in MAXIMIZERS}
    assert maximum_rows[703]["drop_value"] == 628
    assert maximum_rows[1407]["drop_value"] == 1256
    assert maximum_rows[703]["nat_size"] == 10
    assert maximum_rows[703]["bound_12_size"] == 120
    assert maximum_rows[1407]["nat_size"] == 11
    assert maximum_rows[1407]["bound_12_size"] == 132

    def checked_trajectory(n: int, last: int, drop_value: int) -> list[dict[str, Any]]:
        rows: list[dict[str, Any]] = []
        for k in range(last + 1):
            row = trajectory_prefix(n, k)
            assert (row["orbit"] < n) == (k == last)
            rows.append({**row, "is_descent": int(row["orbit"] < n)})
        assert rows[-1]["orbit"] == drop_value
        return rows

    trajectory_27 = checked_trajectory(27, 59, 23)
    trajectory_703 = checked_trajectory(703, 81, 628)
    trajectory_1407 = checked_trajectory(1407, 81, 1256)

    for chunk in chunks:
        own = [row for row in census
               if chunk["start"] <= row["n"] < chunk["end_exclusive"]]
        assert len(own) == chunk["len"]
        chunk["max_first_j"] = max(row["first_j"] for row in own)
        chunk["max_first_j_inputs"] = [
            row["n"] for row in own if row["first_j"] == chunk["max_first_j"]
        ]

    template_path = root / "FiniteComponent.template.txt"
    template = template_path.read_text(encoding="utf-8")
    component = template.replace("{{CHUNKS}}", emit_chunk_theorems(chunks))
    component = component.replace("{{ASSEMBLY}}", emit_assembly(chunks))
    assert "{{" not in component and "}}" not in component
    component_path = out_dir / "FiniteDescentComponent.inc.lean"
    component_path.write_text(component, encoding="utf-8")

    standalone = """import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

/- Generated deterministically by generate_certificate.py.  This standalone
wrapper supplies only the canonical definitions needed by the finite component. -/
namespace CollatzNonDescentRigidity

def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

end CollatzNonDescentRigidity

""" + component
    standalone_path = out_dir / "FiniteDescentCertificate.lean"
    standalone_path.write_text(standalone, encoding="utf-8")

    affine = """/- Optional integration checks.  These use direction A's generic theorems,
so they add no numerical kernel computation beyond the descent chunks. -/
namespace CollatzNonDescentRigidity.Finite

theorem trajectory_27_affine_at_first :
    2 ^ 59 * acceleratedOrbit 27 59 =
      3 ^ (cycleOdds 27 59) * 27 + cycleCorrection 27 59 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 27 59

theorem trajectory_27_correction_bound_at_first :
    cycleCorrection 27 59 ≤
      (3 ^ (cycleOdds 27 59) - 2 ^ (cycleOdds 27 59)) *
        2 ^ (59 - cycleOdds 27 59) :=
  cycleCorrection_bound 27 59

theorem extremal_703_affine_at_first :
    2 ^ 81 * acceleratedOrbit 703 81 =
      3 ^ (cycleOdds 703 81) * 703 + cycleCorrection 703 81 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 703 81

theorem extremal_703_correction_bound_at_first :
    cycleCorrection 703 81 ≤
      (3 ^ (cycleOdds 703 81) - 2 ^ (cycleOdds 703 81)) *
        2 ^ (81 - cycleOdds 703 81) :=
  cycleCorrection_bound 703 81

theorem extremal_1407_affine_at_first :
    2 ^ 81 * acceleratedOrbit 1407 81 =
      3 ^ (cycleOdds 1407 81) * 1407 + cycleCorrection 1407 81 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 1407 81

theorem extremal_1407_correction_bound_at_first :
    cycleCorrection 1407 81 ≤
      (3 ^ (cycleOdds 1407 81) - 2 ^ (cycleOdds 1407 81)) *
        2 ^ (81 - cycleOdds 1407 81) :=
  cycleCorrection_bound 1407 81

end CollatzNonDescentRigidity.Finite
"""
    affine_path = out_dir / "ExtremalAffineChecks.inc.lean"
    affine_path.write_text(affine, encoding="utf-8")

    census_path = out_dir / "first_descent_3_4095.csv"
    write_csv(census_path, CENSUS_FIELDS, census)
    trajectory_27_path = out_dir / "trajectory_27.csv"
    write_csv(trajectory_27_path, EXTREMAL_FIELDS, trajectory_27)
    extremal_703_path = out_dir / "extremal_703.csv"
    write_csv(extremal_703_path, EXTREMAL_FIELDS, trajectory_703)
    extremal_1407_path = out_dir / "extremal_1407.csv"
    write_csv(extremal_1407_path, EXTREMAL_FIELDS, trajectory_1407)

    min_slack = min(row["bound_12_size"] - row["first_j"] for row in census)
    max_ratio = max(Fraction(row["first_j"], row["nat_size"]) for row in census)
    max_ratio_inputs = [
        row["n"] for row in census
        if Fraction(row["first_j"], row["nat_size"]) == max_ratio
    ]
    assert max_ratio == Fraction(59, 5) and max_ratio_inputs == [27]
    summary = {
        "range": {"lower_inclusive": LOW, "upper_exclusive": HIGH, "count": len(census)},
        "semantics": "first j≥1 with acceleratedOrbit n j < n",
        "size_bound": "j ≤ 12 * Nat.size n",
        "chunk_size_max": CHUNK_SIZE,
        "chunk_count": len(chunks),
        "chunks": chunks,
        "max_first_j": maximum,
        "max_first_j_inputs": maximizers,
        "maximum_is_unique": len(maximizers) == 1,
        "n27_is_maximum": candidate["first_j"] == maximum,
        "n27_unique_maximum": maximizers == [CANDIDATE_N],
        "first_descent_27": candidate["first_j"],
        "orbit_27_59": candidate["drop_value"],
        "size_27": candidate["nat_size"],
        "bound_27": candidate["bound_12_size"],
        "maximum_first_j_per_nat_size": str(max_ratio),
        "maximum_first_j_per_nat_size_inputs": max_ratio_inputs,
        "orbit_703_81": maximum_rows[703]["drop_value"],
        "orbit_1407_81": maximum_rows[1407]["drop_value"],
        "minimum_bound_slack": min_slack,
        "minimum_bound_slack_inputs": [
            row["n"] for row in census
            if row["bound_12_size"] - row["first_j"] == min_slack
        ],
        "affine_checks_at_first_descent": len(census),
        "correction_sum_checks_at_first_descent": len(census),
        "correction_bound_checks_at_first_descent": len(census),
        "trajectory_prefixes_checked": (
            len(trajectory_27) + len(trajectory_703) + len(trajectory_1407)
        ),
        "all_generator_checks_passed": True,
        "lean_or_lake_invoked_by_member": False,
        "compilation_and_kernel_rss_verified_by_member": False,
    }
    summary_path = out_dir / "summary.json"
    write_json(summary_path, summary)

    certificate_manifest_path = out_dir / "certificate_manifest.json"
    write_json(certificate_manifest_path, {
        "lower": LOW,
        "upper": HIGH,
        "chunks": [
            {
                "start": chunk["start"],
                "length": chunk["len"],
                "theorem": (
                    "CollatzNonDescentRigidity.Finite."
                    f"descent_chunk_{chunk['index']:03d}"
                ),
            }
            for chunk in chunks
        ],
    })

    products = [
        component_path, standalone_path, affine_path, census_path,
        trajectory_27_path, extremal_703_path, extremal_1407_path, summary_path,
        certificate_manifest_path,
    ]
    inputs = [root / "generate_certificate.py", template_path]
    audit_script = root / "audit_certificate.py"
    if audit_script.exists():
        inputs.append(audit_script)
    manifest = {
        "algorithm": "sha256",
        "files": [
            {"path": path.relative_to(root).as_posix(), "bytes": path.stat().st_size,
             "sha256": sha256(path)}
            for path in sorted(inputs + products, key=lambda p: p.as_posix())
        ],
        "note": "Manifest excludes itself and runtime logs; generated products are deterministic.",
    }
    write_json(out_dir / "manifest.json", manifest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-dir", type=Path,
                        default=Path(__file__).resolve().parent / "generated")
    args = parser.parse_args()
    generate(args.out_dir.resolve())
