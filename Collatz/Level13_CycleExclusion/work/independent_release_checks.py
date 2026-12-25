#!/usr/bin/env python3
"""Independent exact-integer release checks for cycles and one-peak boundaries."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def short_cycles() -> dict:
    final_states: list[int] = []
    returns: list[tuple[int, int]] = []
    maximum = 0
    argmax = (0, 0)
    evaluations = 0
    for n in range(3, 32768):
        x = n
        for k in range(1, 33):
            x = step(x)
            evaluations += 1
            if x > maximum:
                maximum, argmax = x, (n, k)
            if x == n:
                returns.append((n, k))
                break
        final_states.append(x)
    assert not returns
    assert evaluations == 1048480
    assert (maximum, argmax) == (31355018, (28287, 20))
    state_hash = hashlib.sha256(
        b"".join(x.to_bytes(16, "big") for x in final_states)).hexdigest()
    assert state_hash == "d18627ed82d9c32da2adcd7376a7231e9ca33c9c8aca39e098d2872771e51138"
    return {"inputs": 32765, "steps": evaluations, "returns": returns,
            "max_intermediate": maximum, "max_intermediate_at": argmax,
            "final_state_sha256_16byte_big_endian": state_hash}


def correction_bounds() -> dict:
    rows = []
    for k in range(1, 33):
        for s in range(k + 1):
            d = 2**k - 3**s
            if d > 0:
                b = 3**s * 2**(k - s)
                numerator = b - 2**k
                rows.append({"K": k, "S": s, "D": d, "B": b,
                             "numerator": numerator, "ratio": Fraction(numerator, d)})
    assert len(rows) == 349
    worst = max(rows, key=lambda row: row["ratio"])
    assert worst["K"] == 27 and worst["S"] == 17
    assert worst["ratio"] == Fraction(132105309184, 5077565)
    assert worst["ratio"].numerator // worst["ratio"].denominator == 26017
    # This is the exact non-strict inequality used to obtain n < 32768.
    for row in rows:
        assert row["B"] < 32768 * row["D"] + 2**row["K"]
    return {"arithmetic_pairs": len(rows), "worst_K": 27, "worst_S": 17,
            "exact_max_numerator": worst["ratio"].numerator,
            "exact_max_denominator": worst["ratio"].denominator,
            "floor": 26017, "all_below_strict_32768_bound": True}


def one_peak() -> dict:
    rows = []
    for r in range(2, 65):
        e = (3**r).bit_length() - r
        d = 2**(r + e) - 3**r
        rhs = 2**e - 1
        assert 2**(r + e - 1) < 3**r < 2**(r + e)
        assert d > rhs > 0 and rhs % d != 0
        rows.append({"r": r, "e": e, "D": d, "rhs": rhs,
                     "ratio": Fraction(d, rhs)})
    least = min(rows, key=lambda row: row["ratio"])
    assert least["r"] == 3 and least["ratio"] == Fraction(5, 3)
    solutions_r1 = []
    for e in range(1, 65):
        d = 2**(1 + e) - 3
        rhs = 2**e - 1
        # Any positive solution has m <= rhs/d; do not enumerate to rhs itself.
        if d > 0:
            for m in range(1, rhs // d + 1):
                if d * m == rhs:
                    solutions_r1.append((e, m))
    assert solutions_r1 == [(1, 1)]
    return {"certified_r_range": [2, 64], "count": len(rows),
            "all_positive_gap_and_nondivisible": True,
            "minimum_D_over_rhs": {"r": 3, "e": 2, "value": "5/3"},
            "r1_solutions_e_m_in_checked_box": solutions_r1}


def edge_cases() -> dict:
    fixed = [n for n in range(1001) if step(n) == n]
    assert fixed == [0]
    closed = [(n, k) for n in range(3) for k in range(1, 33) if orbit(n, k) == n]
    expected = ([(0, k) for k in range(1, 33)] +
                [(n, k) for n in (1, 2) for k in range(2, 33, 2)])
    assert closed == expected
    assert orbit(1, 4) == 1
    assert (2**4 - 3) != 2**3 - 1 and 2 % 2**3 != 0
    # Lean's Nat subtraction truncates; Python's ordinary subtraction does not.
    assert orbit(1, 1) != 1 and max(2**1 - 3**1, 0) * 1 == 2**0 - 1
    representations_of_two = [(r, m) for r in range(1, 11) for m in range(1, 100, 2)
                              if 2**r * m - 1 == 2]
    assert not representations_of_two
    assert orbit(27, 58) == 46 and orbit(27, 59) == 23 and orbit(27, 70) == 1
    for k in range(7, 1000):
        gap = 2**k - 3**4
        c = 3 * gap
        assert gap > 0 and c > 0 and gap * 3 == c
        assert c + 2**k <= 3**4 * 2**(k - 4)
    return {"only_fixed_point_0_to_1000": fixed,
            "small_closed_pairs_through_32": len(closed),
            "trivial_representatives": [1, 2],
            "one_peak_divisibility_counterexample": True,
            "nat_subtraction_e0_counterexample": True,
            "two_has_no_odd_one_peak_representation": True,
            "n27_orbit_58_59_70": [46, 23, 1],
            "abstract_unbounded_sharp_data_K": [7, 999]}


def main() -> None:
    report = {"short_cycles": short_cycles(), "correction_bounds": correction_bounds(),
              "one_peak": one_peak(), "edge_cases": edge_cases()}
    encoded = json.dumps(report, sort_keys=True, separators=(",", ":")).encode()
    report["canonical_report_sha256"] = hashlib.sha256(encoded).hexdigest()
    Path("independent_release_checks.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
