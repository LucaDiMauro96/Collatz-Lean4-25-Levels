#!/usr/bin/env python3
"""Independent exact-integer audit for Level 13 (initial scan)."""
from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import csv
import json

OUT = Path(__file__).resolve().parent


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def first_descent(n: int, c: int = 15):
    x = n
    for k in range(1, c * n.bit_length() + 1):
        x = step(x)
        if x < n:
            return k, x
    return None


def main() -> None:
    one_peak = []
    for r in range(1, 65):
        candidates = []
        for e in range(1, 90):
            d = 2 ** (r + e) - 3 ** r
            if 0 < d < 2 ** e:
                candidates.append({"e": e, "D": d, "rhs": 2 ** e - 1,
                                   "gap_positive": d > 2 ** e - 1})
        if r >= 2:
            assert not candidates, (r, candidates)
        one_peak.append({"r": r, "archimedean_candidates": candidates})
    r1_solutions = [(e, m) for e in range(1, 100) for m in range(1, 1000)
                    if (2 ** (1 + e) - 3) * m == 2 ** e - 1]
    assert r1_solutions == [(1, 1)]

    # Sharp correction-ratio bounds for every possible short-cycle period.
    cycle_rows = []
    for K in range(1, 33):
        for S in range(1, K + 1):
            if 3 ** S < 2 ** K:
                bound = Fraction(2 ** (K - S) * 3 ** S - 2 ** K,
                                 2 ** K - 3 ** S)
                cycle_rows.append({"K": K, "S": S, "bound": str(bound),
                                   "bound_float": float(bound)})
    best = max(cycle_rows, key=lambda row: Fraction(row["bound"]))
    assert best["K"] == 27 and best["S"] == 17
    assert Fraction(best["bound"]) == Fraction(132105309184, 5077565)
    n_max = Fraction(best["bound"]).numerator // Fraction(best["bound"]).denominator
    assert n_max == 26017

    # The finite scan required by that bound, with no free parameter left.
    short_cycle_cases = 0
    for n in range(3, n_max + 1):
        x = n
        for k in range(1, 33):
            x = step(x)
            short_cycle_cases += 1
            assert x != n, (n, k)

    rows, max_ratio, max_k = [], (Fraction(-1), None), 0
    for n in range(3, 65536):
        result = first_descent(n)
        assert result is not None, n
        k, out = result
        ratio = Fraction(k, n.bit_length())
        if ratio > max_ratio[0]:
            max_ratio = (ratio, n)
        max_k = max(max_k, k)
        rows.append({"n": n, "size": n.bit_length(), "k": k, "out": out})
    assert max_ratio == (Fraction(59, 5), 27)
    assert max_k == 135
    assert all(row["k"] <= 15 * row["size"] for row in rows)
    summary = {
        "one_peak_r1_solutions": r1_solutions,
        "one_peak_r_ge_2_archimedean_candidates": 0,
        "one_peak_checked_r_max": 64,
        "short_cycle_global_bound": best,
        "short_cycle_n_max_inclusive": n_max,
        "short_cycle_cases": short_cycle_cases,
        "descent_cases": len(rows),
        "descent_multiplier": 15,
        "descent_max_ratio": str(max_ratio[0]),
        "descent_worst_n": max_ratio[1],
        "descent_max_k": max_k,
        "anchors": [row for row in rows if row["n"] in {27, 703, 1407, 65535}],
        "status": "PASS",
    }
    (OUT / "audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    (OUT / "one_peak_intervals.json").write_text(json.dumps(one_peak, indent=2) + "\n")
    with (OUT / "descent_profiles.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=["n", "size", "k", "out"])
        writer.writeheader()
        writer.writerows(rows)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
