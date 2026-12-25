#!/usr/bin/env python3
"""Exact-integer release audit for Level 16 growth/compensation data.

The 16 multipliers are copied from Level 15's smallBlockGrowthWitness.
No floating point, native Lean evaluation, or external dependency is used.
"""
from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
GROWTH = {
    (1, 1): 25,
    (1, 2): 227,
    (1, 3): 6371,
    (1, 4): 116507,
    (2, 1): 1,
    (2, 2): 33,
    (2, 3): 97,
    (2, 4): 4873,
    (3, 1): 1,
    (3, 2): 63,
    (3, 3): 259,
    (3, 4): 771,
    (4, 1): 1,
    (4, 2): 1,
    (4, 3): 1,
    (4, 4): 65,
}
ONE_STEP_EXAMPLES = [35, 67, 71, 131, 135, 143]


def pop_count(n: int) -> int:
    assert n >= 0
    return n.bit_count()


def size(n: int) -> int:
    assert n >= 0
    return n.bit_length()


def zero_bits(n: int) -> int:
    return size(n) - pop_count(n)


def bit_islands(n: int) -> int:
    return pop_count(n ^ (n >> 1))


def barrier(n: int) -> int:
    return size(n) + pop_count(n) + bit_islands(n)


def reg(w: int, n: int) -> int:
    return w * size(n) + 2 * pop_count(n) + bit_islands(n)


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def row_for(r: int, e: int, m: int) -> dict[str, int | bool]:
    n = 2**r * m - 1
    numerator = 3**r * m - 1
    assert numerator % 2**e == 0
    q = numerator // 2**e
    di = bit_islands(q) - bit_islands(n)
    dz = zero_bits(q) - zero_bits(n)
    return {
        "r": r,
        "e": e,
        "m": m,
        "n": n,
        "q": q,
        "orbit_steps": r + e,
        "orbit_ok": orbit(n, r + e) == q,
        "size_n": size(n),
        "size_q": size(q),
        "pop_n": pop_count(n),
        "pop_q": pop_count(q),
        "zero_n": zero_bits(n),
        "zero_q": zero_bits(q),
        "islands_n": bit_islands(n),
        "islands_q": bit_islands(q),
        "delta_islands": di,
        "delta_zero": dz,
        "barrier_n": barrier(n),
        "barrier_q": barrier(q),
        "delta_barrier": barrier(q) - barrier(n),
        "reg3_n": reg(3, n),
        "reg3_q": reg(3, q),
        "delta_reg3": reg(3, q) - reg(3, n),
        "exact_islands_plus_two": di == 2,
        "zero_compensated": dz >= 1,
        "plus_two_compensation_violation": di == 2 and dz < 1,
    }


def main() -> None:
    rows = [row_for(r, e, m) for (r, e), m in sorted(GROWTH.items())]
    assert all(row["orbit_ok"] for row in rows)
    special = rows[3]
    assert (special["n"], special["q"]) == (233013, 21845)
    # These canonical values deliberately differ from the coordinator's stated row.
    # The discrepancy is also kernel-checked in components/NamedCaseProbe.lean.
    assert (special["islands_n"], special["islands_q"]) == (9, 15)
    assert (special["zero_n"], special["zero_q"]) == (8, 7)
    assert (special["barrier_n"], special["barrier_q"]) == (37, 38)
    assert (special["reg3_n"], special["reg3_q"]) == (83, 76)

    one_step = []
    for n in ONE_STEP_EXAMPLES:
        q = step(n)
        item: dict[str, int] = {}
        item.update({
            "n": n,
            "q": q,
            "zero_n": zero_bits(n),
            "zero_q": zero_bits(q),
            "islands_n": bit_islands(n),
            "islands_q": bit_islands(q),
            "delta_islands": bit_islands(q) - bit_islands(n),
            "delta_zero": zero_bits(q) - zero_bits(n),
            "barrier_n": barrier(n),
            "barrier_q": barrier(q),
            "delta_barrier": barrier(q) - barrier(n),
            "reg3_n": reg(3, n),
            "reg3_q": reg(3, q),
            "delta_reg3": reg(3, q) - reg(3, n),
        })
        assert item["delta_islands"] == 2
        assert item["delta_zero"] < 1
        one_step.append(item)
    assert one_step[0] == {
        "n": 35, "q": 53, "zero_n": 3, "zero_q": 2,
        "islands_n": 3, "islands_q": 5, "delta_islands": 2,
        "delta_zero": -1, "barrier_n": 12, "barrier_q": 15,
        "delta_barrier": 3, "reg3_n": 27, "reg3_q": 31,
        "delta_reg3": 4,
    }

    csv_path = HERE / "growth_witness_audit.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    one_path = HERE / "one_step_counterexamples.csv"
    with one_path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(one_step[0]))
        writer.writeheader()
        writer.writerows(one_step)

    plus_two_rows = [row for row in rows if row["exact_islands_plus_two"]]
    violations = [row for row in plus_two_rows if row["plus_two_compensation_violation"]]
    summary = {
        "definitions": "popCount=bit_count; size=bit_length; zeroBits=size-popCount; bitIslands=popCount(n XOR (n>>1))",
        "growth_row_count": len(rows),
        "all_orbits_verified": True,
        "growth_rows_with_delta_islands_exactly_2": [
            {"r": row["r"], "e": row["e"], "m": row["m"], "delta_zero": row["delta_zero"]}
            for row in plus_two_rows
        ],
        "growth_plus_two_compensation_violations": [
            {"r": row["r"], "e": row["e"], "m": row["m"], "n": row["n"], "q": row["q"],
             "delta_zero": row["delta_zero"]}
            for row in violations
        ],
        "all_growth_rows_increase_reg3": all(row["delta_reg3"] > 0 for row in rows),
        "named_growth_case": special,
        "named_growth_case_coordinator_claim_refuted": {
            "claimed_islands": [7, 17],
            "actual_islands": [special["islands_n"], special["islands_q"]],
            "claimed_zeros": [7, 9],
            "actual_zeros": [special["zero_n"], special["zero_q"]],
            "claimed_barrier": [34, 44],
            "actual_barrier": [special["barrier_n"], special["barrier_q"]],
            "claimed_reg3": [78, 89],
            "actual_reg3": [special["reg3_n"], special["reg3_q"]],
        },
        "one_step_counterexamples": one_step,
        "scope": "Finite exact-integer audit only; no global drift or Collatz convergence claim.",
    }
    json_path = HERE / "growth_audit_summary.json"
    json_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    hashes = {}
    for path in (csv_path, one_path, json_path):
        hashes[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    (HERE / "growth_audit_hashes.json").write_text(
        json.dumps(hashes, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2, sort_keys=True))
    print("sha256:", json.dumps(hashes, sort_keys=True))


if __name__ == "__main__":
    main()
