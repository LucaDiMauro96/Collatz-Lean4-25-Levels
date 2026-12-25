#!/usr/bin/env python3
"""Independent exact-integer audit of the regularized Collatz potential.

No project code is imported. The canonical definitions are implemented directly
on nonnegative Python integers. The primary table records the *first* strict
drop, obtained by scanning times in increasing order.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path


def popcount(n: int) -> int:
    return n.bit_count()


def size(n: int) -> int:
    return n.bit_length()


def bit_islands(n: int) -> int:
    return popcount(n ^ (n >> 1))


def reg_potential(w: int, n: int) -> int:
    return w * size(n) + 2 * popcount(n) + bit_islands(n)


def accelerated_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def first_drop(n: int, w: int = 3, max_steps: int = 10000) -> dict[str, int]:
    start = reg_potential(w, n)
    x = n
    for k in range(1, max_steps + 1):
        x = accelerated_step(x)
        p = reg_potential(w, x)
        if p < start:
            return {
                "n": n,
                "size": size(n),
                "initial_reg": start,
                "first_k": k,
                "orbit": x,
                "drop_reg": p,
                "ratio_ceiling": (k + size(n) - 1) // size(n),
            }
    raise RuntimeError(f"no drop found through {max_steps} steps for n={n}")


def independently_check_row(row: dict[str, int], w: int = 3) -> None:
    """Second implementation: bitwise population count and functional orbit."""
    n = row["n"]
    k = row["first_k"]

    def pc(x: int) -> int:
        ans = 0
        while x:
            ans += x & 1
            x >>= 1
        return ans

    def sz(x: int) -> int:
        if x == 0:
            return 0
        ans = 0
        while x:
            ans += 1
            x >>= 1
        return ans

    def rp(x: int) -> int:
        return w * sz(x) + 2 * pc(x) + pc(x ^ (x >> 1))

    assert rp(n) == row["initial_reg"]
    values = [n]
    for _ in range(k):
        x = values[-1]
        values.append((3 * x + 1) // 2 if x & 1 else x >> 1)
    assert all(rp(x) >= rp(n) for x in values[1:k])
    assert values[k] == row["orbit"]
    assert rp(values[k]) == row["drop_reg"] < rp(n)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=65536)
    parser.add_argument("--out", type=Path, default=Path("reg_audit"))
    args = parser.parse_args()
    if not 3 < args.limit <= 65536:
        raise ValueError("limit must be in 4..65536")
    args.out.mkdir(exist_ok=True)
    rows = [first_drop(n) for n in range(3, args.limit)]
    for row in rows:
        independently_check_row(row)

    csv_path = args.out / "first_drops.csv"
    with csv_path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

    failures = {c: [r["n"] for r in rows if r["first_k"] > c * r["size"]]
                for c in range(14)}
    max_ratio = max(r["ratio_ceiling"] for r in rows)
    max_k = max(r["first_k"] for r in rows)
    maximizers = [r for r in rows if r["ratio_ceiling"] == max_ratio]
    summary = {
        "range": {"lower_inclusive": 3, "upper_exclusive": args.limit},
        "weight": 3,
        "definitions": {
            "size": "bit_length",
            "popCount": "bit_count",
            "bitIslands": "popCount(n XOR (n >> 1))",
            "regPotential": "w*size + 2*popCount + bitIslands",
            "acceleratedStep": "n/2 if even else (3*n+1)/2",
            "dropPredicate": "exists 1 <= k <= c*size(n), reg(orbit(n,k)) < reg(n)",
        },
        "method": "increasing-time exact-integer scan; independent bitwise recheck of every row and all earlier non-drops",
        "entries": len(rows),
        "maximum_first_drop_time": max_k,
        "maximum_ceiling_first_k_over_size": max_ratio,
        "least_sufficient_integer_c_for_scanned_range": max_ratio,
        "ratio_maximizers": maximizers,
        "failure_counts": {str(c): len(v) for c, v in failures.items()},
        "c12_failure_count": len(failures[12]),
        "c12_failures": failures[12],
        "c13_failures": failures[13],
        "n31": rows[31 - 3],
    }
    csv_hash = hashlib.sha256(csv_path.read_bytes()).hexdigest()
    summary["first_drops_csv_sha256"] = csv_hash
    summary_path = args.out / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
