#!/usr/bin/env python3
"""Independent exact-integer audit of the Level-10 survivor tree."""
from __future__ import annotations
from collections import Counter
from pathlib import Path
import csv
import json
import math

OUT = Path(__file__).resolve().parent
SURVIVORS8 = [r for r in range(256) if None]  # replaced below by direct computation


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def trace(n: int, k: int) -> dict[str, object]:
    x, odds, correction, word = n, 0, 0, []
    for j in range(k):
        bit = x % 2
        word.append(bit)
        if bit:
            odds += 1
            correction = 3 * correction + 2**j
            x = (3 * x + 1) // 2
        else:
            x //= 2
    assert 2**k * x == 3**odds * n + correction
    return {"out": x, "odds": odds, "correction": correction, "word": tuple(word)}


def orbit(n: int, k: int) -> int:
    return trace(n, k)["out"]


def first_descent(n: int, fuel: int = 59) -> int:
    x = n
    for k in range(1, fuel + 1):
        x = step(x)
        if x < n:
            return k
    raise AssertionError(("no descent", n, fuel))


def main() -> None:
    global SURVIVORS8
    SURVIVORS8 = [r for r in range(256) if trace(r, 8)["odds"] >= 6]
    assert len(SURVIVORS8) == 37

    rows = []
    for x in range(65536):
        p16 = trace(x, 16)
        s8 = trace(x % 256, 8)["odds"]
        rows.append({"x": x, "s8": s8, "s16": p16["odds"],
                     "c16": p16["correction"], "t16": p16["out"]})
    survivors = [row for row in rows if row["s16"] >= 11]
    tree = [row for row in survivors if row["s8"] >= 6]
    countermodels = [row for row in survivors if row["s8"] < 6]
    assert len(survivors) == 6885
    assert len(tree) == 4127
    assert len(countermodels) == 2758
    assert len(survivors) / 65536 > 0.09
    assert trace(73, 8)["odds"] == 5 and trace(73, 16)["odds"] == 11

    histogram = Counter(row["s16"] for row in rows)
    assert [histogram[s] for s in range(17)] == [math.comb(16, s) for s in range(17)]
    first_hist = Counter(row["s8"] for row in survivors)
    assert dict(first_hist) == {3: 56, 4: 630, 5: 2072, 6: 2604, 7: 1304, 8: 219}

    filtered = []
    for r in SURVIVORS8:
        for q in range(256):
            x = 256 * q + r
            p = trace(x, 16)
            if p["odds"] >= 11:
                filtered.append(x)
            # Exact eight-step fiber and inverse coordinate modulo 256.
            s = trace(r, 8)["odds"]
            lifted = trace(256 * q + r, 8)["out"]
            assert lifted == trace(r, 8)["out"] + 3**s * q
            assert (lifted - trace(r, 8)["out"]) % 256 == (3**s * q) % 256
            assert pow(3, 64, 256) == 1
            assert ((lifted - trace(r, 8)["out"]) * 3**(64-s)) % 256 == q % 256
    assert len(filtered) == 4127
    assert set(filtered) == {row["x"] for row in tree}

    ratios = []
    for row in rows:
        s, c = row["s16"], row["c16"]
        if s <= 10:
            gap = 65536 - 3**s
            ratios.append((c // gap + 1, row["x"], s, c, gap))
    assert max(ratios) == (573, 65472, 10, 3713600, 6487)
    assert 3**16 // 6487 + 1 == 6636
    assert 6487 * 573 == 3717051 > 3713600

    good_non_descents = [x for x in range(573)
                         if trace(x, 16)["odds"] <= 10 and orbit(x, 16) >= x]
    assert good_non_descents == [0, 1, 2]
    tree_set = {row["x"] for row in tree}
    joint_non_tree = []
    for n in range(3, 573):
        if orbit(n, 8) >= n and orbit(n, 16) >= n and (n % 65536) not in tree_set:
            joint_non_tree.append(n)
    assert joint_non_tree == []
    small = {n: first_descent(n) for n in range(3, 573)}
    assert max(small.values()) == 59 and small[27] == 59
    for n in (7, 9, 18, 19, 25):
        assert orbit(n, 8) >= n and orbit(n, 16) < n

    # Block-composition checks independent of the Lean proof.
    for n in range(256):
        for k1 in range(6):
            for k2 in range(6):
                p = trace(n, k1 + k2)
                p1 = trace(n, k1)
                p2 = trace(p1["out"], k2)
                assert p["odds"] == p1["odds"] + p2["odds"]
                assert p["correction"] == (3**p2["odds"] * p1["correction"] +
                                               2**k1 * p2["correction"])

    def write(name: str, selected: list[dict[str, object]]) -> None:
        with (OUT / name).open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=["x", "s8", "s16", "c16", "t16"])
            writer.writeheader()
            writer.writerows(selected)
    write("survivor16_table.csv", survivors)
    write("survivor_tree16_table.csv", tree)

    summary = {
        "survivor8_count": len(SURVIVORS8),
        "survivor16_count": len(survivors),
        "survivor16_fraction": len(survivors) / 65536,
        "survivor16_percent": 100 * len(survivors) / 65536,
        "tree16_count": len(tree),
        "tree16_fraction": len(tree) / 65536,
        "tree16_percent": 100 * len(tree) / 65536,
        "hierarchy_countermodels": len(countermodels),
        "hierarchy_counterexample_x73": {"s8": 5, "s16": 11,
                                         "t8": orbit(73, 8), "t16": orbit(73, 16)},
        "s16_histogram": {str(s): histogram[s] for s in range(17)},
        "survivor16_first_block_histogram": dict(first_hist),
        "parent_fiber_pairs": 37 * 256,
        "parent_fiber_survivors": len(filtered),
        "sharp_uniform_cutoff": 573,
        "sharp_ratio_witness": {"x": 65472, "s16": 10,
                                "correction": 3713600, "gap": 6487},
        "coarse_cutoff": 6636,
        "good16_non_descents": good_non_descents,
        "least_global_joint_cutoff": 3,
        "small_descent_cases": len(small),
        "small_descent_max_time": max(small.values()),
        "small_descent_worst_input": 27,
        "status": "PASS",
    }
    (OUT / "audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    print("All independent Level-10 arithmetic, tree, fiber, threshold, and small-base checks passed.")


if __name__ == "__main__":
    main()
