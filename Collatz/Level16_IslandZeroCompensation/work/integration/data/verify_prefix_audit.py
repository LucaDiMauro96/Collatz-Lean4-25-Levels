#!/usr/bin/env python3
"""Position/arithmetic-only independent check of prefix_growth_audit.json."""
from __future__ import annotations

import csv
import json
from pathlib import Path


def size(n: int) -> int:
    s = 0
    while n:
        n //= 2
        s += 1
    return s


def popcount(n: int) -> int:
    result = 0
    while n:
        result += n % 2
        n //= 2
    return result


def islands(n: int) -> int:
    # Compute n XOR (n>>1) bit by bit, without bin/int.bit_count.
    a, b = n, n // 2
    result = 0
    while a or b:
        result += (a % 2 + b % 2) % 2
        a //= 2
        b //= 2
    return result


def reg3(n: int) -> int:
    return 3 * size(n) + 2 * popcount(n) + islands(n)


def barrier(n: int) -> int:
    return size(n) + popcount(n) + islands(n)


def prefix(n: int) -> tuple[int | None, int | None, int | None]:
    """Return (length,value,p) at the greatest internal adjacent-zero position."""
    s = size(n)
    for p in range(s - 2, -1, -1):
        if (n // 2**p) % 4 == 0:
            return s - p - 2, n // 2 ** (p + 2), p
    return None, None, None


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def main() -> None:
    rows = json.loads(Path("prefix_growth_audit.json").read_text())
    assert len(rows) == 16
    out_rows = []
    for x in rows:
        r, e, m = x["r"], x["e"], x["m"]
        start, end = 2**r * m - 1, (3**r * m - 1) // 2**e
        assert start == x["start"] and end == x["end"]
        value = start
        for _ in range(r + e):
            value = step(value)
        assert value == end
        sl, sv, sp = prefix(start)
        el, ev, ep = prefix(end)
        expected = {
            "start_size": size(start), "end_size": size(end),
            "start_pop": popcount(start), "end_pop": popcount(end),
            "start_islands": islands(start), "end_islands": islands(end),
            "start_zeros": size(start) - popcount(start),
            "end_zeros": size(end) - popcount(end),
            "start_barrier": barrier(start), "end_barrier": barrier(end),
            "start_reg3": reg3(start), "end_reg3": reg3(end),
            "delta_reg3": reg3(end) - reg3(start),
            "delta_barrier": barrier(end) - barrier(start),
        }
        for key, val in expected.items():
            assert x[key] == val, (r, e, key, x[key], val)
        for side, length, val, p in [("start", sl, sv, sp), ("end", el, ev, ep)]:
            data = x[side + "_prefix"]
            assert data["prefix_len"] == length, (r, e, side, data, length)
            assert data["prefix_value"] == val, (r, e, side, data, val)
            assert data["p"] == p, (r, e, side, data, p)
        out = {key: x[key] for key in [
            "r", "e", "m", "start", "end", "start_reg3", "end_reg3", "delta_reg3",
            "start_barrier", "end_barrier", "delta_barrier", "start_islands",
            "end_islands", "start_zeros", "end_zeros"]}
        out.update(start_prefix_length=sl, end_prefix_length=el,
                   start_prefix_value=sv, end_prefix_value=ev)
        out_rows.append(out)

    with Path("prefix_growth_audit.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(out_rows[0]))
        writer.writeheader()
        writer.writerows(out_rows)

    failures = [(x["r"], x["e"]) for x in rows if not x["descent_or_prefix_shortens"]]
    assert failures == [(2, 1), (2, 2), (3, 1), (4, 1), (4, 2)]
    assert (reg3(79), reg3(202), prefix(79), prefix(202)) == \
           (34, 38, (1, 1, 4), (2, 3, 4))
    assert (reg3(233013), reg3(21845), islands(233013), islands(21845),
            barrier(233013), barrier(21845), prefix(233013), prefix(21845)) == \
           (83, 76, 9, 15, 37, 38, (3, 7, 13), (None, None, None))
    print("PASS: all 16 rows, all orbits, all potentials, all prefix positions/values")
    print("PASS: disjunction failure coordinates =", failures)
    print("PASS: 79 -> 202 gives reg3 34 -> 38 and prefix length/value 1/1 -> 2/3")
    print("PASS: named case canonical reg3 83 -> 76, islands 9 -> 15, barrier 37 -> 38")
    print("PASS: named case prefix length/value 3/7 -> absent")


if __name__ == "__main__":
    main()
