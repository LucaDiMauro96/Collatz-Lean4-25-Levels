#!/usr/bin/env python3
"""Independent exact-integer audit of candidate internal-00 prefixes."""
from __future__ import annotations

import json
from pathlib import Path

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


def popcount(n: int) -> int:
    # Deliberately independent of int.bit_count for cross-checking.
    return bin(n).count("1")


def size(n: int) -> int:
    return n.bit_length()


def islands(n: int) -> int:
    return popcount(n ^ (n >> 1))


def zero_bits(n: int) -> int:
    return size(n) - popcount(n)


def reg(w: int, n: int) -> int:
    return w * size(n) + 2 * popcount(n) + islands(n)


def barrier(n: int) -> int:
    return size(n) + popcount(n) + islands(n)


def accelerated(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def prefix_data(n: int) -> dict:
    """Highest adjacent 00; prefix is strictly above that pair."""
    b = bin(n)[2:]
    i = b.find("00")
    if i < 0:
        return {"bits": b, "prefix": None, "prefix_len": None,
                "pair_index_from_left": None,
                "p": None, "prefix_value": None,
                "prefix_reg3": None, "prefix_islands": None}
    # Pair occupies indices i,i+1 from left. Its low bit position is p.
    p = len(b) - (i + 2)
    prefix = b[:i]
    value = int(prefix, 2) if prefix else 0
    assert value == n >> (p + 2)
    assert len(prefix) == size(n) - (p + 2)
    return {"bits": b, "prefix": prefix, "prefix_len": len(prefix),
            "pair_index_from_left": i, "p": p, "prefix_value": value,
            "prefix_reg3": reg(3, value) if prefix else None,
            "prefix_islands": islands(value) if prefix else None}


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = accelerated(n)
    return n


def row(r: int, e: int, m: int) -> dict:
    start = 2**r * m - 1
    mid = 3**r * m - 1
    assert mid % 2**e == 0
    end = mid // 2**e
    assert orbit(start, r + e) == end
    a = prefix_data(start)
    b = prefix_data(end)
    return {
        "r": r, "e": e, "m": m, "start": start, "mid": mid, "end": end,
        "steps": r + e,
        "start_size": size(start), "end_size": size(end),
        "start_pop": popcount(start), "end_pop": popcount(end),
        "start_islands": islands(start), "end_islands": islands(end),
        "start_zeros": zero_bits(start), "end_zeros": zero_bits(end),
        "start_barrier": barrier(start), "end_barrier": barrier(end),
        "delta_barrier": barrier(end) - barrier(start),
        "start_reg3": reg(3, start), "end_reg3": reg(3, end),
        "delta_reg3": reg(3, end) - reg(3, start),
        "delta_size": size(end) - size(start),
        "delta_pop": popcount(end) - popcount(start),
        "delta_islands": islands(end) - islands(start),
        "delta_zeros": zero_bits(end) - zero_bits(start),
        "start_prefix": a, "end_prefix": b,
        "both_prefixes": a["prefix_len"] is not None and b["prefix_len"] is not None,
        "prefix_shortens": (a["prefix_len"] is not None and b["prefix_len"] is not None
                            and b["prefix_len"] < a["prefix_len"]),
        "prefix_nonincreases": (a["prefix_len"] is not None and b["prefix_len"] is not None
                                and b["prefix_len"] <= a["prefix_len"]),
        "prefix_value_decreases": (a["prefix_value"] is not None and b["prefix_value"] is not None
                                   and b["prefix_value"] < a["prefix_value"]),
        "descent_or_prefix_shortens": reg(3, end) < reg(3, start) or
            (a["prefix_len"] is not None and b["prefix_len"] is not None
             and b["prefix_len"] < a["prefix_len"]),
        "descent_or_prefix_appears_or_shortens": reg(3, end) < reg(3, start) or
            (b["prefix_len"] is not None and
             (a["prefix_len"] is None or b["prefix_len"] < a["prefix_len"])),
    }


def main() -> None:
    rows = [row(r, e, m) for (r, e), m in GROWTH.items()]
    Path("prefix_growth_audit.json").write_text(json.dumps(rows, indent=2) + "\n")
    print("r e m start end dReg dBar startReg endReg startI endI startZ endZ | startBits startPrefix(len) endBits endPrefix(len)")
    for x in rows:
        a, b = x["start_prefix"], x["end_prefix"]
        print(f"{x['r']} {x['e']} {x['m']} {x['start']} {x['end']} {x['delta_reg3']} "
              f"{x['delta_barrier']} {x['start_reg3']} {x['end_reg3']} "
              f"{x['start_islands']} {x['end_islands']} {x['start_zeros']} {x['end_zeros']} | "
              f"{a['bits']} {a['prefix']}({a['prefix_len']}) "
              f"{b['bits']} {b['prefix']}({b['prefix_len']})")
    print("\nSummary:")
    for key in ["prefix_shortens", "prefix_nonincreases", "prefix_value_decreases",
                "descent_or_prefix_shortens", "descent_or_prefix_appears_or_shortens"]:
        bad = [f"({x['r']},{x['e']})" for x in rows if not x[key]]
        print(f"{key}: true {16-len(bad)}, false {len(bad)}; false rows={bad}")
    canonical_named = (reg(3, 233013), reg(3, 21845), islands(233013), islands(21845),
                       zero_bits(233013), zero_bits(21845), barrier(233013), barrier(21845))
    coordinator_named = (78, 89, 7, 17, 7, 9, 34, 44)
    assert canonical_named == (83, 76, 9, 15, 8, 7, 37, 38)
    assert canonical_named != coordinator_named
    print(f"named canonical (regStart,regEnd,IStart,IEnd,ZStart,ZEnd,BStart,BEnd)={canonical_named}")
    print(f"named coordinator tuple={coordinator_named}; MATCH={canonical_named == coordinator_named}")


if __name__ == "__main__":
    main()
