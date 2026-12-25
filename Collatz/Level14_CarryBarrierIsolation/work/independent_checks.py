#!/usr/bin/env python3
"""Independent exact-integer audit for Level 14.

This script is supporting evidence only.  The finite contraction statement must
also be certified by ordinary Lean kernel reduction in balanced chunks.
"""

from __future__ import annotations

import csv
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
WORK = LEVEL / "work"
LIMIT = 1 << 14
TIME_MULTIPLIER = 15
MANDATORY = (19, 27, 850)


def nat_size(n: int) -> int:
    return n.bit_length()


def pop_count(n: int) -> int:
    return n.bit_count()


def bit_islands(n: int) -> int:
    return pop_count(n ^ (n >> 1))


def one_runs(n: int) -> int:
    runs = 0
    previous = 0
    while n:
        bit = n & 1
        if bit and not previous:
            runs += 1
        previous = bit
        n >>= 1
    return runs


def barrier_potential(n: int) -> int:
    return nat_size(n) + pop_count(n) + bit_islands(n)


def accelerated_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def double_zero_positions(n: int) -> list[int]:
    if n % 2 == 0:
        return []
    return [p for p in range(1, nat_size(n) + 1) if ((n >> p) % 4) == 0]


def features(n: int) -> dict[str, int | str]:
    islands = bit_islands(n)
    return {
        "orbit": n,
        "nat_size": nat_size(n),
        "pop_count": pop_count(n),
        "bit_islands": islands,
        "one_runs": one_runs(n),
        "barrier_potential": nat_size(n) + pop_count(n) + islands,
        "double_zero_positions": ";".join(map(str, double_zero_positions(n))),
    }


def trajectory(n: int, maximum_time: int) -> list[int]:
    values = [n]
    for _ in range(maximum_time):
        values.append(accelerated_step(values[-1]))
    return values


def first_drop(n: int, measure) -> tuple[int, int, int] | None:
    initial = measure(n)
    value = n
    for k in range(1, TIME_MULTIPLIER * nat_size(n) + 1):
        value = accelerated_step(value)
        if measure(value) < initial:
            return k, value, measure(value)
    return None


def write_csv(path: Path, fieldnames: list[str], rows: list[dict]) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)


def audit_islands() -> dict[str, int]:
    zero_checks = 0
    run_identity_checks = 0
    for n in range(1 << 18):
        assert (bit_islands(n) == 0) == (n == 0)
        zero_checks += 1
        if n:
            assert bit_islands(n) == 2 * one_runs(n) - (n & 1)
            run_identity_checks += 1
    return {
        "xor_zero_iff_zero_checks": zero_checks,
        "xor_run_identity_checks": run_identity_checks,
    }


def audit_cut_and_barriers() -> dict[str, int]:
    cut_checks = 0
    barrier_checks = 0
    high_bit_checks = 0
    carry_counts = Counter()
    for p in range(1, 15):
        q = 1 << p
        for n in range(1, LIMIT, 2):
            hi, lo = divmod(n, q)
            carry, remainder = divmod(3 * lo + 1, q)
            assert n == hi * q + lo
            assert 3 * n + 1 == (3 * hi + carry) * q + remainder
            assert carry in (0, 1, 2)
            carry_counts[carry] += 1
            cut_checks += 1
            if hi % 4 == 0:
                assert (3 * hi + carry) // 4 == 3 * (hi // 4)
                barrier_checks += 1
                value = 3 * n + 1
                high = 3 * (hi // 4)
                # Include positions beyond the most significant bit as well.
                for j in range(p + 2, max(value.bit_length(), high.bit_length() + p + 2) + 2):
                    assert ((value >> j) & 1) == ((high >> (j - p - 2)) & 1)
                    high_bit_checks += 1
    return {
        "odd_positional_cut_checks": cut_checks,
        "double_zero_quotient_checks": barrier_checks,
        "double_zero_high_bit_checks": high_bit_checks,
        "carry_zero_count": carry_counts[0],
        "carry_one_count": carry_counts[1],
        "carry_two_count": carry_counts[2],
    }


def audit_contraction() -> tuple[dict, list[dict], list[dict]]:
    measures = {
        "nat_size": nat_size,
        "pop_count": pop_count,
        "bit_islands": bit_islands,
        "barrier_potential": barrier_potential,
    }
    comparison = {}
    first_drops = {}
    for name, measure in measures.items():
        failures = []
        maximum_k = -1
        maximum_n = None
        maximum_ratio = Fraction(-1)
        maximum_ratio_n = None
        drops = {}
        for n in range(3, LIMIT):
            result = first_drop(n, measure)
            if result is None:
                failures.append(n)
                continue
            k, value, after = result
            drops[n] = (k, value, after)
            if k > maximum_k:
                maximum_k, maximum_n = k, n
            ratio = Fraction(k, nat_size(n))
            if ratio > maximum_ratio:
                maximum_ratio, maximum_ratio_n = ratio, n
        first_drops[name] = drops
        comparison[name] = {
            "tested_inputs": LIMIT - 3,
            "successful_inputs": LIMIT - 3 - len(failures),
            "failure_count": len(failures),
            "failures": failures,
            "maximum_first_drop_k": maximum_k,
            "maximum_first_drop_n": maximum_n,
            "maximum_first_drop_ratio": str(maximum_ratio),
            "maximum_first_drop_ratio_n": maximum_ratio_n,
        }

    drops = first_drops["barrier_potential"]
    assert len(drops) == LIMIT - 3
    all_starts = []
    for n in range(3, LIMIT):
        k, value, after = drops[n]
        row = {"n": n, **features(n)}
        row.update({
            "first_drop_k": k,
            "orbit_at_first_drop": value,
            "potential_at_first_drop": after,
        })
        all_starts.append(row)

    mandatory_rows = []
    mandatory_summary = {}
    for n in MANDATORY:
        maximum_time = TIME_MULTIPLIER * nat_size(n)
        values = trajectory(n, maximum_time)
        initial_potential = barrier_potential(n)
        for k, value in enumerate(values):
            row = {"n": n, "k": k, **features(value)}
            row["strict_drop"] = int(k >= 1 and barrier_potential(value) < initial_potential)
            mandatory_rows.append(row)
        k, value, after = drops[n]
        mandatory_summary[str(n)] = {
            "time_bound": maximum_time,
            "trajectory_rows": len(values),
            "initial": features(n),
            "first_drop_k": k,
            "orbit_at_first_drop": value,
            "potential_at_first_drop": after,
        }

    return {
        "comparison": comparison,
        "mandatory": mandatory_summary,
    }, all_starts, mandatory_rows


def main() -> None:
    print("Level 14 independent exact-integer audit (not a Lean certificate)")
    print(f"Contraction range: 3 <= n < {LIMIT}; 1 <= k <= 15 * Nat.size n")
    island_summary = audit_islands()
    print(f"Island semantics: {island_summary}")
    cut_summary = audit_cut_and_barriers()
    print(f"Cut and double-zero barriers: {cut_summary}")
    contraction_summary, all_starts, mandatory_rows = audit_contraction()

    all_fields = [
        "n", "orbit", "nat_size", "pop_count", "bit_islands", "one_runs",
        "barrier_potential", "double_zero_positions", "first_drop_k",
        "orbit_at_first_drop", "potential_at_first_drop",
    ]
    mandatory_fields = [
        "n", "k", "orbit", "nat_size", "pop_count", "bit_islands", "one_runs",
        "barrier_potential", "double_zero_positions", "strict_drop",
    ]
    write_csv(WORK / "all_starts.csv", all_fields, all_starts)
    write_csv(WORK / "mandatory_trajectories.csv", mandatory_fields, mandatory_rows)

    summary = {
        "scope": "independent Python audit, not a Lean proof",
        "limit": LIMIT,
        "time_multiplier": TIME_MULTIPLIER,
        "islands": island_summary,
        "cut_and_barriers": cut_summary,
        **contraction_summary,
    }
    (WORK / "potential_comparison.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    for name, data in contraction_summary["comparison"].items():
        print(f"{name}: {data}")
    for n in MANDATORY:
        print(f"mandatory {n}: {contraction_summary['mandatory'][str(n)]}")
    print(f"Wrote {len(all_starts)} start rows and {len(mandatory_rows)} mandatory trajectory rows")
    print("All independent assertions passed.")


if __name__ == "__main__":
    main()
