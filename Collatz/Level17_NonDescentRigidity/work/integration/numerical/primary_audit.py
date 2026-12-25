#!/usr/bin/env python3
"""Primary direct-orbit audit for Level 17. Standard library only.

The accelerated step is evaluated directly on Python arbitrary-precision
integers. Every visited prefix is checked against a closed correction sum,
the sharp correction bound, and exact rational forms. No Lean is invoked.
"""
from __future__ import annotations

import csv
import json
import resource
from fractions import Fraction
from pathlib import Path

LOW = 3
HIGH = 4096
CHUNK_SIZE = 256
OUT = Path(__file__).resolve().parent / "data"


def accelerated_step(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def closed_correction(word: tuple[int, ...]) -> int:
    """Sum 3^(S-S_i) 2^(i-1), i one-based and S_i counted through i."""
    total_odds = sum(word)
    odds_seen = 0
    answer = 0
    for i, bit in enumerate(word, start=1):
        if bit:
            odds_seen += 1
            answer += 3 ** (total_odds - odds_seen) * 2 ** (i - 1)
    return answer


def odd_suffix(word: tuple[int, ...]) -> bool:
    odds = sum(word)
    return word == (0,) * (len(word) - odds) + (1,) * odds


def word_string(word: tuple[int, ...]) -> str:
    return "".join(str(bit) for bit in word)


def validate_row(n: int, row: dict, prior_rows: list[dict], stats: dict) -> None:
    k, x, S, C = row["k"], row["orbit"], row["cycle_odds"], row["correction"]
    word, p2, p3 = row["word_tuple"], row["two_pow"], row["three_pow"]
    rhs, bound = row["affine_rhs"], row["correction_bound"]

    assert len(word) == k and S == sum(word) and S <= k
    assert C == closed_correction(word)
    assert p2 * x == rhs and rhs % p2 == 0
    assert bound == (p3 - 2**S) * 2 ** (k - S)
    assert C <= bound
    assert 2**S * (C + p2) <= p3 * p2
    assert C + p2 <= p3 * 2 ** (k - S)
    assert (C > 0) == (S > 0)

    suffix = odd_suffix(word)
    assert (C == bound) == suffix
    assert (2**S * (C + p2) == p3 * p2) == suffix
    assert (C + p2 == p3 * 2 ** (k - S)) == suffix

    had_earlier_drop = any(old["orbit"] < n for old in prior_rows[1:])
    has_drop = had_earlier_drop or (k >= 1 and x < n)
    antecedent = p2 >= 2 * p3 and C < p3 * n
    assert not antecedent or has_drop

    non_descent = not had_earlier_drop and n <= x
    if non_descent:
        assert p2 * n <= rhs
        if p3 < p2:
            assert (p2 - p3) * n <= C

    if n > 0:
        # Exactly 3^S * (1 + C / (3^S*n)), without float rounding.
        rational_rhs = p3 * (1 + Fraction(C, p3 * n))
        assert rational_rhs == p3 + Fraction(C, n)
        assert p2 * x == n * rational_rhs
        assert (p2 < rational_rhs) == (x > n)
        assert (p2 == rational_rhs) == (x == n)
        if non_descent:
            assert p2 <= rational_rhs

    stats["prefixes"] += 1
    stats["closed_sum_checks"] += 1
    stats["bound_checks"] += 1
    stats["rational_checks"] += int(n > 0)
    stats["bound_equality_prefixes"] += int(suffix)
    stats["criterion_checks"] += 1


def direct_prefix(n: int, horizon: int, stats: dict):
    """Yield rows k=0..horizon; C uses the forward natural recursion."""
    x, S, C = n, 0, 0
    word: tuple[int, ...] = ()
    rows: list[dict] = []
    for k in range(horizon + 1):
        p2, p3 = 1 << k, 3**S
        row = {
            "n": n, "k": k, "orbit": x, "nat_size": n.bit_length(),
            "cycle_odds": S, "correction": C, "two_pow": p2, "three_pow": p3,
            "affine_rhs": p3 * n + C,
            "correction_bound": (p3 - (1 << S)) * (1 << (k - S)),
            "word_tuple": word, "parity_word": word_string(word),
            "odd_suffix": int(odd_suffix(word)),
        }
        validate_row(n, row, rows, stats)
        rows.append(row)
        yield row

        bit = x & 1
        word = word + (bit,)
        if bit:
            x = (3 * x + 1) // 2
            C = 3 * C + (1 << k)
            S += 1
        else:
            x //= 2


def first_drop_trace(n: int, stats: dict) -> list[dict]:
    horizon = 12 * n.bit_length()
    rows: list[dict] = []
    for row in direct_prefix(n, horizon, stats):
        rows.append(row)
        if row["k"] >= 1 and row["orbit"] < n:
            return rows
    raise AssertionError(f"no drop for n={n} through horizon {horizon}")


def edge_case_audit(stats: dict) -> None:
    # Includes n=0, k=0, S=0, both recursions, and trajectories beyond drops.
    for n in range(17):
        for _ in direct_prefix(n, 12, stats):
            pass

    # Explicit strictness counterexample at a non-descending closed prefix.
    rows = list(direct_prefix(1, 2, stats))
    last = rows[-1]
    assert last["orbit"] == 1 and last["cycle_odds"] == 1
    assert last["correction"] == 1 and last["two_pow"] == 4
    rational_rhs = 3 * (1 + Fraction(last["correction"], 3 * 1))
    assert rational_rhs == 4 and not (4 < rational_rhs)
    assert all(row["orbit"] >= 1 for row in rows[1:])


def write_csv(path: Path, fieldnames: list[str], rows: list[dict]) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    OUT.mkdir(exist_ok=True)
    (OUT / "chunks").mkdir(exist_ok=True)
    stats = {key: 0 for key in (
        "prefixes", "closed_sum_checks", "bound_checks", "rational_checks",
        "bound_equality_prefixes", "criterion_checks")}
    edge_case_audit(stats)

    records: list[dict] = []
    for n in range(LOW, HIGH):
        rows = first_drop_trace(n, stats)
        last = rows[-1]
        j = last["k"]
        assert j <= 12 * n.bit_length()
        assert all(row["orbit"] >= n for row in rows[1:-1])
        records.append({
            "n": n, "nat_size": n.bit_length(), "drop_bound": 12 * n.bit_length(),
            "first_drop": j, "drop_value": last["orbit"],
            "previous_orbit": rows[-2]["orbit"],
            "max_orbit": max(row["orbit"] for row in rows),
            "cycle_odds": last["cycle_odds"], "correction": last["correction"],
            "two_pow": last["two_pow"], "three_pow": last["three_pow"],
            "affine_rhs": last["affine_rhs"], "correction_bound": last["correction_bound"],
            "parity_word": last["parity_word"],
        })

    assert len(records) == HIGH - LOW == 4093
    fields = list(records[0])
    write_csv(OUT / "first_drop.csv", fields, records)

    chunk_ranges = []
    for chunk in range(16):
        lo = LOW + chunk * CHUNK_SIZE
        hi = min(HIGH, lo + CHUNK_SIZE)
        selected = [record for record in records if lo <= record["n"] < hi]
        assert len(selected) == hi - lo
        name = f"chunk_{chunk:02d}.csv"
        write_csv(OUT / "chunks" / name, fields, selected)
        chunk_ranges.append({
            "chunk": chunk, "file": name, "lo_inclusive": lo, "hi_exclusive": hi,
            "inputs": len(selected), "max_first_drop": max(r["first_drop"] for r in selected),
        })
    assert sum(chunk["inputs"] for chunk in chunk_ranges) == 4093

    maximum = max(record["first_drop"] for record in records)
    maximizers = [record["n"] for record in records if record["first_drop"] == maximum]
    ratio_best = records[0]
    for record in records[1:]:
        if record["first_drop"] * ratio_best["nat_size"] > ratio_best["first_drop"] * record["nat_size"]:
            ratio_best = record
    ratio_maximizers = [record["n"] for record in records
        if record["first_drop"] * ratio_best["nat_size"]
        == ratio_best["first_drop"] * record["nat_size"]]
    assert maximum == 81 and maximizers == [703, 1407]
    assert records[27 - LOW]["first_drop"] == 59
    assert ratio_maximizers == [27]

    extremal_rows: list[dict] = []
    for n in [27] + maximizers:
        throwaway_stats = {key: 0 for key in stats}
        extremal_rows.extend(first_drop_trace(n, throwaway_stats))
    trajectory_fields = [
        "n", "k", "orbit", "nat_size", "cycle_odds", "correction",
        "two_pow", "three_pow", "affine_rhs", "correction_bound",
        "parity_word", "odd_suffix",
    ]
    write_csv(OUT / "extremal_trajectories.csv", trajectory_fields, extremal_rows)

    top = sorted(records, key=lambda r: (-r["first_drop"], r["n"]))[:20]
    summary = {
        "schema": "collatz-level17-primary-audit-v1", "status": "PASS",
        "range": {"lo_inclusive": LOW, "hi_exclusive": HIGH, "inputs": len(records)},
        "nat_size_convention": "Python int.bit_length; binary representation length; Nat.size(0)=0",
        "all_first_drops_within_12_nat_size": True,
        "maximum_first_drop": maximum, "maximum_first_drop_inputs": maximizers,
        "n27": {
            "first_drop": records[27 - LOW]["first_drop"],
            "drop_value": records[27 - LOW]["drop_value"], "nat_size": 5,
            "drop_bound": 60, "is_unique_maximum_first_drop": False,
        },
        "maximum_drop_to_nat_size_ratio": {
            "inputs": ratio_maximizers, "first_drop": ratio_best["first_drop"],
            "nat_size": ratio_best["nat_size"],
            "exact_ratio": f"{ratio_best['first_drop']}/{ratio_best['nat_size']}",
        },
        "minimum_bound_slack": min(r["drop_bound"] - r["first_drop"] for r in records),
        "total_accelerated_steps_to_first_drop": sum(r["first_drop"] for r in records),
        "checks": stats,
        "top_20_by_first_drop": [
            {"n": r["n"], "first_drop": r["first_drop"], "drop_value": r["drop_value"]}
            for r in top],
        "chunks": chunk_ranges, "extremal_trajectory_inputs": [27] + maximizers,
        "strictness_counterexample": {
            "n": 1, "k": 2, "S": 1, "C": 1, "orbit": 1, "rational_rhs": "4",
            "two_pow": 4, "non_descent": True, "strict_inequality": False,
        },
        "global_collatz_or_drift_claim": False,
    }
    with (OUT / "primary_summary.json").open("w", encoding="utf-8") as handle:
        json.dump(summary, handle, indent=2, sort_keys=True)
        handle.write("\n")

    print(json.dumps({"status": "PASS", "inputs": len(records), "maximum": maximum,
                      "maximizers": maximizers, "n27": 59, "checks": stats}, sort_keys=True))
    print(f"Python primary ru_maxrss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__ == "__main__":
    main()
