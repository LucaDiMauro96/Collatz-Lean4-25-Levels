#!/usr/bin/env python3
"""Exact external audit of the Level 22 finite ReachesOne certificate.

This mirrors, but does not replace, the ordinary Lean kernel check.  It uses
only exact Python integers.  The two hitting-time computations are independent
in control flow: direct accelerated iteration and grouped ordinary Collatz
steps.  No floating point, randomness, timestamps, or external packages occur.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

START = 1
LENGTH = 4096
TIME_BOUND = 151
EXPECTED_MAX_TIME = 150
EXPECTED_MAXIMIZERS = [3711]
EXPECTED_SCAN_CHECKS = 209_867
EXPECTED_PEAK = 638_468
EXPECTED_PEAK_STARTS = [
    1819, 1915, 2047, 2155, 2425, 2553, 2729, 2873,
    3071, 3233, 3638, 3639, 3830, 3831, 4094, 4095,
]
EXPECTED_TIMES_SHA256 = "b66b0b76b22592c89319cc1967c171200b2aaf7c32d684586c40e37f0bb62530"


def accelerated_step(n: int) -> int:
    """Exact translation of `if Even n then n/2 else (3*n+1)/2` on Nat."""
    assert n >= 0
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def reaches_one_search(current: int, times: range) -> bool:
    """Exact iterative equivalent of the list-recursive Lean Boolean scan."""
    for _ in times:
        if current == 1:
            return True
        current = accelerated_step(current)
    return False


def reaches_one_within(n: int, bound: int) -> bool:
    return reaches_one_search(n, range(bound))


def grouped_ordinary_time(n: int) -> int:
    """Group ordinary Collatz steps into accelerated steps, stopping at one."""
    current = n
    elapsed = 0
    while current != 1:
        if current % 2 == 0:
            current //= 2
        else:
            current = 3 * current + 1
            assert current % 2 == 0
            current //= 2
        elapsed += 1
        assert elapsed <= EXPECTED_MAX_TIME, (n, elapsed)
    return elapsed


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--check", action="store_true",
        help="compare generated artifacts byte-for-byte instead of rewriting them",
    )
    args = parser.parse_args()
    out_dir = Path(__file__).resolve().parent

    starts = list(range(START, START + LENGTH))
    assert len(starts) == 4096 and starts[0] == 1 and starts[-1] == 4096

    times: list[int] = []
    peaks: list[int] = []
    boundary_comparisons = 0

    for n in starts:
        # Direct orbit values at all candidate times 0,...,150.  Continuing
        # after a first hit is intentional: it audits the whole bounded search,
        # including the genuine 1 <-> 2 cycle.
        orbit = [n]
        for _ in range(EXPECTED_MAX_TIME):
            orbit.append(accelerated_step(orbit[-1]))
        assert len(orbit) == TIME_BOUND
        hits = [k for k, value in enumerate(orbit) if value == 1]
        assert hits, n
        first = hits[0]
        times.append(first)
        peaks.append(max(orbit[: first + 1]))

        # The grouped ordinary-Collatz computation must give the same first
        # accelerated hitting time for every one of the 4096 starts.
        assert grouped_ordinary_time(n) == first, n

        # Compare fused-search semantics with direct orbit membership at the
        # empty bound, first-hit boundary, next bound, and the sharp endpoints.
        candidates = {0, 1, first, first + 1, 150, 151}
        for bound in sorted(bound for bound in candidates if 0 <= bound <= 151):
            expected = any(value == 1 for value in orbit[:bound])
            actual = reaches_one_within(n, bound)
            assert actual == expected, (n, bound, first, actual, expected)
            boundary_comparisons += 1

    max_time = max(times)
    maximizers = [n for n, first in zip(starts, times) if first == max_time]
    bound_150_failures = [n for n in starts if not reaches_one_within(n, 150)]
    assert max_time == EXPECTED_MAX_TIME
    assert maximizers == EXPECTED_MAXIMIZERS
    assert bound_150_failures == EXPECTED_MAXIMIZERS
    assert all(reaches_one_within(n, TIME_BOUND) for n in starts)
    assert not all(reaches_one_within(n, 150) for n in starts)

    scan_checks = sum(first + 1 for first in times)
    assert scan_checks == EXPECTED_SCAN_CHECKS
    max_peak = max(peaks)
    peak_starts = [n for n, peak in zip(starts, peaks) if peak == max_peak]
    assert max_peak == EXPECTED_PEAK
    assert peak_starts == EXPECTED_PEAK_STARTS

    # A stable digest of the complete table, not merely aggregate statistics.
    encoded_times = b"".join(first.to_bytes(2, "little") for first in times)
    times_sha256 = hashlib.sha256(encoded_times).hexdigest()
    assert times_sha256 == EXPECTED_TIMES_SHA256

    manifest = {
        "accelerated_semantics": "n//2 if n is even, else (3*n+1)//2; time zero included",
        "bound_150_failures": bound_150_failures,
        "certificate_at_151": True,
        "certificate_at_150": False,
        "first_times_encoding": "4096 unsigned 16-bit little-endian values in increasing n order",
        "first_times_uint16_le_sha256": times_sha256,
        "fused_direct_boundary_comparisons": boundary_comparisons,
        "grouped_ordinary_time_checks": LENGTH,
        "max_first_accelerated_time": max_time,
        "max_time_maximizers": maximizers,
        "max_value_through_first_hit": max_peak,
        "max_value_starts": peak_starts,
        "start_range": {"first": starts[0], "last": starts[-1], "length": len(starts)},
        "time_range": {"bound": TIME_BOUND, "first": 0, "last": TIME_BOUND - 1},
        "total_fused_scan_checks_at_151": scan_checks,
    }
    manifest_text = json.dumps(manifest, indent=2, sort_keys=True) + "\n"

    rows = ["n,first_accelerated_time,peak_through_first_hit"]
    rows.extend(
        f"{n},{first},{peak}" for n, first, peak in zip(starts, times, peaks)
    )
    table_text = "\n".join(rows) + "\n"

    artifacts = {
        "finite_certificate_audit.json": manifest_text,
        "finite_certificate_times.csv": table_text,
    }
    for name, text in artifacts.items():
        path = out_dir / name
        if args.check:
            assert path.read_text(encoding="utf-8") == text, name
        else:
            path.write_text(text, encoding="utf-8")

    print(json.dumps(manifest, indent=2, sort_keys=True))
    print("AUDIT OK" + ("; artifacts byte-identical" if args.check else "; artifacts written"))


if __name__ == "__main__":
    main()
