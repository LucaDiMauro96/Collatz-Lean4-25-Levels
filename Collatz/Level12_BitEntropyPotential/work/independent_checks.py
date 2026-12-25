#!/usr/bin/env python3
"""Independent exact-integer audit for Level 12 (initial boundary scan)."""
from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import json

OUT = Path(__file__).resolve().parent


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def accelerated_orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def ordinary_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def ordinary_orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = ordinary_step(n)
    return n


def first_sparse_before_one(n: int):
    """Return (k,S,out), or None after reaching 1 with no strict window.

    Once at 1 with 2*S >= k, the 1<->2 cycle preserves nonnegativity of
    2*S-k, so reaching 1 without a strict window proves that none occurs later.
    """
    x, odds = n, 0
    for k in range(1, 100000):
        odds += x & 1
        x = step(x)
        if 2 * odds < k:
            return k, odds, x
        if x == 1:
            assert 2 * odds >= k
            return None
    raise AssertionError(("no reaching-one certificate", n))


def main() -> None:
    n = 27
    x, odds = n, 0
    margins = []
    for k in range(1, 71):
        odds += x & 1
        x = step(x)
        margins.append(2 * odds - k)
        assert 2 * odds >= k
    assert (x, odds) == (1, 41)
    assert min(margins) == 1
    for j in range(1000):
        k = 70 + 2 * j
        assert 2 * (41 + j) - k == 12
        assert 2 * (42 + j) - (k + 1) == 13

    successes, failures = [], []
    for n in range(3, 16384):
        result = first_sparse_before_one(n)
        if result is None:
            failures.append(n)
        else:
            successes.append((n, *result))
    assert len(successes) + len(failures) == 16381
    assert len(failures) == 1628
    assert 27 in failures
    worst = max(successes, key=lambda row: Fraction(row[1], row[0].bit_length()))
    max_ratio = Fraction(worst[1], worst[0].bit_length())
    assert max_ratio == Fraction(65, 14)
    assert worst[0] == 15929
    assert all(row[1] <= 12 * row[0].bit_length() for row in successes)
    # Hamming weight, zeroBits, and even-step invariance.
    for n in range(10000):
        size, pop = n.bit_length(), n.bit_count()
        if n % 2 == 0:
            out = step(n)
            assert out.bit_count() == pop
            if n >= 2:
                assert out.bit_length() - out.bit_count() == size - pop - 1

    # Positive block inequality with independent odd-count accumulation.
    block_checks = 0
    for n in range(1, 300):
        x, odds = n, 0
        for k in range(80):
            assert ((x.bit_length() - x.bit_count()) + x.bit_count() + k
                    <= (n.bit_length() - n.bit_count()) + n.bit_count() + 2 * odds)
            block_checks += 1
            odds += x & 1
            x = step(x)

    # Exact initial even run and endpoint formulas.
    max_v2 = 0
    for n in range(1, 4097):
        m, r = n, 0
        while m % 2 == 0:
            m //= 2
            r += 1
        max_v2 = max(max_v2, r)
        for k in range(r + 1):
            assert accelerated_orbit(n, k) == 2 ** (r - k) * m
            if k < r:
                assert accelerated_orbit(n, k) % 2 == 0
        assert accelerated_orbit(n, r) == m and m % 2 == 1
        assert r <= n.bit_length() - n.bit_count() < n.bit_length()
    assert max_v2 == 12

    # Trailing-one blocks, including all r=1,2,3,4 formulas.
    trailing_checks = 0
    for r in range(1, 5):
        for m in range(1, 128, 2):
            n = 2 ** r * m - 1
            for k in range(r):
                assert accelerated_orbit(n, k) % 2 == 1
            out = accelerated_orbit(n, r)
            assert out == 3 ** r * m - 1 and out % 2 == 0
            assert n.bit_count() == (m - 1).bit_count() + r
            assert n.bit_length() == (m - 1).bit_length() + r
            assert (n.bit_length() - n.bit_count()
                    == (m - 1).bit_length() - (m - 1).bit_count())
            for a, b in ((1, 1), (2, 1), (3, 2)):
                assert (a * n.bit_length() + b * n.bit_count()
                        == a * (m - 1).bit_length() + b * (m - 1).bit_count()
                        + (a + b) * r)
            trailing_checks += 1

    # Exact-time ordinary/accelerated bridge.
    time_checks = 0
    for n in range(64):
        x, odds = n, 0
        for k in range(33):
            assert ordinary_orbit(n, k + odds) == x
            time_checks += 1
            odds += x & 1
            x = step(x)

    # The (2,1)-potential can drop while size and numerical value do not.
    assert accelerated_orbit(19, 8) == 20
    assert 2 * 20 .bit_length() + 20 .bit_count() < 2 * 19 .bit_length() + 19 .bit_count()
    assert 20 .bit_length() == 19 .bit_length() and 20 >= 19
    assert accelerated_orbit(35, 3) == 40
    assert 2 * 40 .bit_length() + 40 .bit_count() == 14
    assert 2 * 35 .bit_length() + 35 .bit_count() == 15

    summary = {
        "range": "3 <= n < 16384",
        "cases": 16381,
        "strict_witness_before_one": len(successes),
        "no_strict_witness_even_after_one": len(failures),
        "first_failure": failures[0],
        "failure_examples": failures[:30],
        "successful_max_first_ratio": str(max_ratio),
        "successful_worst_n_k_odds_out": list(worst),
        "n27": {"orbit70": 1, "odds70": 41, "min_margin_through70": min(margins),
                "even_tail_margin": 12, "odd_tail_margin": 13},
        "hamming_even_inputs": 10000,
        "block_checks": block_checks,
        "initial_even_run_inputs": 4096,
        "max_v2": max_v2,
        "trailing_one_block_checks": trailing_checks,
        "exact_time_checks": time_checks,
        "same_time_carry_counterexamples": [19, 35],
        "status": "PASS",
    }
    (OUT / "audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
