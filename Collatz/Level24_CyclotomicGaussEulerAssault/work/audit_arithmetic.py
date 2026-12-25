#!/usr/bin/env python3
"""Independent exact-integer audit for Level 23; no Lean/Lake invocation."""
import json
from pathlib import Path

OUT = Path(__file__).resolve().parent / "arithmetic_audit.json"


def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n, k):
    for _ in range(k):
        n = step(n)
    return n


def data(n, k):
    odds = 0
    correction = 0
    for j in range(k):
        if n % 2:
            odds += 1
            correction = 3 * correction + 2**j
        n = step(n)
    return odds, correction


def weighted_sum(n, k):
    total_odds = data(n, k)[0]
    total = 0
    for j in range(k):
        if orbit(n, j) % 2:
            total += 3 ** (total_odds - 1 - data(n, j)[0]) * 2**j
    return total


def words(k):
    result = [[]]
    for _ in range(k):
        result = [w + [bit] for w in result for bit in (False, True)]
    return result


def word_data(w):
    odds = correction = 0
    for j, bit in enumerate(w):
        if bit:
            odds += 1
            correction = 3 * correction + 2**j
    return odds, correction


def main():
    affine = weighted = caps = strict_odd = frozen = 0
    for n in range(129):
        for k in range(65):
            s, c = data(n, k)
            assert 2**k * orbit(n, k) == 3**s * n + c
            affine += 1
            assert c == weighted_sum(n, k)
            weighted += 1
            assert c * 2**s <= (3**s - 2**s) * 2**k
            caps += 1
            if k and orbit(n, k - 1) % 2:
                assert 2 ** (k - 1) <= c
                strict_odd += 1
            if k and all(orbit(n, j) % 2 == 0 for j in range(k)):
                assert c == 0
                frozen += 1
            # Exact scaled non-descent example on the no-drop orbit n=1.
            if n == 1 and k == 2:
                assert c == 1 and s == 1
                assert 3**s * n + c < 2 ** (k + 1) * n
                assert orbit(n, k + 1) >= n
                assert 2**k * n <= 3**s * n + c

    maxima = []
    critical_checks = 0
    for k in range(13):
        corrections = []
        criticals = []
        for w in words(k):
            s, c = word_data(w)
            if 3**s < 2**k:
                gap = 2**k - 3**s
                crit = c // gap + 1
                assert c < gap * crit
                if crit:
                    assert not c < gap * (crit - 1)
                for n in range(41):
                    assert (crit <= n) == (c < gap * n)
                    critical_checks += 1
                corrections.append(c)
                criticals.append(crit)
        maxima.append({
            "k": k,
            "eligible_words": len(corrections),
            "max_wordCorrection": max(corrections, default=0),
            "max_nCrit": max(criticals, default=0),
        })

    cyclotomic = 0
    assert 3**2 % 8 == 1
    for k in range(3, 25):
        assert 3 ** (2 ** (k - 2)) % (2**k) == 1
        cyclotomic += 1

    report = {
        "status": "PASS",
        "affine_identity_checks": affine,
        "weighted_odd_sum_checks": weighted,
        "crossmultiplied_cap_checks": caps,
        "odd_last_lower_bound_checks": strict_odd,
        "all_even_prefix_freeze_checks": frozen,
        "critical_threshold_checks": critical_checks,
        "cyclotomic_checks_k_3_through_24": cyclotomic,
        "maxima": maxima,
        "scaled_tail_example": {"n": 1, "k": 2, "m": 1,
            "unscaled_inequality_true": True, "strict_descent": False},
        "limitations": "Exact finite computations only; FSNT and NoCompensatedDropWindow remain open.",
    }
    OUT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
