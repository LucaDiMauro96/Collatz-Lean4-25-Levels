#!/usr/bin/env python3
"""Independent exact-integer Level-15 audit; not a Lean certificate."""
from fractions import Fraction
from pathlib import Path
import csv
import json

LEVEL = Path(__file__).resolve().parents[1]
LIMIT = 1 << 16


def size(n):
    return n.bit_length()


def pop_count(n):
    return n.bit_count()


def islands(n):
    return pop_count(n ^ (n >> 1))


def potential(n):
    return size(n) + pop_count(n) + islands(n)


def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def first_drop(n, multiplier=15):
    initial = potential(n)
    value = n
    for k in range(1, multiplier * size(n) + 1):
        value = step(value)
        if potential(value) < initial:
            return k, value, potential(value)
    return None


def has_double_zero(n, p):
    return (n // (1 << p)) % 4 == 0


def audit_local_laws():
    even_checks = mod4_one = mod4_two = 0
    telescopic_checks = run_checks = barrier_shift_checks = barrier_create_checks = 0
    telescopic_requested_failures = []
    for n in range(2, LIMIT, 2):
        m = n // 2
        assert islands(m) + m % 2 == islands(n)
        assert potential(m) + 1 + m % 2 == potential(n)
        even_checks += 1
        if n % 4 == 0:
            assert potential(m) + 1 == potential(n)
            mod4_one += 1
        else:
            assert potential(m) + 2 == potential(n)
            mod4_two += 1
        for p in range(15):
            if has_double_zero(n, p + 1):
                assert has_double_zero(m, p)
                barrier_shift_checks += 1
        if n % 8 == 0:
            assert has_double_zero(n, 0) and has_double_zero(n, 1)
            barrier_create_checks += 1
    assert potential(2) == 5 and potential(1) == 3
    assert islands(2) == 2 and islands(1) == 1
    for n in range(1, LIMIT):
        for e in range(17):
            q = 1 << e
            if n % q == 0 and n >= q:
                quotient = n // q
                correction = quotient % 2 if e else 0
                if potential(quotient) + e != potential(n):
                    telescopic_requested_failures.append((n, e))
                assert potential(quotient) + e + correction == potential(n)
                telescopic_checks += 1
    for r in range(1, 16):
        for m in range(1, LIMIT, 2):
            n = (1 << r) * m - 1
            if n >= LIMIT:
                break
            assert islands(n) == islands(m - 1) + 1
            run_checks += 1
    return {
        "even_step_pairs": even_checks,
        "drop_one_mod4_zero": mod4_one,
        "drop_two_mod4_two": mod4_two,
        "telescopic_cases_with_quotient_parity_correction": telescopic_checks,
        "requested_telescopic_failure_count": len(telescopic_requested_failures),
        "requested_telescopic_first_failures": telescopic_requested_failures[:20],
        "odd_run_plus_one_cases": run_checks,
        "double_zero_shift_cases": barrier_shift_checks,
        "double_zero_mod8_cases": barrier_create_checks,
    }


def audit_finite():
    rows = []
    failures12 = []
    no_drop15 = []
    maximum_ratio = Fraction(0)
    maximum_ratio_inputs = []
    maximum_earliest = (0, None)
    for n in range(3, LIMIT):
        result = first_drop(n)
        if result is None:
            no_drop15.append(n)
            continue
        k, value, after = result
        ratio = Fraction(k, size(n))
        if ratio > maximum_ratio:
            maximum_ratio = ratio
            maximum_ratio_inputs = [n]
        elif ratio == maximum_ratio:
            maximum_ratio_inputs.append(n)
        if k > maximum_earliest[0]:
            maximum_earliest = (k, n)
        c12_ok = k <= 12 * size(n)
        if not c12_ok:
            failures12.append(n)
        rows.append({
            "n": n,
            "size": size(n),
            "P0": potential(n),
            "first_drop_k": k,
            "orbit_at_first_drop": value,
            "P_at_first_drop": after,
            "c12_ok": int(c12_ok),
        })
    assert not no_drop15, no_drop15[:20]
    assert len(rows) == LIMIT - 3
    assert first_drop(31) == (62, 10, 10)
    n31 = 31
    value = n31
    for k in range(1, 61):
        value = step(value)
        assert potential(value) >= potential(n31)
    with (LEVEL / "work/finite_profile.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    return {
        "starts": len(rows),
        "window_used_for_scan": "1 <= k <= 15*size(n)",
        "no_drop_within_15": no_drop15,
        "c12_failure_count": len(failures12),
        "c12_failures": failures12,
        "maximum_first_drop_ratio": str(maximum_ratio),
        "maximum_ratio_inputs": maximum_ratio_inputs,
        "least_integer_constant_on_range": (maximum_ratio.numerator + maximum_ratio.denominator - 1) // maximum_ratio.denominator,
        "maximum_earliest_drop": {"k": maximum_earliest[0], "n": maximum_earliest[1]},
        "n31": {"P0": 11, "no_drop_k_1_to_60": True, "first_k": 62, "orbit": 10, "P_after": 10},
    }


def main():
    print("Level 15 independent exact-integer audit (not a Lean proof)")
    local = audit_local_laws()
    finite = audit_finite()
    summary = {"scope": "external audit only", "limit": LIMIT, "local_laws": local, "finite": finite}
    (LEVEL / "work/audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    print("All independent assertions passed")


if __name__ == "__main__":
    main()
