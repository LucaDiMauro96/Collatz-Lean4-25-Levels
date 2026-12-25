#!/usr/bin/env python3
"""Independent exact-integer audit for Level 16; not a Lean certificate."""
from pathlib import Path
from fractions import Fraction
import csv
import json

LEVEL = Path(__file__).resolve().parents[1]
LIMIT = 1 << 16
GROWTH = [
    (1, 1, 25), (1, 2, 227), (1, 3, 6371), (1, 4, 116507),
    (2, 1, 1), (2, 2, 33), (2, 3, 97), (2, 4, 4873),
    (3, 1, 1), (3, 2, 63), (3, 3, 259), (3, 4, 771),
    (4, 1, 1), (4, 2, 1), (4, 3, 1), (4, 4, 65),
]


def size(n): return n.bit_length()
def pc(n): return n.bit_count()
def islands(n): return pc(n ^ (n >> 1))
def zeros(n): return size(n) - pc(n)
def potential(n): return size(n) + pc(n) + islands(n)
def reg(n, w=3): return w * size(n) + 2 * pc(n) + islands(n)
def step(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def has00(n, p): return (n // (1 << p)) % 4 == 0


def first_drop(n, cmax=15):
    initial = reg(n)
    x = n
    for k in range(1, cmax * size(n) + 1):
        x = step(x)
        if reg(x) < initial:
            return k, x, reg(x)
    return None


def audit_structure():
    bound_checks = pigeonhole_checks = recurrence_checks = 0
    for n in range(1, LIMIT):
        assert islands(n) <= 2 * pc(n)
        assert islands(n) <= 2 * zeros(n) + 2
        bound_checks += 2
        if zeros(n) >= islands(n) + 1:
            assert any(has00(n, p) for p in range(size(n)))
            pigeonhole_checks += 1
        if n % 2 == 0 and n // 2:
            assert reg(n // 2) + 3 + (n // 2) % 2 == reg(n)
            recurrence_checks += 1
    assert step(35) == 53
    assert islands(53) == islands(35) + 2
    assert zeros(53) == zeros(35) - 1
    assert reg(53) == reg(35) + 4
    return {"structural_bound_checks": bound_checks,
            "pigeonhole_checks": pigeonhole_checks,
            "regularized_even_recurrence_checks": recurrence_checks,
            "counterexample_35_53": {"islands": [3, 5], "zeroBits": [3, 2],
                                     "barrierPotential": [12, 15], "regPotential3": [27, 31]}}


def audit_reg():
    rows = []
    failures12 = []
    max_ratio = Fraction(0)
    max_ratio_inputs = []
    max_earliest = (0, None)
    for n in range(3, LIMIT):
        result = first_drop(n)
        assert result is not None, n
        k, x, after = result
        rows.append({"n": n, "size": size(n), "reg0": reg(n),
                     "first_k": k, "orbit": x, "reg_after": after})
        if k > 12 * size(n):
            failures12.append(n)
        ratio = Fraction(k, size(n))
        if ratio > max_ratio:
            max_ratio, max_ratio_inputs = ratio, [n]
        elif ratio == max_ratio:
            max_ratio_inputs.append(n)
        if k > max_earliest[0]:
            max_earliest = (k, n)
    with (LEVEL / "work/reg_profiles.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    assert first_drop(31) == (61, 20, 23)
    x = 31
    for _ in range(60):
        x = step(x)
        assert reg(x) >= reg(31)
    return {"starts": len(rows), "c12_failures": failures12,
            "c12_failure_count": len(failures12),
            "max_ratio": str(max_ratio), "max_ratio_inputs": max_ratio_inputs,
            "least_integer_c_reg": (max_ratio.numerator + max_ratio.denominator - 1) // max_ratio.denominator,
            "maximum_earliest_drop": {"k": max_earliest[0], "n": max_earliest[1]},
            "n31": {"reg0": 26, "no_drop_through_60": True, "first_k": 61,
                    "orbit": 20, "reg_after": 23}}


def audit_growth():
    records = []
    for r, e, m in GROWTH:
        n = 2 ** r * m - 1
        block = 3 ** r * m - 1
        assert block % (2 ** e) == 0
        q = block // (2 ** e)
        assert potential(q) > potential(n)
        record = {"r": r, "e": e, "m": m, "n": n, "q": q,
                  "delta_islands": islands(q) - islands(n),
                  "delta_zeroBits": zeros(q) - zeros(n),
                  "delta_barrierPotential": potential(q) - potential(n),
                  "delta_regPotential3": reg(q) - reg(n),
                  "zeroBits_initial": zeros(n), "zeroBits_final": zeros(q)}
        records.append(record)
    with (LEVEL / "work/growth_compensation.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)
    return {"count": len(records),
            "reg_growth_count": sum(r["delta_regPotential3"] > 0 for r in records),
            "reg_drop_count": sum(r["delta_regPotential3"] < 0 for r in records),
            "reg_zero_count": sum(r["delta_regPotential3"] == 0 for r in records),
            "zeroBits_decrease_count": sum(r["delta_zeroBits"] < 0 for r in records),
            "zeroBits_increase_count": sum(r["delta_zeroBits"] > 0 for r in records),
            "zeroBits_unchanged_count": sum(r["delta_zeroBits"] == 0 for r in records),
            "records": records}


def main():
    print("Level 16 independent exact-integer audit (not a Lean proof)")
    summary = {"scope": "external audit only", "limit": LIMIT,
               "structure": audit_structure(), "reg": audit_reg(), "growth": audit_growth()}
    (LEVEL / "work/audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    print("All independent assertions passed")


if __name__ == "__main__":
    main()
