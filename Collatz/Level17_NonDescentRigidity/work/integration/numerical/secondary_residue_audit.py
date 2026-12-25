#!/usr/bin/env python3
"""Second, independent Level-17 implementation: residues plus affine values.

No direct-orbit code is used. Starting with n modulo 2^H, each step reduces
both the residue and its modulus. The orbit value is reconstructed by exact
division from 2^k*x = 3^S*n+C, where C is evaluated by its closed sum.
"""
from __future__ import annotations

import csv
import json
import resource
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
DATA = BASE / "data"


def correction_sum(bits: tuple[int, ...]) -> int:
    s = bits.count(1)
    seen = 0
    terms = []
    for pos, bit in enumerate(bits, 1):
        if bit == 1:
            seen += 1
            terms.append(pow(3, s - seen) * pow(2, pos - 1))
    return sum(terms)


def affine_prefix(n: int, horizon: int):
    """Independent residue/affine replay, returning all prefixes through H."""
    answer = []
    residue = n % (1 << horizon)
    modulus = 1 << horizon
    bits: tuple[int, ...] = ()
    for k in range(horizon + 1):
        if k:
            bit = residue & 1
            bits = bits + (bit,)
            residue = ((3 * residue + 1) // 2 if bit else residue // 2) % (modulus // 2)
            modulus //= 2
        s = bits.count(1)
        c = correction_sum(bits)
        denominator = 1 << k
        numerator = 3**s * n + c
        assert numerator % denominator == 0
        x = numerator // denominator
        answer.append({
            "n": n, "k": k, "orbit": x, "nat_size": n.bit_length(),
            "cycle_odds": s, "correction": c, "two_pow": denominator,
            "three_pow": 3**s, "affine_rhs": numerator,
            "correction_bound": (3**s - 2**s) * 2 ** (k - s),
            "parity_word": "".join(map(str, bits)),
            "odd_suffix": int(bits == (0,) * (k - s) + (1,) * s),
            "bits": bits,
        })
    assert len(answer) == horizon + 1
    return answer


def check_prefixes(n: int, rows: list[dict], counters: dict) -> None:
    drops_before = False
    for k, row in enumerate(rows):
        assert row["k"] == k
        bits = row["bits"]
        s, c = row["cycle_odds"], row["correction"]
        x, p2, p3 = row["orbit"], row["two_pow"], row["three_pow"]
        assert bits == tuple(int(char) for char in row["parity_word"])
        assert len(bits) == k and sum(bits) == s <= k
        assert c == correction_sum(bits)
        assert p2 * x == p3 * n + c
        assert c <= row["correction_bound"]
        assert (c > 0) == (s > 0)
        assert pow(2, s) * (c + p2) <= p3 * p2
        assert c + p2 <= p3 * pow(2, k - s)

        expected_suffix = (0,) * (k - s) + (1,) * s
        is_suffix = bits == expected_suffix
        assert (c == row["correction_bound"]) == is_suffix
        assert (pow(2, s) * (c + p2) == p3 * p2) == is_suffix

        dropped_now = k > 0 and x < n
        has_drop = drops_before or dropped_now
        if p2 >= 2 * p3 and c < p3 * n:
            assert has_drop
        if not drops_before and n <= x:
            assert p2 * n <= p3 * n + c
            if p3 < p2:
                assert (p2 - p3) * n <= c
            if n:
                target = p3 * (Fraction(1) + Fraction(c, p3 * n))
                assert p2 <= target
                assert (p2 == target) == (x == n)
        if n:
            target = p3 * (Fraction(1) + Fraction(c, p3 * n))
            assert target == p3 + Fraction(c, n)
            assert p2 * x == n * target
            assert (p2 < target) == (n < x)

        counters["prefixes"] += 1
        counters["affine_identities"] += 1
        counters["correction_bounds"] += 1
        counters["criterion_implications"] += 1
        counters["rational_comparisons"] += int(bool(n))
        drops_before = has_drop


def replay_to_first_drop(n: int, counters: dict) -> list[dict]:
    rows = affine_prefix(n, 12 * n.bit_length())
    check_prefixes(n, rows, counters)
    for k, row in enumerate(rows[1:], 1):
        if row["orbit"] < n:
            assert all(old["orbit"] >= n for old in rows[1:k])
            return rows[: k + 1]
    raise AssertionError(f"residue/affine replay found no drop for {n}")


def integer(record: dict, key: str) -> int:
    return int(record[key])


def compare_record(record: dict, rows: list[dict]) -> None:
    last = rows[-1]
    n = integer(record, "n")
    expected = {
        "nat_size": n.bit_length(), "drop_bound": 12 * n.bit_length(),
        "first_drop": last["k"], "drop_value": last["orbit"],
        "previous_orbit": rows[-2]["orbit"],
        "max_orbit": max(row["orbit"] for row in rows),
        "cycle_odds": last["cycle_odds"], "correction": last["correction"],
        "two_pow": last["two_pow"], "three_pow": last["three_pow"],
        "affine_rhs": last["affine_rhs"], "correction_bound": last["correction_bound"],
    }
    for key, value in expected.items():
        assert integer(record, key) == value, (n, key, record[key], value)
    assert record["parity_word"] == last["parity_word"]


def residue_word(residue: int, k: int) -> tuple[int, ...]:
    """Word calculation used for the exhaustive residue-class bijection test."""
    result = []
    r = residue % (1 << k)
    for remaining in range(k, 0, -1):
        b = r & 1
        result.append(b)
        r = ((3 * r + 1) // 2 if b else r // 2) % (1 << (remaining - 1))
    return tuple(result)


def residue_class_audit() -> dict:
    residues_checked = 0
    congruence_checks = 0
    for k in range(13):
        seen: dict[tuple[int, ...], tuple[int, int]] = {}
        for r in range(1 << k):
            w = residue_word(r, k)
            sc = (w.count(1), correction_sum(w))
            if w in seen:
                assert seen[w] == sc
            seen[w] = sc
            residues_checked += 1
            # Representatives of the same class have the same S,C and satisfy
            # the same divisibility; these are independent concrete instances.
            for q in range(4):
                n = r + q * (1 << k)
                assert residue_word(n, k) == w
                s, c = sc
                assert (3**s * n + c) % (1 << k) == 0
                congruence_checks += 1
        assert len(seen) == 1 << k
    # Larger non-normalized inputs also agree with their least residue.
    for k in range(13):
        for n in range(4096):
            assert residue_word(n, k) == residue_word(n % (1 << k), k)
            congruence_checks += 1
    return {"lengths": "0..12", "least_residues_checked": residues_checked,
            "congruence_checks": congruence_checks, "all_words_unique_per_class": True}


def chunk_audit(records: list[dict]) -> int:
    combined = []
    for chunk in range(16):
        with (DATA / "chunks" / f"chunk_{chunk:02d}.csv").open(newline="", encoding="utf-8") as f:
            rows = list(csv.DictReader(f))
        expected_count = 256 if chunk < 15 else 253
        assert len(rows) == expected_count
        lo = 3 + 256 * chunk
        assert [int(row["n"]) for row in rows] == list(range(lo, lo + expected_count))
        combined.extend(rows)
    assert combined == records
    return len(combined)


def detailed_extremal_audit(counters: dict) -> int:
    with (DATA / "extremal_trajectories.csv").open(newline="", encoding="utf-8") as f:
        saved = list(csv.DictReader(f))
    by_n: dict[int, list[dict]] = {27: [], 703: [], 1407: []}
    for row in saved:
        by_n[int(row["n"])].append(row)
    compared = 0
    for n, expected_rows in by_n.items():
        actual = replay_to_first_drop(n, counters)
        assert len(actual) == len(expected_rows)
        for got, expected in zip(actual, expected_rows):
            for key in ("n", "k", "orbit", "nat_size", "cycle_odds", "correction",
                        "two_pow", "three_pow", "affine_rhs", "correction_bound", "odd_suffix"):
                assert int(expected[key]) == got[key], (n, key)
            assert expected["parity_word"] == got["parity_word"]
            compared += 1
    return compared


def main() -> None:
    counters = {key: 0 for key in ("prefixes", "affine_identities", "correction_bounds",
        "criterion_implications", "rational_comparisons")}
    with (DATA / "first_drop.csv").open(newline="", encoding="utf-8") as f:
        records = list(csv.DictReader(f))
    assert len(records) == 4093

    replayed = {}
    for record in records:
        n = int(record["n"])
        rows = replay_to_first_drop(n, counters)
        compare_record(record, rows)
        replayed[n] = rows[-1]["k"]

    # Separate edge replay includes zero and closed non-descending prefixes.
    for n in range(17):
        check_prefixes(n, affine_prefix(n, 12), counters)
    closed = affine_prefix(1, 2)[-1]
    rhs = 3 * (1 + Fraction(closed["correction"], 3))
    assert closed["orbit"] == 1 and rhs == 4 and not (closed["two_pow"] < rhs)

    max_j = max(replayed.values())
    maxima = sorted(n for n, j in replayed.items() if j == max_j)
    assert max_j == 81 and maxima == [703, 1407] and replayed[27] == 59
    assert all(j <= 12 * n.bit_length() for n, j in replayed.items())
    ratio_n = min(replayed, key=lambda n: Fraction(replayed[n], n.bit_length()))
    # min above is only a sanity contrast; compute the actual maximum exactly.
    ratio_n = max(replayed, key=lambda n: Fraction(replayed[n], n.bit_length()))
    assert ratio_n == 27 and replayed[ratio_n] == 59

    residue_summary = residue_class_audit()
    chunk_inputs = chunk_audit(records)
    extremal_prefixes = detailed_extremal_audit(counters)
    summary = {
        "schema": "collatz-level17-secondary-residue-affine-audit-v1",
        "status": "PASS", "implementation_independent_of_primary": True,
        "method": "residue modulo decreasing 2-powers; closed correction sum; exact affine reconstruction",
        "records_compared": len(records), "chunk_records_compared": chunk_inputs,
        "extremal_prefixes_compared": extremal_prefixes,
        "maximum_first_drop": max_j, "maximum_first_drop_inputs": maxima,
        "n27_first_drop": replayed[27],
        "n27_is_unique_maximum": False,
        "maximum_drop_to_nat_size_ratio": {"n": ratio_n, "ratio": "59/5"},
        "all_first_drops_within_12_nat_size": True,
        "checks": counters, "residue_class_audit": residue_summary,
        "strictness_counterexample_n1_k2": {"rhs": "4", "lhs": "4", "strict": False},
        "global_collatz_or_drift_claim": False,
    }
    with (DATA / "secondary_summary.json").open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2, sort_keys=True)
        f.write("\n")
    print(json.dumps({"status": "PASS", "records": len(records), "maximum": max_j,
                      "maximizers": maxima, "n27": replayed[27],
                      "extremal_prefixes": extremal_prefixes, "checks": counters}, sort_keys=True))
    print(f"Python secondary ru_maxrss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__ == "__main__":
    main()
