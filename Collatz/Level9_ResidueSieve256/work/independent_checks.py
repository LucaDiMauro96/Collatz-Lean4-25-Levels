#!/usr/bin/env python3
"""Independent exact-arithmetic audit for the eight-step accelerated sieve.

No floating point, external Collatz package, native Lean evaluation, or prior
Level 1--8 source is used.  Direct iteration, affine evaluation, and parity-word
combinatorics are checked against each other.
"""
from __future__ import annotations

import csv
import itertools
import json
from collections import Counter
from pathlib import Path

OUT = Path(__file__).resolve().parent
EXPECTED_SURVIVORS = [
    27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111,
    121, 126, 127, 137, 155, 159, 167, 169, 191, 206, 207, 222, 223,
    225, 231, 233, 235, 239, 251, 252, 253, 254, 255,
]


def step(n: int) -> int:
    assert n >= 0
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def direct_trace(n: int, k: int = 8) -> dict[str, object]:
    """Direct natural-number computation, recording every intermediate value."""
    x, odds, correction = n, 0, 0
    word: list[int] = []
    values = [n]
    for j in range(k):
        bit = x % 2
        word.append(bit)
        if bit:
            odds += 1
            correction = 3 * correction + 2**j
        x = step(x)
        values.append(x)
    return {
        "out": x,
        "odds": odds,
        "correction": correction,
        "word": tuple(word),
        "values": values,
    }


def affine_trace(n: int, k: int = 8) -> dict[str, object]:
    """Independent audit using (3^S*n+C)/2^j at every time j."""
    odds, correction = 0, 0
    word: list[int] = []
    values = [n]
    for j in range(k):
        numerator = 3**odds * n + correction
        denominator = 2**j
        assert numerator % denominator == 0, (n, j, numerator, denominator)
        x = numerator // denominator
        bit = x % 2
        word.append(bit)
        if bit:
            correction = 3 * correction + 2**j
            odds += 1
        numerator = 3**odds * n + correction
        assert numerator % (2 * denominator) == 0
        values.append(numerator // (2 * denominator))
    return {
        "out": values[-1],
        "odds": odds,
        "correction": correction,
        "word": tuple(word),
        "values": values,
    }


def word_data(word: tuple[int, ...]) -> tuple[int, int]:
    """Correction directly from a word, without invoking the Collatz map."""
    positions = [j for j, bit in enumerate(word) if bit]
    odds = len(positions)
    correction = sum(2**j * 3 ** (odds - 1 - i)
                     for i, j in enumerate(positions))
    return odds, correction


def max_correction(k: int, odds: int) -> int:
    """Maximum over words of length k with the prescribed odd count.

    If j_i are the odd positions in increasing order, then j_i <= k-S+i.
    The bound is attained by putting all S odd steps at the end.
    """
    assert 0 <= odds <= k
    return 2 ** (k - odds) * (3**odds - 2**odds)


def class_cutoff(row: dict[str, object]) -> int | None:
    """Least N with (2^8-3^S)*N > C for this good residue."""
    odds = int(row["odds"])
    if odds >= 6:
        return None
    gap = 256 - 3**odds
    correction = int(row["correction"])
    assert gap > 0
    return correction // gap + 1


def first_numerical_descent(n: int, fuel: int = 59) -> tuple[int, int]:
    """First positive time with T^k(n)<n, certified within the given fuel."""
    x = n
    for k in range(1, fuel + 1):
        x = step(x)
        if x < n:
            return k, x
    raise AssertionError(("no descent within fuel", n, fuel))


def main() -> None:
    rows: list[dict[str, object]] = []
    for residue in range(256):
        direct = direct_trace(residue)
        affine = affine_trace(residue)
        assert direct == affine, (residue, direct, affine)
        word_odds, word_correction = word_data(direct["word"])
        assert (word_odds, word_correction) == (
            direct["odds"], direct["correction"])
        cutoff = class_cutoff(direct)
        rows.append({
            "residue": residue,
            "orbit8": direct["out"],
            "odds": direct["odds"],
            "correction": direct["correction"],
            "word": "".join(map(str, direct["word"])),
            "survives": int(direct["odds"]) >= 6,
            "class_cutoff": cutoff,
        })

    survivors = [int(row["residue"]) for row in rows if row["survives"]]
    assert survivors == EXPECTED_SURVIVORS
    assert len(survivors) == 37
    assert len(rows) - len(survivors) == 219
    histogram = Counter(int(row["odds"]) for row in rows)
    assert [histogram[s] for s in range(9)] == [1, 8, 28, 56, 70, 56, 28, 8, 1]

    # Third, purely combinatorial computation of every correction extremum.
    extrema: dict[str, dict[str, int]] = {}
    for odds in range(9):
        corrections = []
        for positions in itertools.combinations(range(8), odds):
            word = tuple(int(j in positions) for j in range(8))
            s, correction = word_data(word)
            assert s == odds
            corrections.append(correction)
        theoretical_max = max_correction(8, odds)
        assert max(corrections) == theoretical_max
        assert min(corrections) == 3**odds - 2**odds
        actual = [int(row["correction"]) for row in rows
                  if row["odds"] == odds]
        assert sorted(actual) == sorted(corrections)
        extrema[str(odds)] = {
            "minimum": min(corrections), "maximum": max(corrections),
            "words": len(corrections),
        }

    assert max(int(row["correction"]) for row in rows) == 6305 < 3**8
    good = [row for row in rows if not row["survives"]]
    assert max(int(row["class_cutoff"]) for row in good) == 130
    leader = next(row for row in good if row["class_cutoff"] == 130)
    assert (leader["residue"], leader["odds"], leader["correction"]) == (248, 5, 1688)
    assert 3**8 // 13 + 1 == 505
    assert 1688 // 13 + 1 == 130

    # The affine identity and parity invariance, checked on every residue and
    # varied quotients (including quotients much larger than one machine word).
    quotients = list(range(33)) + [255, 256, 257, 10**6, 10**30 + 17]
    for residue in range(256):
        base = direct_trace(residue)
        for quotient in quotients:
            n = residue + 256 * quotient
            lifted = direct_trace(n)
            assert lifted["odds"] == base["odds"]
            assert lifted["correction"] == base["correction"]
            assert lifted["word"] == base["word"]
            assert lifted["out"] == base["out"] + 3**base["odds"] * quotient
            assert 256 * lifted["out"] == 3**base["odds"] * n + base["correction"]
            assert affine_trace(n) == lifted

    # Exact least global cutoff. Above 130 the strict affine criterion applies
    # because every good class has class_cutoff <= 130. Check the remaining
    # finite interval 26 <= n < 130 directly, and exhibit failure at 25.
    for n in range(26, 130):
        if not rows[n]["survives"]:
            assert direct_trace(n)["out"] < n, n
    non_descents = [n for n in range(130)
                    if not rows[n]["survives"] and direct_trace(n)["out"] >= n]
    assert non_descents == [0, 1, 2, 7, 9, 18, 19, 25]
    assert direct_trace(25)["out"] == 26

    # Independently certify every small numerical-descent witness.  Also check
    # that the exact Lean source table contains these same 502 entries.
    small = [{"n": n, "time": first_numerical_descent(n)[0],
              "value": first_numerical_descent(n)[1]}
             for n in range(3, 505)]
    assert max(int(row["time"]) for row in small) == 59
    assert small[24] == {"n": 27, "time": 59, "value": 23}
    import re
    lean_source = (OUT / "NumericalAudit.lean").read_text()
    table_text = lean_source.split("def smallDescentWitnesses : List ℕ :=", 1)[1]
    table_text = table_text.split("]", 1)[0]
    lean_witnesses = [int(x) for x in re.findall(r"\d+", table_text)]
    assert lean_witnesses == [row["time"] for row in small]

    # Adversarial statement checks.
    assert direct_trace(2)["word"] == (0, 1, 0, 1, 0, 1, 0, 1)
    assert direct_trace(2)["values"][3] % 2 == 1
    assert (2 >> 3) & 1 == 0
    assert direct_trace(0)["odds"] == 0 and direct_trace(128)["odds"] == 1
    assert direct_trace(255)["out"] == 6560
    n505 = direct_trace(505)
    assert n505["out"] == 481 < 505
    assert n505["values"][1] == 758
    assert 505 .bit_length() == 481 .bit_length() == 9
    assert 505 .bit_length() < 758 .bit_length()

    with (OUT / "residue_table.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    with (OUT / "small_descents.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(small[0]))
        writer.writeheader()
        writer.writerows(small)

    summary = {
        "survivor_count": len(survivors),
        "good_count": len(good),
        "survivors": survivors,
        "odd_count_histogram": {str(s): histogram[s] for s in range(9)},
        "correction_extrema": extrema,
        "coarse_cutoff": 505,
        "maximum_class_cutoff": 130,
        "least_global_cutoff": 26,
        "good_non_descents_below_130": non_descents,
        "small_descent_cases": len(small),
        "small_descent_max_time": 59,
        "worst_small_descent": small[24],
        "counterexamples": {
            "lsb_shortcut_n": 2,
            "insufficient_modulus": 128,
            "survivor_growth": {"n": 255, "orbit8": 6560},
            "value_descent_without_size_drop": {
                "n": 505, "orbit8": 481, "size": 9, "first_step": 758,
            },
        },
        "invariance_quotients_tested": quotients,
    }
    (OUT / "audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    print("All exact arithmetic, combinatorial, cutoff, and counterexample checks passed.")


if __name__ == "__main__":
    main()
