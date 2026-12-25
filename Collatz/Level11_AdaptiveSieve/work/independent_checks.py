#!/usr/bin/env python3
"""Independent Level-11 parity-word, tree-count and threshold audit.

Candidate generation is strictly 256 + 37*256 + 4127*256 traces; no
2**24 residue scan is used. The tree count is computed once by direct
iteration and once by binomial tails of eight-bit parity words.
"""
from __future__ import annotations
from collections import Counter
from pathlib import Path
import csv
import itertools
import json
import math
import time

OUT = Path(__file__).resolve().parent


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def trace(n: int, k: int) -> dict[str, int | tuple[int, ...]]:
    """Direct accelerated-orbit trace with forward correction."""
    x, odds, correction = n, 0, 0
    word = []
    for j in range(k):
        bit = x & 1
        word.append(bit)
        if bit:
            odds += 1
            correction = 3 * correction + 2**j
            x = (3 * x + 1) // 2
        else:
            x //= 2
    assert 2**k * x == 3**odds * n + correction
    return {"out": x, "odds": odds, "correction": correction,
            "word": tuple(word)}


def affine_trace(n: int, k: int) -> dict[str, int | tuple[int, ...]]:
    """Independent trace using only the affine formula at each time."""
    odds, correction, word = 0, 0, []
    for j in range(k):
        numerator = 3**odds * n + correction
        assert numerator % 2**j == 0
        x = numerator // 2**j
        bit = x & 1
        word.append(bit)
        if bit:
            correction = 3 * correction + 2**j
            odds += 1
    numerator = 3**odds * n + correction
    assert numerator % 2**k == 0
    return {"out": numerator // 2**k, "odds": odds,
            "correction": correction, "word": tuple(word)}


def word_data(word: tuple[int, ...]) -> tuple[int, int]:
    positions = [j for j, b in enumerate(word) if b]
    s = len(positions)
    return s, sum(2**j * 3**(s - 1 - i)
                  for i, j in enumerate(positions))


def parity_word(n: int, k: int) -> tuple[int, ...]:
    """Third implementation: only parity halving/3x+1, no shared trace."""
    x, result = n, []
    for _ in range(k):
        result.append(x % 2)
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    return tuple(result)


def cutoff(s: int, c: int, k: int) -> int | None:
    gap = 2**k - 3**s
    if gap <= 0:
        return None
    return c // gap + 1


def first_descent(n: int, fuel: int = 128) -> tuple[int, int]:
    x = n
    for j in range(1, fuel + 1):
        x = step(x)
        if x < n:
            return j, x
    raise AssertionError(("no descent", n, fuel))


def main() -> None:
    started = time.monotonic()
    rows8 = [trace(r, 8) | {"x": r} for r in range(256)]
    parents8 = [row for row in rows8 if row["odds"] >= 6]
    assert len(parents8) == 37
    hist8 = Counter(row["odds"] for row in rows8)
    assert [hist8[s] for s in range(9)] == [math.comb(8, s) for s in range(9)]

    # Stage 16: only 37*256 lifts of surviving 8-bit parents.
    rows16 = []
    for parent in parents8:
        r = parent["x"]
        for q in range(256):
            x = r + 256 * q
            row = trace(x, 16) | {"x": x, "parent8": r}
            assert row["word"][:8] == parent["word"]
            rows16.append(row)
    parents16 = [row for row in rows16 if row["odds"] >= 11]
    assert len(rows16) == 9472
    assert len(parents16) == 4127
    for row in parents16:
        x = row["x"]
        assert affine_trace(x, 16) == {key: row[key] for key in
                                      ("out", "odds", "correction", "word")}
        assert word_data(row["word"]) == (row["odds"], row["correction"])

    # Stage 24: only 4127*256 lifts. No blind 2**24 enumeration.
    rows24, tree24, good24 = [], [], []
    max_cutoff24 = (-1, None)
    for parent in parents16:
        r = parent["x"]
        base = trace(r, 16)
        for q in range(256):
            x = r + 65536 * q
            row = trace(x, 24) | {"x": x, "parent16": r}
            assert row["word"][:16] == parent["word"]
            out16 = trace(x, 16)
            suffix = trace(out16["out"], 8)
            assert out16["out"] == base["out"] + 3**base["odds"] * q
            assert row["odds"] == base["odds"] + suffix["odds"]
            assert row["correction"] == (3**suffix["odds"] * base["correction"]
                                          + 2**16 * suffix["correction"])
            rows24.append(row)
            if row["odds"] >= 16:
                tree24.append(row)
            else:
                good24.append(row)
                c = cutoff(row["odds"], row["correction"], 24)
                assert c is not None
                if c > max_cutoff24[0]:
                    max_cutoff24 = (c, row)

    # Independent parity-word count. On each parent fiber, the 256 possible
    # suffixes occur exactly once, so only the parent's S16 matters. Obtain
    # the parent histogram separately from all 16-bit words, without using
    # the residue traces above (and still without any 24-bit census).
    parent_hist = Counter(row["odds"] for row in parents16)
    word_parent_hist = Counter()
    for word in itertools.product((0, 1), repeat=16):
        if sum(word[:8]) >= 6 and sum(word) >= 11:
            word_parent_hist[sum(word)] += 1
    assert dict(word_parent_hist) == dict(parent_hist)
    word_count, contributions = 0, {}
    for s16, multiplicity in sorted(word_parent_hist.items()):
        need = max(0, 16 - s16)
        tail = sum(math.comb(8, s) for s in range(need, 9))
        contributions[str(s16)] = {
            "parents": multiplicity, "required_suffix_odds": need,
            "surviving_words_per_parent": tail,
            "children": multiplicity * tail,
        }
        word_count += multiplicity * tail
    assert word_count == len(tree24)

    suffix_hist = Counter()
    parent_odds = {p["x"]: p["odds"] for p in parents16}
    for row in rows24:
        s16 = parent_odds[row["parent16"]]
        suffix_hist[row["parent16"], row["odds"] - s16] += 1
    for parent in parents16:
        r = parent["x"]
        assert [suffix_hist[r, s] for s in range(9)] == [
            math.comb(8, s) for s in range(9)]

    n24 = len(tree24)
    print("DIRECT_TREE_N24", n24, "DENSITY_INEQUALITY", n24 * 100 < 3 * 2**24,
          flush=True)

    # Global sharp 24-step correction bound, derived solely from parity-word
    # positions. For S odds at positions j_i, j_i <= 24-S+i; hence
    # C <= 2**(24-S)*(3**S-2**S), with equality for 24-S zeroes then S ones.
    global_rows = []
    for s in range(16):
        cmax = 2**(24-s) * (3**s - 2**s)
        gap = 2**24 - 3**s
        assert gap > 0 and gap * 3019 > cmax
        global_rows.append({"odds": s, "max_correction": cmax,
                            "gap": gap, "max_class_cutoff": cmax // gap + 1})
    extremal = trace(2**24 - 2**9, 24)
    assert (extremal["odds"], extremal["correction"]) == (15, 7329863168)
    assert 2428309 * 3018 < 7329863168 < 2428309 * 3019

    # Sharp three-stage class-ratio threshold. At stages 16/24 the prefix is
    # already surviving, unlike the global all-residue threshold above.
    stage_leaders = {}
    for k, rows, high in ((8, rows8, 6), (16, rows16, 11), (24, good24, 16)):
        eligible = [r for r in rows if r["odds"] < high]
        leader = max(eligible, key=lambda r: cutoff(r["odds"],
                                                    r["correction"], k))
        stage_leaders[str(k)] = {
            "cutoff": cutoff(leader["odds"], leader["correction"], k),
            "x": leader["x"], "odds": leader["odds"],
            "correction": leader["correction"],
            "gap": 2**k - 3**leader["odds"],
        }
    threshold = max(v["cutoff"] for v in stage_leaders.values())

    # Finite base for the global sharp threshold, plus the smaller optional
    # joint-prefix threshold. The global list has 3016 cases.
    small = []
    for n in range(3, 3019):
        j, value = first_descent(n)
        small.append({"n": n, "time": j, "value": value})
    assert all(first_descent(n)[0] <= 81 for n in range(3, threshold))
    global_good_non_descents24 = []
    for n in range(3019):
        p = trace(n, 24)
        if p["odds"] <= 15 and p["out"] >= n:
            global_good_non_descents24.append(n)
    assert global_good_non_descents24 == [0, 1, 2]
    good_non_descents24 = [row["x"] for row in good24
                           if row["x"] < threshold and row["out"] >= row["x"]]

    # Fixed-horizon obstruction and adaptive word checks.
    for k in range(1, 33):
        assert parity_word(2**k - 1, k) == (1,) * k
    assert parity_word(1, 1) == (1,)
    assert parity_word(2, 2) == (0, 1)
    for n in list(range(1, 1000)) + [2**24 - 1, 2**40 + 12345, 10**50 + 17]:
        k = n.bit_length()
        assert 0 in parity_word(n, k + 1)

    summary = {
        "candidate_traces": {"stage8": len(rows8), "stage16": len(rows16),
                             "stage24": len(rows24)},
        "parent_counts": {"survives8": len(parents8),
                          "tree_survives16": len(parents16)},
        "parent16_odds_histogram": dict(sorted(parent_hist.items())),
        "parity_word_contributions": contributions,
        "treeN24_direct": n24,
        "treeN24_parity_words": word_count,
        "treeN24_exact_percent": f"{100*n24}/{2**24}",
        "density_inequality": {"lhs": 100*n24, "rhs": 3*2**24,
                               "holds": 100*n24 < 3*2**24},
        "global24_correction_bounds": global_rows,
        "sharp_global24_threshold": 3019,
        "extremal_global24_residue": 2**24 - 2**9,
        "extremal_global24_correction": 7329863168,
        "sharp_stage_leaders": stage_leaders,
        "sharp_joint_prefix_threshold": threshold,
        "small_descents": len(small),
        "small_descent_max_time": max((r["time"] for r in small), default=None),
        "small_descent_worst": max(small, key=lambda r: r["time"]) if small else None,
        "small_descent_all_worst": [r for r in small if r["time"] ==
                                    max(x["time"] for x in small)] if small else [],
        "global_good24_non_descents_below_3019": global_good_non_descents24,
        "joint_prefix_good24_non_descents_below_threshold": good_non_descents24,
        "elapsed_seconds": time.monotonic() - started,
        "status": "PASS",
    }
    (OUT / "audit24_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    with (OUT / "tree24_parents.csv").open("w", newline="") as handle:
        fields = ["x", "odds", "correction", "out"]
        writer = csv.DictWriter(handle, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(parents16)
    with (OUT / "small_descents24.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=["n", "time", "value"])
        writer.writeheader()
        writer.writerows(small)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
