#!/usr/bin/env python3
"""Independent exact-integer audit for the Level21 minimal-counterexample bridge.

No Lean/Lake process is invoked. The word/Gauss computation and the direct
orbit computation are independent until their outputs are compared. All
files written by this script are in this script's own directory.
"""
from __future__ import annotations

import csv
import hashlib
import json
import math
import re
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEVEL20 = ROOT / "Collatz/Level20_FiniteSupportTruncation/CollatzFiniteSupportTruncation.lean"
LEVEL20_TSV_DIR = ROOT / ".ultramath/smy1f466l/m8"
COUNTS_TSV = LEVEL20_TSV_DIR / "shell_rebel_counts.tsv"
EMPTY_TSV = LEVEL20_TSV_DIR / "empty_pairs.tsv"
MAX_K = 12


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit_data(n: int, k: int) -> tuple[int, tuple[bool, ...], int, int]:
    """Direct chronological orbit, parity word, odd count, and correction."""
    x, word, odds, correction = n, [], 0, 0
    for t in range(k):
        odd = x % 2 == 1
        word.append(odd)
        if odd:
            odds += 1
            correction = 3 * correction + 2**t
        x = step(x)
    return x, tuple(word), odds, correction


def word_data(word: tuple[bool, ...]) -> tuple[int, int]:
    """A separate fold implementation of (wordOdds, wordCorrection)."""
    odds, correction = 0, 0
    for t, bit in enumerate(word):
        if bit:
            odds += 1
            correction = 3 * correction + 2**t
    return odds, correction


def nat_xgcd_aux(x: int, s: int, t: int, r1: int, s1: int, t1: int) -> tuple[int, int, int]:
    """Literal integer model of Mathlib Nat.xgcdAux (Data/Int/GCD.lean)."""
    while x != 0:
        q = r1 // x
        x, s, t, r1, s1, t1 = r1 % x, s1 - q * s, t1 - q * t, x, s, t
    return r1, s1, t1


def nat_xgcd(x: int, y: int) -> tuple[int, int, int]:
    """Return (Nat.gcd x y, Nat.gcdA x y, Nat.gcdB x y)."""
    return nat_xgcd_aux(x, 1, 0, y, 0, 1)


def gauss_residue(word: tuple[bool, ...]) -> tuple[int, int, int, int]:
    """Return (R,S,C,A), R=(-A*C) mod 2^k and A=Nat.gcdA(3^S,2^k)."""
    k = len(word)
    modulus = 2**k
    odds, correction = word_data(word)
    a = 3**odds
    gcd, coeff_a, coeff_b = nat_xgcd(a, modulus)
    assert gcd == math.gcd(a, modulus) == 1
    assert gcd == a * coeff_a + modulus * coeff_b
    return (-coeff_a * correction) % modulus, odds, correction, coeff_a


def all_words(k: int) -> list[tuple[bool, ...]]:
    """List recursion, chronologically extending by one Boolean at a time."""
    words: list[tuple[bool, ...]] = [()]
    for _ in range(k):
        words = [w + (bit,) for w in words for bit in (False, True)]
    return words


def is_rebel(k: int, odds: int) -> bool:
    return 2**k <= 3**odds


def size(n: int) -> int:
    return n.bit_length()


def read_level20_expected() -> tuple[dict[tuple[int, int], int], list[tuple[int, int]], dict[tuple[int, int], list[int]]]:
    with COUNTS_TSV.open(newline="") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    assert len(rows) == 78
    expected, residues = {}, {}
    for row in rows:
        pair = int(row["L"]), int(row["k"])
        expected[pair] = int(row["count"])
        field = row["rebelResidues"]
        residues[pair] = [] if field == "-" else [int(x) for x in field.split(",")]
        assert len(residues[pair]) == expected[pair]
    with EMPTY_TSV.open(newline="") as handle:
        empty_rows = list(csv.DictReader(handle, delimiter="\t"))
    empty = [(int(row["L"]), int(row["k"])) for row in empty_rows]
    return expected, empty, residues


def read_sealed_level20_counts() -> dict[tuple[int, int], int]:
    text = LEVEL20.read_text()
    pattern = re.compile(r"theorem shellRebelNatCount_(\d+)_(\d+)\s*:\s*shellRebelNatCount\s+\1\s+\2\s*=\s*(\d+)\s*:=\s*by decide")
    result = {(int(l), int(k)): int(value) for l, k, value in pattern.findall(text)}
    assert len(result) == 78, len(result)
    return result


def audit_gauss_and_counts() -> dict:
    expected, expected_empty, expected_residues = read_level20_expected()
    sealed = read_sealed_level20_counts()
    assert expected == sealed

    computed: dict[tuple[int, int], int] = {}
    computed_residues: dict[tuple[int, int], list[int]] = {}
    totals: dict[int, int] = {}
    gauss_words = 0
    inverse_candidates = 0
    closed_form_correction_checks = 0
    high_bit_checks = 0
    first_sign_error = None
    first_swap_error = None

    # k=0 is deliberately included: the empty word is rebel and R=0 modulo 1.
    for k in range(MAX_K + 1):
        words = all_words(k)
        modulus = 2**k
        direct = {}
        for n in range(modulus):
            endpoint, word, odds, correction = orbit_data(n, k)
            assert endpoint == (3**odds * n + correction) // modulus
            assert modulus * endpoint == 3**odds * n + correction
            direct[word] = (n, odds, correction, endpoint)
        assert len(direct) == modulus

        image = []
        total_rebel = 0
        shell_lists: defaultdict[int, list[int]] = defaultdict(list)
        for word in words:
            residue, odds, correction, coeff_a = gauss_residue(word)
            gauss_words += 1
            a = 3**odds
            assert 0 <= residue < modulus
            assert (a * residue + correction) % modulus == 0

            # Third, closed-form correction computation: an odd bit at time i
            # contributes 2^i multiplied by 3 once for every later odd bit.
            closed_correction = 0
            later_odds = odds
            for i, bit in enumerate(word):
                if bit:
                    later_odds -= 1
                    closed_correction += 2**i * 3**later_odds
            assert later_odds == 0 and closed_correction == correction
            closed_form_correction_checks += 1
            for j in range(size(residue), k + 1):
                assert (residue >> j) & 1 == 0
                high_bit_checks += 1

            # The coefficient of a=3^S is an inverse modulo 2^k, uniquely
            # after reduction. This also covers the modulus-one k=0 case.
            candidates = [x for x in range(modulus) if a * x % modulus == 1 % modulus]
            assert candidates == [coeff_a % modulus]
            inverse_candidates += len(candidates)

            # Every word is realized by its Gauss residue, not merely by words
            # already known to come from an orbit.
            endpoint_r, word_r, odds_r, correction_r = orbit_data(residue, k)
            assert word_r == word
            assert (odds_r, correction_r) == (odds, correction)
            assert modulus * endpoint_r == a * residue + correction
            assert direct[word] == (residue, odds, correction, endpoint_r)
            image.append(residue)

            if is_rebel(k, odds):
                total_rebel += 1
                for level in range(1, k + 1):
                    if 2**(level - 1) <= residue < 2**level:
                        shell_lists[level].append(residue)

            if first_sign_error is None and (a * ((coeff_a * correction) % modulus) + correction) % modulus != 0:
                first_sign_error = {
                    "word": "".join("1" if b else "0" for b in word),
                    "correct_R": residue,
                    "wrong_plus_R": (coeff_a * correction) % modulus,
                }
            swapped_a = nat_xgcd(modulus, a)[1]
            swapped_r = (-swapped_a * correction) % modulus
            if first_swap_error is None and (a * swapped_r + correction) % modulus != 0:
                first_swap_error = {
                    "word": "".join("1" if b else "0" for b in word),
                    "correct_R": residue,
                    "wrong_swapped_gcdA_R": swapped_r,
                }

        # R is a permutation of all residue classes, independently establishing
        # R(parityWord n k)=n for every n<2^k.
        assert sorted(image) == list(range(modulus))
        totals[k] = total_rebel
        if k >= 1:
            for level in range(1, k + 1):
                pair = level, k
                # Direct-orbit list, independent of words and Gauss inversion.
                direct_list = [n for n in range(2**(level - 1), 2**level)
                               if is_rebel(k, orbit_data(n, k)[2])]
                assert sorted(shell_lists[level]) == direct_list == expected_residues[pair]
                computed[pair] = len(direct_list)
                computed_residues[pair] = direct_list

    empty = [pair for pair in sorted(computed) if computed[pair] == 0]
    assert computed == expected
    assert computed_residues == expected_residues
    assert empty == sorted(expected_empty)
    assert len(computed) == 78 and len(empty) == 30
    assert totals == {0: 1, 1: 1, 2: 1, 3: 4, 4: 5, 5: 6, 6: 22,
                      7: 29, 8: 37, 9: 130, 10: 176, 11: 562, 12: 794}
    for k in range(1, MAX_K + 1):
        assert totals[k] == sum(computed[level, k] for level in range(1, k + 1))
    assert first_sign_error is not None and first_swap_error is not None

    return {
        "status": "PASS",
        "words_checked_including_k0": gauss_words,
        "inverse_uniqueness_candidates_checked": inverse_candidates,
        "closed_form_correction_checks": closed_form_correction_checks,
        "high_bit_vanishing_checks": high_bit_checks,
        "pairs": len(computed),
        "empty_pairs": len(empty),
        "empty_pair_list": [list(pair) for pair in empty],
        "counts_L_k": {f"{l},{k}": computed[l, k] for l, k in sorted(computed)},
        "rebel_totals_k": totals,
        "wrong_sign_first_failure": first_sign_error,
        "swapped_gcdA_first_failure": first_swap_error,
        "level20_tsv_sha256": sha256(COUNTS_TSV),
        "level20_empty_tsv_sha256": sha256(EMPTY_TSV),
        "sealed_level20_sha256": sha256(LEVEL20),
    }


def audit_affine_and_bounded_odds() -> dict:
    affine_samples = 0
    strict_samples = 0
    nondecent_lower_bound_samples = 0
    exclusion_samples = 0
    bounded_samples = 0
    cap_ratios_increase = True

    for n in range(1, 129):
        level = size(n)
        assert 2**(level - 1) <= n < 2**level
        for k in range(0, 21):
            endpoint, word, odds, correction = orbit_data(n, k)
            p, a = 2**k, 3**odds
            assert word_data(word) == (odds, correction)
            assert p * endpoint == a * n + correction
            cap = (3**odds - 2**odds) * 2**(k - odds)
            assert correction <= cap
            affine_samples += 1
            additive_test = correction + a * n < p * n
            if k == 0:
                assert endpoint == n and odds == 0 and correction == 0
                assert not (endpoint < n) and not additive_test
                assert (p - a) * n <= correction
            if k >= 1:
                assert (endpoint < n) == additive_test
                if a < p:
                    strict_samples += 1
                    subtractive_test = correction < (p - a) * n
                    assert additive_test == subtractive_test
                    if n <= endpoint:
                        nondecent_lower_bound_samples += 1
                        assert (p - a) * n <= correction
                    if cap < (p - a) * 2**(level - 1):
                        exclusion_samples += 1
                        assert endpoint < n
                for s_max in range(0, 9):
                    if odds <= s_max:
                        bounded_samples += 1
                        if additive_test:
                            assert endpoint < n
                        if n <= endpoint:
                            assert not additive_test

    # cap/2^k = (3/2)^S-1, increasing in S. Compare ratios by
    # cross-multiplication only; no floats or truncated subtraction.
    for s in range(0, 16):
        left = (3**s - 2**s) * 2**(s + 1)
        right = (3**(s + 1) - 2**(s + 1)) * 2**s
        cap_ratios_increase &= left < right
    assert cap_ratios_increase
    assert 1 * 2**2 < 5 * 2**1  # C/2^k: [1] = 1/2, [1,1] = 5/4.

    # A cap-only large-k test cannot prove the bounded-odds theorem for every
    # fixed n and S. For n=3,S=4,k>=7, it never fires:
    # 65*2^(k-4) < 3*(2^k-81) would imply 65 < 48-243/2^(k-4) < 48.
    cap_n, cap_s, cap_k = 3, 4, 20
    cap = (3**cap_s - 2**cap_s) * 2**(cap_k - cap_s)
    rhs = (2**cap_k - 3**cap_s) * cap_n
    assert 3**cap_s < 2**cap_k and cap >= rhs
    cap_only_tests = []
    for kk in range(7, 33):
        assert (3**cap_s - 2**cap_s) * 2**(kk - cap_s) >= (2**kk - 3**cap_s) * cap_n
        cap_only_tests.append(kk)

    # Elementary positive-orbit fact used by the sound alternative proof:
    # every positive n has an odd input before Nat.size n accelerated steps.
    first_odd_checks = 0
    for n in range(1, 513):
        x = n
        found = None
        for j in range(size(n)):
            if x % 2 == 1:
                found = j
                break
            x = step(x)
        assert found is not None and found < size(n)
        first_odd_checks += 1

    return {
        "status": "PASS",
        "affine_samples_including_k0": affine_samples,
        "strict_3powS_lt_2powk_samples": strict_samples,
        "nondecent_correction_lower_bound_samples": nondecent_lower_bound_samples,
        "cap_exclusion_samples": exclusion_samples,
        "bounded_odds_samples_Smax_0_to_8": bounded_samples,
        "cap_normalized_by_2powk": "(3/2)^S-1; proved increasing by exact cross-multiplication",
        "normalized_correction_increases_example": {"word_1": "1", "C_over_2powk": "1/2", "word_2": "11", "C_over_2powk": "5/4"},
        "cap_only_large_k_obstruction": {"n": cap_n, "S": cap_s, "k_tested": [7, 32], "reason": "65 < 48-243/2^(k-4) < 48 is impossible; this is not a counterexample to unbounded odds"},
        "positive_first_odd_before_size_checks": first_odd_checks,
        "sound_unbounded_odds_route": "If odds are eventually constant, S and C are eventually constant. The affine numerator A=3^S*n+C is then fixed; choose k with A<2^k*n to force orbit<n. A positive orbit cannot instead be eventually all even, by the first-odd-before-size fact.",
    }


def audit_nontrapping(max_n: int = 1024, horizon: int = 192) -> dict:
    """Search for fixed-integer and periodic-word NonTrapping counterexamples.

    A finite search cannot prove the universal predicate. The nesting test is
    exact: once k>=size(n), shell membership of R(parityWord n k) forces R=n.
    """
    last_rebel = {}
    rebel_counts = {}
    late = []
    nesting_checks = 0
    for n in range(1, max_n + 1):
        level = size(n)
        x, odds = n, 0
        times = []
        for k in range(1, horizon + 1):
            if x % 2 == 1:
                odds += 1
            x = step(x)
            if is_rebel(k, odds):
                times.append(k)
                if k >= max(64, level):
                    late.append((n, k))
            # At each prefix, Gauss recovery gives the same n in its size shell.
            if k <= 24 and k >= level:
                _, word, _, _ = orbit_data(n, k)
                r = gauss_residue(word)[0]
                assert r == n and 2**(level - 1) <= r < 2**level
                nesting_checks += 1
        if times:
            last_rebel[n] = times[-1]
            rebel_counts[n] = len(times)
    active_at_horizon = [n for n in range(1, max_n + 1)
                         if is_rebel(horizon, orbit_data(n, horizon)[2])]

    # Fixed periodic base words, another direct search route. A hit at the
    # maximum horizon would only be a candidate, not a fabricated refutation.
    periodic_late_candidates = []
    periodic_shell_hits: defaultdict[tuple[tuple[bool, ...], int], list[int]] = defaultdict(list)
    periodic_checks = 0
    for period in range(1, 7):
        for base in all_words(period):
            word: tuple[bool, ...] = ()
            for repeat in range(1, 73 // period + 1):
                word = word + base
                k = len(word)
                r, odds, _, _ = gauss_residue(word)
                periodic_checks += 1
                if is_rebel(k, odds) and size(r) >= 2 and k >= size(r):
                    # For k>=size(r), this is a genuine shell hit at this k.
                    periodic_shell_hits[base, size(r)].append(k)
                    if k >= 48:
                        periodic_late_candidates.append({
                            "base": "".join("1" if b else "0" for b in base),
                            "k": k, "R": r, "L": size(r),
                        })
                    # Coherence is mandatory: the repeated word must be the
                    # actual length-k parity word of its canonical residue.
                    assert orbit_data(r, k)[1] == word
    # A periodic refutation must hit one fixed shell at arbitrarily large
    # lengths. Late hits with L=k (e.g. the all-true word, R=2^k-1) do not.
    periodic_fixed_shell_candidates = [
        (base, level, times) for (base, level), times in periodic_shell_hits.items()
        if len(times) >= 2 and max(times) >= 48
    ]
    assert not periodic_fixed_shell_candidates, periodic_fixed_shell_candidates[:5]
    # k=0/L=0 boundary values are computed, not inferred from positive cases.
    empty_r, empty_s, empty_c, empty_a = gauss_residue(())
    assert (empty_r, empty_s, empty_c) == (0, 0, 0)
    assert is_rebel(0, empty_s)
    assert size(0) == 0
    # Nat truncated lower endpoint at L=0 gives [2^0,2^0), hence empty.
    assert not (2**0 <= empty_r < 2**0)

    max_last = max(last_rebel.values(), default=0)
    max_witnesses = sorted(n for n, k in last_rebel.items() if k == max_last)
    return {
        "status": "PASS_FINITE_AUDIT_NONTRAPPING_OPEN",
        "fixed_n_range": [1, max_n],
        "horizon_k": horizon,
        "nesting_recovery_checks": nesting_checks,
        "late_rebel_occurrences_at_k_at_least_64": len(late),
        "late_rebel_first_examples": [list(pair) for pair in late[:20]],
        "fixed_n_rebel_at_horizon": active_at_horizon,
        "maximum_last_rebel_time_observed": max_last,
        "maximum_last_rebel_time_witnesses": max_witnesses,
        "periodic_base_periods": [1, 6],
        "periodic_checks": periodic_checks,
        "periodic_shell_rebel_hits_at_k_at_least_48": len(periodic_late_candidates),
        "periodic_repeated_fixed_shell_late_candidates": len(periodic_fixed_shell_candidates),
        "periodic_late_first_examples_growing_shells_not_counterexamples": periodic_late_candidates[:5],
        "k0": {"word": [], "R": empty_r, "S": empty_s, "C": empty_c, "gcdA": empty_a, "rebel": True},
        "L0": {"Nat_size_0": 0, "truncated_shell": "[2^0,2^0)=empty", "level20_shell_zero": "empty"},
        "logical_equivalence_audited": "For fixed L>=2 and k>=L, any rebel word with R in shell L is parityWord R k. NonTrapping is therefore equivalent to uniformly finite rebel-prefix times on each finite size shell; finite shells make pointwise-finite and uniform-finite equivalent.",
        "nontrapping_status": "OPEN: no infinite family can be inferred from this finite search; no counterexample was found or asserted",
    }


def main() -> None:
    results = {
        "schema": 1,
        "python_integer_arithmetic": "exact; no floats",
        "gauss_and_level20": audit_gauss_and_counts(),
        "affine_and_bounded_odds": audit_affine_and_bounded_odds(),
        "nontrapping": audit_nontrapping(),
    }
    out = HERE / "audit_results.json"
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "status": "PASS",
        "output": str(out),
        "words": results["gauss_and_level20"]["words_checked_including_k0"],
        "pairs": results["gauss_and_level20"]["pairs"],
        "empty_pairs": results["gauss_and_level20"]["empty_pairs"],
        "affine_samples": results["affine_and_bounded_odds"]["affine_samples_including_k0"],
        "nontrapping": results["nontrapping"]["nontrapping_status"],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
