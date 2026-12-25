#!/usr/bin/env python3
"""Adversarial exact-arithmetic audit for Level 17 non-descent.

No floating point and no external packages are used.  The JSON output is
mathematically deterministic; timing and maximum RSS are printed only to the
human log so that rerunning the script reproduces the JSON byte-for-byte.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import hashlib
import itertools
import json
import platform
import resource
import sys
import time

ROOT = Path(__file__).resolve().parent
MAX_N = 96
MAX_K = 16
MAX_WORD_LENGTH = 12


def accelerated_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def run(n: int, k: int) -> tuple[list[int], tuple[int, ...], int, int]:
    """Return inputs x[0..k], chronological parities, odd count, correction."""
    xs = [n]
    word: list[int] = []
    odds = 0
    correction = 0
    for i in range(k):
        x = xs[-1]
        odd = x % 2
        word.append(odd)
        if odd:
            odds += 1
            correction = 3 * correction + 2**i
        xs.append(accelerated_step(x))
    return xs, tuple(word), odds, correction


def word_data(word: tuple[int, ...]) -> tuple[int, int, int, list[int]]:
    """Independent correction sum using the displayed odd-step formula."""
    k = len(word)
    odds = sum(word)
    correction = 0
    cumulative = 0
    odd_prefix_counts: list[int] = []
    for bit in word:
        cumulative += bit
        odd_prefix_counts.append(cumulative)
    correction_sum = 0
    for i, bit in enumerate(word, start=1):
        if bit:
            s_i = odd_prefix_counts[i - 1]
            correction_sum += 3 ** (odds - s_i) * 2 ** (i - 1)
    # The recursion is computed independently from the displayed sum.
    for i, bit in enumerate(word):
        if bit:
            correction = 3 * correction + 2**i
    assert correction == correction_sum
    bound = (3**odds - 2**odds) * 2 ** (k - odds)
    return odds, correction, bound, odd_prefix_counts


def non_descent(n: int, xs: list[int]) -> bool:
    return all(n <= xs[j] for j in range(1, len(xs)))


def first_drop(n: int, limit: int) -> tuple[int, int]:
    """Direct first-prefix check, returning time and value; no census/table input."""
    xs, _, _, _ = run(n, limit)
    for j in range(1, limit + 1):
        if xs[j] < n:
            assert all(xs[i] >= n for i in range(1, j))
            return j, xs[j]
    raise AssertionError(f"no drop through {limit} for {n}")


def tsub(a: int, b: int) -> int:
    return max(a - b, 0)


def lean_nat_div(a: int, b: int) -> int:
    return a // b if b else 0


def main() -> None:
    started = time.perf_counter()
    trajectory_count = 0
    non_descent_count = 0
    strict_q_failures: list[dict[str, int]] = []
    nat_factored_failures: list[dict[str, int]] = []
    int_factored_failures: list[dict[str, int]] = []
    zero_start_divided_failures: list[dict[str, int]] = []
    positive_k_strict_failures_n_ge_3: list[dict[str, int]] = []

    for n in range(MAX_N + 1):
        for k in range(MAX_K + 1):
            trajectory_count += 1
            xs, word, s, c = run(n, k)
            s2, c2, bound, _ = word_data(word)
            assert (s, c) == (s2, c2)
            a = 2**k
            b = 3**s
            assert a * xs[k] == b * n + c
            assert 0 <= s <= k
            assert (c > 0) == (s > 0)
            assert c + 2**k <= b * 2 ** (k - s)
            assert 2**s * (c + 2**k) <= b * 2**k
            assert c <= bound
            odd_last = word == (0,) * (k - s) + (1,) * s
            assert (c == bound) == odd_last

            nd = non_descent(n, xs)
            has_drop = any(1 <= j <= k and xs[j] < n for j in range(k + 1))
            assert nd == (not has_drop)
            if not nd:
                continue
            non_descent_count += 1
            assert a * n <= b * n + c
            assert tsub(a, b) * n <= c
            assert (a - b) * n <= c  # exact integer subtraction
            assert (a * n == b * n + c) == (xs[k] == n)
            assert (a * n < b * n + c) == (n < xs[k])

            # Both sufficient drop criteria must be incompatible with ND.
            assert not (c < tsub(a, b) * n)
            assert not (2 * b <= a and c < b * n)

            if n:
                q_rhs = b * (1 + Fraction(c, b * n))
                assert Fraction(a) <= q_rhs
                assert (Fraction(a) < q_rhs) == (a * n < b * n + c)
                if not Fraction(a) < q_rhs:
                    strict_q_failures.append(
                        {"n": n, "k": k, "S": s, "C": c, "orbit": xs[k]}
                    )
                if n >= 3 and k >= 1 and not Fraction(a) < q_rhs:
                    positive_k_strict_failures_n_ge_3.append(
                        {"n": n, "k": k, "S": s, "C": c, "orbit": xs[k]}
                    )

                nat_rhs = b * (1 + c // (b * n))
                int_rhs = b * (1 + c // (b * n))
                if not a <= nat_rhs:
                    nat_factored_failures.append(
                        {"n": n, "k": k, "S": s, "C": c, "lhs": a, "rhs": nat_rhs}
                    )
                if not a <= int_rhs:
                    int_factored_failures.append(
                        {"n": n, "k": k, "S": s, "C": c, "lhs": a, "rhs": int_rhs}
                    )
            else:
                # Lean's total rational/natural division gives 0 / 0 = 0.
                q_rhs = b * (1 + Fraction(lean_nat_div(c, b * n)))
                if not Fraction(a) <= q_rhs:
                    zero_start_divided_failures.append(
                        {"n": n, "k": k, "S": s, "C": c, "lhs": a, "rhs": str(q_rhs)}
                    )

    word_count = 0
    word_equality_count = 0
    for k in range(MAX_WORD_LENGTH + 1):
        for word in itertools.product((0, 1), repeat=k):
            word_count += 1
            s, c, bound, prefix_counts = word_data(word)
            assert s == sum(word)
            assert 0 <= s <= k
            assert c == sum(
                3 ** (s - prefix_counts[i - 1]) * 2 ** (i - 1)
                for i in range(1, k + 1)
                if word[i - 1]
            )
            assert (c > 0) == (s > 0)
            assert c + 2**k <= 3**s * 2 ** (k - s)
            assert 2**s * (c + 2**k) <= 3**s * 2**k
            assert c <= bound
            odd_last = word == (0,) * (k - s) + (1,) * s
            if c == bound:
                word_equality_count += 1
            assert (c == bound) == odd_last

    # Independently evaluated named counterexamples, including all edge data.
    named: dict[str, dict[str, object]] = {}

    # A direct spot-check refutes the requested n=27 maximum clause.  This is
    # deliberately not a claim about the whole census; D/G own that audit.
    drop27 = first_drop(27, 12 * (27).bit_length())
    drop703 = first_drop(703, 12 * (703).bit_length())
    drop1407 = first_drop(1407, 12 * (1407).bit_length())
    assert drop27 == (59, 23)
    assert drop703 == (81, 628)
    assert drop1407 == (81, 1256)
    named["n27_is_not_even_the_maximum"] = {
        "n27": {"firstDrop": drop27[0], "value": drop27[1], "size": (27).bit_length()},
        "n703": {"firstDrop": drop703[0], "value": drop703[1], "size": (703).bit_length()},
        "n1407": {"firstDrop": drop1407[0], "value": drop1407[1], "size": (1407).bit_length()},
        "scope": "three independent direct trajectories only; no global maximum asserted here",
    }

    xs, word, s, c = run(3, 0)
    q_lhs = Fraction(2**0)
    q_rhs = 3**s * (1 + Fraction(c, 3**s * 3))
    assert non_descent(3, xs) and q_lhs == q_rhs == 1 and not q_lhs < q_rhs
    named["strict_Q_k_zero_n_3"] = {
        "n": 3, "k": 0, "S": s, "C": c, "orbit": xs[-1],
        "lhs": str(q_lhs), "rhs": str(q_rhs), "nonDescent": True,
    }

    xs, word, s, c = run(0, 1)
    q_lhs = Fraction(2)
    q_rhs = Fraction(1)  # total division: 0 / 0 = 0
    assert non_descent(0, xs) and not q_lhs <= q_rhs
    named["nonstrict_Q_n_zero_k_1"] = {
        "n": 0, "k": 1, "S": s, "C": c, "orbit": xs[-1],
        "lhs": str(q_lhs), "rhs": str(q_rhs), "nonDescent": True,
    }
    assert 2 * 3**s <= 2**1 and c <= 3**s * 0
    assert not any(xs[j] < 0 for j in range(1, 2))
    named["drop_criterion_cannot_weaken_C_lt_to_le"] = {
        "n": 0, "k": 1, "S": s, "C": c,
        "power_hypothesis": True, "nonstrict_correction_hypothesis": True,
        "drop_exists": False,
    }

    xs, word, s, c = run(1, 2)
    nat_lhs = 2**2
    nat_rhs = 3**s * (1 + c // (3**s * 1))
    assert xs == [1, 2, 1] and word == (1, 0) and (s, c) == (1, 1)
    assert non_descent(1, xs) and nat_lhs == 4 and nat_rhs == 3
    assert not nat_lhs <= nat_rhs
    named["nonstrict_Nat_div_trivial_cycle"] = {
        "n": 1, "k": 2, "S": s, "C": c, "orbit": xs[-1],
        "lhs": nat_lhs, "rhs": nat_rhs, "nonDescent": True,
    }

    xs, word, s, c = run(1, 2)
    q_lhs = Fraction(2**2)
    q_rhs = 3**s * (1 + Fraction(c, 3**s * 1))
    assert q_lhs == q_rhs == 4 and not q_lhs < q_rhs
    named["strict_Q_trivial_cycle"] = {
        "n": 1, "k": 2, "S": s, "C": c, "orbit": xs[-1],
        "lhs": str(q_lhs), "rhs": str(q_rhs), "nonDescent": True,
    }

    xs1, word1, s1, c1 = run(1, 2)
    xs2, word2, s2, c2 = run(2, 2)
    bound1 = (3**s1 - 2**s1) * 2 ** (2 - s1)
    bound2 = (3**s2 - 2**s2) * 2 ** (2 - s2)
    assert word1 == (1, 0) and word2 == (0, 1)
    assert s1 == s2 == 1 and c1 < bound1 and c2 == bound2
    named["odd_count_alone_does_not_give_bound_equality"] = {
        "n_early_odd": 1, "n_odd_suffix": 2, "k": 2,
        "S_early_odd": s1, "S_odd_suffix": s2,
        "C_early_odd": c1, "C_odd_suffix": c2,
        "bound_early_odd": bound1, "bound_odd_suffix": bound2,
    }

    xs, word, s, c = run(2, 1)
    assert xs == [2, 1] and (s, c) == (0, 0) and not c > 0
    named["positive_k_does_not_imply_positive_C"] = {
        "n": 2, "k": 1, "S": s, "C": c, "orbit": xs[-1]
    }

    xs, word, s, c = run(3, 1)
    assert non_descent(3, xs) and 2**1 < 3**s
    assert tsub(2**1, 3**s) * 3 <= c
    assert (2**1 - 3**s) * 3 <= c
    named["truncated_gap_without_sign_hypothesis"] = {
        "n": 3, "k": 1, "S": s, "C": c, "orbit": xs[-1],
        "Nat_gap_times_n": tsub(2**1, 3**s) * 3,
        "Int_gap_times_n": (2**1 - 3**s) * 3,
    }

    # The requested criterion really produces a witness whenever its
    # antecedent holds in the audited range (not merely fails under ND).
    criterion_witness_count = 0
    tsub_criterion_witness_count = 0
    for n in range(MAX_N + 1):
        for k in range(MAX_K + 1):
            xs, _, s, c = run(n, k)
            a, b = 2**k, 3**s
            drops = [j for j in range(1, k + 1) if xs[j] < n]
            if 2 * b <= a and c < b * n:
                assert drops
                criterion_witness_count += 1
            if c < tsub(a, b) * n:
                assert drops
                tsub_criterion_witness_count += 1

    # No positive-k failure with n >= 3 occurs in this finite sample.  This is
    # not evidence of a general proof: such a theorem would rule out every
    # nontrivial positive cycle by starting at its least element.
    assert not positive_k_strict_failures_n_ge_3

    result = {
        "schema": "level17-edge-audit-v1",
        "ranges": {
            "n": [0, MAX_N], "k": [0, MAX_K],
            "all_binary_words_max_length": MAX_WORD_LENGTH,
        },
        "counts": {
            "trajectories": trajectory_count,
            "non_descent_prefixes": non_descent_count,
            "abstract_words": word_count,
            "sharp_bound_equality_words": word_equality_count,
            "requested_criterion_witnesses": criterion_witness_count,
            "tsub_criterion_witnesses": tsub_criterion_witness_count,
            "strict_Q_failures_all_n_positive": len(strict_q_failures),
            "strict_Q_failures_n_ge_3_k_positive": len(positive_k_strict_failures_n_ge_3),
            "nonstrict_Nat_factored_failures": len(nat_factored_failures),
            "nonstrict_Int_factored_failures": len(int_factored_failures),
            "nonstrict_Q_zero_start_failures": len(zero_start_divided_failures),
        },
        "named_counterexamples": named,
        "first_failures": {
            "strict_Q": strict_q_failures[:12],
            "Nat_factored": nat_factored_failures[:12],
            "Int_factored": int_factored_failures[:12],
            "Q_zero_start": zero_start_divided_failures[:12],
        },
        "verified": [
            "affine identity and chronological odd-step correction sum",
            "C positive exactly when S positive",
            "subtraction-free, scaled, and truncated-subtraction correction bounds",
            "sharp correction bound equality exactly for odd-last words",
            "non-descent affine Nat/Int inequalities including truncated gap",
            "equality iff return and strictness iff strict endpoint growth",
            "both sufficient drop criteria and their bounded witnesses",
            "non-strict Q factored form for n positive",
            "strict Q form exactly under strict affine growth",
        ],
        "open_literal_subclaim": (
            "For all n>=3, k>=1 and non-descent prefixes, strict Q affine "
            "inequality without a non-return hypothesis; it would exclude "
            "every nontrivial positive accelerated Collatz cycle."
        ),
        "false_if_k_zero_allowed": named["strict_Q_k_zero_n_3"],
        "source_hashes_sha256": {},
    }
    for filename in ("edge_audit.py", "EdgeArithmetic.lean", "Counterexamples.inc.lean"):
        result["source_hashes_sha256"][filename] = hashlib.sha256(
            (ROOT / filename).read_bytes()
        ).hexdigest()

    (ROOT / "edge_audit.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps(result, indent=2, sort_keys=True))
    print("\nAUDIT PASSED")
    print(f"python={platform.python_version()} implementation={platform.python_implementation()}")
    print(f"elapsed_seconds={time.perf_counter() - started:.6f}")
    print(f"max_rss_kib={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}")
    print("No Lean or Lake process was invoked by this audit.")


if __name__ == "__main__":
    main()
