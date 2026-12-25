#!/usr/bin/env python3
"""Independent finite recomputation for the Level 6 Lean deliverable.

This script deliberately reimplements the mathematical definitions instead of
importing or parsing Lean. Integer claims use exact Python integers. Decimal
logarithms are used only for numerical inequality checks, at two precisions.
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import sys


checks = 0


def require(condition: bool, message: str) -> None:
    global checks
    checks += 1
    if not condition:
        raise AssertionError(message)


def accelerated_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def accelerated_orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = accelerated_step(n)
    return n


def size(n: int) -> int:
    """Nat.size, including size(0) = 0."""
    return n.bit_length()


@dataclass
class Prefix:
    values: list[int]
    odds: int
    correction: int
    nonoverflows: int
    all_odd_overflow: bool
    no_odd_overflow: bool


def prefix_data(n: int, k: int) -> Prefix:
    values = [n]
    odds = correction = nonoverflows = 0
    all_odd_overflow = True
    no_odd_overflow = True
    for i in range(k):
        x = values[-1]
        if x % 2 == 1:
            odds += 1
            correction = 3 * correction + 2**i
            overflow = 2 ** (size(x) + 1) <= 3 * x + 1
            if not overflow:
                nonoverflows += 1
            all_odd_overflow = all_odd_overflow and overflow
            no_odd_overflow = no_odd_overflow and not overflow
        values.append(accelerated_step(x))
    return Prefix(values, odds, correction, nonoverflows,
                  all_odd_overflow, no_odd_overflow)


def word_data(bits: tuple[bool, ...]) -> tuple[int, int]:
    odds = correction = 0
    for i, odd in enumerate(bits):
        if odd:
            odds += 1
            correction = 3 * correction + 2**i
    return odds, correction


def odd_suffix(bits: tuple[bool, ...]) -> bool:
    first_odd = next((i for i, bit in enumerate(bits) if bit), len(bits))
    return all(bits[first_odd:])


def check_small_periods() -> None:
    positive_returns = []
    for n in range(1, 151):
        for k in range(1, 13):
            if accelerated_orbit(n, k) == n:
                positive_returns.append((n, k))
    require(len(positive_returns) == 12,
            f"unexpected positive return witnesses: {positive_returns}")
    require(all(n in (1, 2) and k % 2 == 0 for n, k in positive_returns),
            "nontrivial or odd-time return in the certified range")
    require(3 * 0 == 0 and 148 * 12 == 1776, "finite range arithmetic")
    require(accelerated_orbit(1, 2) == 1 and prefix_data(1, 2).odds == 1,
            "trivial witness based at one")
    require(accelerated_orbit(2, 2) == 2 and prefix_data(2, 2).odds == 1,
            "trivial witness based at two")

    ratios = {}
    for k in range(1, 13):
        for s in range(1, k + 1):
            denominator = 2**k - 3**s
            if denominator > 0:
                ratios[k, s] = Fraction(3**s * 2 ** (k - s), denominator)
    largest = max(ratios, key=ratios.get)
    require(largest == (8, 5), f"wrong maximizing exponents: {largest}")
    require(ratios[largest] == Fraction(1944, 13),
            f"wrong sharp ratio: {ratios[largest]}")
    require(ratios[largest] < 150, "the uniform n <= 150 bound fails")
    print(f"PASS small periods: 1776 nontrivial cases, 1800 positive cases; "
          f"returns={positive_returns}")
    print(f"PASS correction ratio: {len(ratios)} admissible exponent pairs; "
          f"maximum {ratios[largest]} at (k,S)={largest}, below 150")


def check_bit_balance() -> None:
    prefixes = steps = no_overflow_prefixes = equality_prefixes = 0
    for n in range(1, 129):
        for k in range(17):
            data = prefix_data(n, k)
            prefixes += 1
            terminal = data.values[-1]
            require(size(terminal) + k + data.nonoverflows ==
                    size(n) + 2 * data.odds,
                    f"bit balance fails at n={n}, k={k}")
            require(size(terminal) + k <= size(n) + 2 * data.odds,
                    f"bit upper bound fails at n={n}, k={k}")
            equality = size(terminal) + k == size(n) + 2 * data.odds
            require(equality == data.all_odd_overflow,
                    f"overflow equality characterization fails at n={n}, k={k}")
            require((data.nonoverflows == 0) == data.all_odd_overflow,
                    f"nonoverflow count characterization fails at n={n}, k={k}")
            equality_prefixes += int(equality)
            if data.no_odd_overflow:
                no_overflow_prefixes += 1
                require(data.nonoverflows == data.odds,
                        f"no-overflow count fails at n={n}, k={k}")
                require(size(terminal) + k == size(n) + data.odds,
                        f"no-overflow formula fails at n={n}, k={k}")
            for i, (x, y) in enumerate(zip(data.values, data.values[1:])):
                steps += 1
                if x % 2 == 0:
                    require(size(y) + 1 == size(x),
                            f"even size step fails at n={n}, i={i}")
                elif 2 ** (size(x) + 1) <= 3 * x + 1:
                    require(size(y) == size(x) + 1,
                            f"odd overflow size step fails at n={n}, i={i}")
                else:
                    require(size(y) == size(x),
                            f"odd nonoverflow size step fails at n={n}, i={i}")
    require(prefixes == 2176, f"wrong prefix count: {prefixes}")
    zero = prefix_data(0, 1)
    require(not (size(zero.values[-1]) + 1 <= size(0) + 2 * zero.odds),
            "zero is not a counterexample")
    require(prefix_data(1, 1).all_odd_overflow, "n=1 overflow boundary")
    require(prefix_data(9, 2).no_odd_overflow, "n=9 two-step nonoverflow")
    print(f"PASS bit balance: {prefixes} prefixes and {steps} individual steps; "
          f"{equality_prefixes} all-overflow and {no_overflow_prefixes} "
          "no-overflow prefixes; zero counterexample confirmed")


def check_corrections() -> None:
    words = equality_words = strict_words = 0
    for k in range(13):
        for bits in product((False, True), repeat=k):
            words += 1
            s, c = word_data(bits)
            conventional_left = c + 2**k
            conventional_right = 3**s * 2 ** (k - s)
            scaled_left = 2**s * (c + 2**k)
            scaled_right = 3**s * 2**k
            require(conventional_left <= conventional_right,
                    f"correction bound fails for {bits}")
            require(scaled_left <= scaled_right,
                    f"scaled correction bound fails for {bits}")
            suffix = odd_suffix(bits)
            require((conventional_left == conventional_right) == suffix,
                    f"conventional equality characterization fails for {bits}")
            require((scaled_left == scaled_right) == suffix,
                    f"scaled equality characterization fails for {bits}")
            equality_words += int(suffix)
            strict_words += int(not suffix)

    suffix_pairs = 0
    for d in range(13):
        for r in range(13):
            suffix_pairs += 1
            bits = (False,) * d + (True,) * r
            s, c = word_data(bits)
            require(s == r, f"suffix odd count fails at d={d}, r={r}")
            require(c + 2 ** (d + r) == 3**r * 2**d,
                    f"suffixFrom_eval fails at d={d}, r={r}")
    actual = prefix_data(12, 4)
    require(actual.values == [12, 6, 3, 5, 8],
            f"actual prefix differs: {actual.values}")
    require(actual.odds == 2 and actual.correction == 20,
            "actual prefix correction is not 20")
    require(actual.correction > 3**actual.odds,
            "actual prefix does not refute C <= 3^S")
    require(actual.values[-1] != 12, "actual prefix unexpectedly closes")
    require(words == 8191 and equality_words == 91,
            f"word totals differ: words={words}, equality={equality_words}")
    print(f"PASS corrections: {words} parity words; {equality_words} sharp "
          f"odd-suffix words and {strict_words} strict words; "
          f"{suffix_pairs} exact suffix identities; actual C=20 prefix checked")


def convergents(coefficients: list[int]) -> list[Fraction]:
    h_prev, h_curr = 0, 1
    q_prev, q_curr = 1, 0
    result = []
    for coefficient in coefficients:
        h_prev, h_curr = h_curr, coefficient * h_curr + h_prev
        q_prev, q_curr = q_curr, coefficient * q_curr + q_prev
        result.append(Fraction(h_curr, q_curr))
    return result


def power_condition(k: int, s: int, precision: int) -> tuple[bool, Decimal]:
    with localcontext() as context:
        context.prec = precision
        left = 2 * Decimal(k) * (Decimal(2**k) - Decimal(3**s))
        right = Decimal(3**s) * Decimal(3).ln()
        return left <= right, left / right


def check_continued_fractions() -> None:
    coefficients = [0, 1, 1, 1, 2, 2, 3, 1, 5, 2, 23]
    expected = [Fraction(0, 1), Fraction(1, 1), Fraction(1, 2),
                Fraction(2, 3), Fraction(5, 8), Fraction(12, 19),
                Fraction(41, 65), Fraction(53, 84), Fraction(306, 485),
                Fraction(665, 1054), Fraction(15601, 24727)]
    require(convergents(coefficients) == expected,
            "convergent recurrence disagrees with the certified list")
    with localcontext() as context:
        context.prec = 180
        theta = Decimal(2).ln() / Decimal(3).ln()
        x = theta
        independent_coefficients = []
        for _ in coefficients:
            coefficient = int(x)
            independent_coefficients.append(coefficient)
            x = 1 / (x - coefficient)
        require(independent_coefficients == coefficients,
                f"independent CF expansion differs: {independent_coefficients}")
        theta_text = format(theta, ".50f")
    require(3**15601 < 2**24727, "lower logarithmic bracket fails")
    require(2**50508 < 3**31867, "upper logarithmic bracket fails")
    for k, s in [(1, 1), (3, 2), (19, 12), (84, 53), (1054, 665)]:
        require(2**k < 3**s, f"above-ratio power sign fails at {(s, k)}")
    for k, s in [(8, 5), (485, 306), (24727, 15601)]:
        require(3**s < 2**k, f"below-ratio power sign fails at {(s, k)}")

    expected_conditions = {(1, 0): False, (2, 1): False, (65, 41): False,
                           (8, 5): True, (485, 306): True,
                           (24727, 15601): True}
    ratios = {}
    for (k, s), expected_status in expected_conditions.items():
        low_status, _ = power_condition(k, s, 90)
        high_status, ratio = power_condition(k, s, 160)
        require(low_status == high_status == expected_status,
                f"unstable or wrong power condition at k={k}, S={s}")
        ratios[k, s] = ratio
    print(f"PASS continued fractions: theta={theta_text}...")
    print("PASS convergents: " + ", ".join(str(q) for q in expected))
    print("PASS exact power brackets: 3^15601 < 2^24727 and "
          "2^50508 < 3^31867")
    for key, ratio in ratios.items():
        print(f"  PowerLegendre (k,S)={key}: {expected_conditions[key]}, "
              f"lhs/rhs={ratio:.12E}")


def check_countermodels() -> None:
    first = prefix_data(2, 4)
    require(first.values[-1] == 2 and first.odds == 2 and first.correction == 14,
            "twice-traversed trivial-cycle data differ")
    require(2**4 * 2 == 3**2 * 2 + 14 and first.correction > 3**2,
            "first correction countermodel equation fails")
    second = prefix_data(1, 8)
    require(second.values[-1] == 1 and second.odds == 4 and
            second.correction == 175 and min(second.values) == 1,
            "minimal fourfold trivial-cycle data differ")
    require(2**8 == 3**4 + 175 and 175 + 2**8 <= 3**4 * 2**4,
            "minimal countermodel identities fail")
    require(2**5 * 12 == 3**3 * 12 + 60 and 60 + 2**5 <= 3**3 * 2**2,
            "abstract countermodel identities fail")

    with localcontext() as context:
        context.prec = 100
        theta = Decimal(2).ln() / Decimal(3).ln()
        unit_rhs = 1 / (Decimal(8) * Decimal(3).ln())
        first_unit_error = theta - Decimal(2) / 4
        second_unit_error = theta - Decimal(4) / 8
        abstract_error = abs(theta - Decimal(3) / 5)
        abstract_legendre_rhs = 1 / (Decimal(2) * Decimal(5) ** 2)
        abstract_height_threshold = 2 * Decimal(5) / Decimal(3).ln()
        require(not (first_unit_error < unit_rhs),
                "first numerator-one estimate unexpectedly holds")
        require(not (second_unit_error < unit_rhs),
                "minimal numerator-one estimate unexpectedly holds")
        require(abstract_height_threshold < 12,
                "abstract large-height threshold is not satisfied")
        require(not (abstract_error < abstract_legendre_rhs),
                "abstract countermodel unexpectedly satisfies Legendre")
        gap = 8 * Decimal(2).ln() - 4 * Decimal(3).ln()
        require(gap > 1, "minimal countermodel does not have Delta > 1")
    print("PASS countermodels: (n,k,S,C)=(2,4,2,14), (1,8,4,175), "
          "and abstract (12,5,3,60); numerator-one/minimality inferences rejected")


def main() -> None:
    print("Level 6 independent finite recomputation")
    print(f"Python {sys.version.split()[0]}; exact integer arithmetic plus "
          "90/160-digit decimal log comparisons")
    check_small_periods()
    check_bit_balance()
    check_corrections()
    check_continued_fractions()
    check_countermodels()
    print(f"PASS TOTAL: {checks} assertions; all scheduled checks completed")


if __name__ == "__main__":
    main()
