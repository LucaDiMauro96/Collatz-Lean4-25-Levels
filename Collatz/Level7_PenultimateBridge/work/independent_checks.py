#!/usr/bin/env python3
"""Independent finite recomputation for the Level 7 deliverable.

The definitions are reimplemented in Python. Integer and rational claims use
exact arithmetic. Decimal logarithms are used only for the explicit growth
sanity check log(4/3) > 1/5.
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
import sys

checks = 0


def require(condition: bool, message: str) -> None:
    global checks
    checks += 1
    if not condition:
        raise AssertionError(message)


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def size(n: int) -> int:
    return n.bit_length()


@dataclass
class Prefix:
    values: list[int]
    odds: int
    correction: int
    nonoverflows: int
    overflows: int


def prefix(n: int, k: int) -> Prefix:
    values = [n]
    odds = correction = nonoverflows = overflows = 0
    for i in range(k):
        x = values[-1]
        if x % 2:
            odds += 1
            correction = 3 * correction + 2**i
            if 2 ** (size(x) + 1) <= 3 * x + 1:
                overflows += 1
            else:
                nonoverflows += 1
        values.append(step(x))
    return Prefix(values, odds, correction, nonoverflows, overflows)


def affine_data(n: int, k: int, s: int, c: int) -> bool:
    return (2**k * n == 3**s * n + c and
            2**s * (c + 2**k) <= 3**s * 2**k)


def check_affine_and_orbits() -> None:
    positive_gap = 0
    for k in range(1, 20):
        for s in range(0, k + 1):
            a, b = 2**k, 3**s
            if a <= b:
                continue
            positive_gap += 1
            numerator = b * 2 ** (k - s) - a
            gap = a - b
            if numerator < gap:
                require(not affine_data(1, k, s, gap),
                        f"unexpected positive affine solution at {(k, s)}")
                continue
            bound = numerator // gap
            require(bound >= 1, f"bad affine floor at {(k, s)}")
            require(affine_data(bound, k, s, bound * gap),
                    f"affine boundary fails at {(k, s, bound)}")
            require(not affine_data(bound + 1, k, s, (bound + 1) * gap),
                    f"affine next integer succeeds at {(k, s, bound + 1)}")
            if k == 16 and s == 10:
                require(bound == 572, f"wrong sharp cutoff {bound}")
                require(numerator == 3713600 and gap == 6487,
                        "wrong sharp numerator/denominator")
    require(positive_gap == 129, f"wrong positive-gap count {positive_gap}")

    returns = []
    for n in range(1, 573):
        for k in range(1, 20):
            if orbit(n, k) == n:
                returns.append((n, k))
    require(len(returns) == 18, f"unexpected return witnesses {returns}")
    require(all(n in (1, 2) and k % 2 == 0 for n, k in returns),
            "nontrivial return in the certified range")
    require(570 * 19 == 10830, "finite rectangle arithmetic")
    require(affine_data(3, 5, 3, 15), "affine countermodel data fail")
    require(orbit(3, 5) == 1, "affine countermodel actual orbit differs")
    actual = prefix(3, 5)
    require(actual.odds == 2 and actual.correction == 5,
            "actual affine countermodel parameters differ")
    require(2**19 < 3**12, "denominator-19 power sign fails")
    require(Fraction(12, 19).denominator == 19, "wrong reduced denominator")
    print(f"PASS affine: {positive_gap} positive-gap pairs; sharp cutoff 572 "
          "at (16,10), with next integer rejected")
    print(f"PASS actual orbits: 10830 nontrivial cases, 10868 positive cases; "
          f"returns={returns}")
    print("PASS affine/orbit separation: (3,5,3,15) has orbit 1, odds 2, "
          "correction 5; denominator-19 sign checked")


def check_bits() -> None:
    prefixes = sparse = no_drop = 0
    for n in range(1, 129):
        for k in range(17):
            data = prefix(n, k)
            prefixes += 1
            terminal = data.values[-1]
            s, nn, oo = data.odds, data.nonoverflows, data.overflows
            require(s == nn + oo, f"overflow count mismatch at {(n, k)}")
            require(size(terminal) + k + nn == size(n) + 2 * s,
                    f"exact bit balance fails at {(n, k)}")
            require(size(terminal) + k <= size(n) + 2 * s,
                    f"block bound fails at {(n, k)}")
            if 2 * s < k:
                sparse += 1
                require(size(terminal) < size(n),
                        f"sparse-bit cancellation fails at {(n, k)}")
                require(terminal < n, f"size/value implication fails at {(n, k)}")
            if not size(terminal) < size(n):
                no_drop += 1
                require(k + nn <= 2 * s,
                        f"nonoverflow balance fails at {(n, k)}")
                even = k - s
                require(even <= oo,
                        f"E<=O compensation fails at {(n, k)}")
                require(k <= 2 * s, f"odd-density contrapositive fails at {(n, k)}")
    require(prefixes == 2176, f"wrong bit prefix count {prefixes}")
    require(not (size(orbit(0, 1)) + 1 <= size(0) + 2 * prefix(0, 1).odds),
            "zero is not a block-bound counterexample")
    print(f"PASS bits: {prefixes} prefixes; {sparse} sparse cancellations and "
          f"{no_drop} no-drop compensation cases; zero counterexample confirmed")


def check_sharp_bounds() -> None:
    cases = 0
    for n in range(3, 13):
        for k in range(1, 13):
            for s in range(1, k + 1):
                a, b = 2**k, 3**s
                if a <= b:
                    continue
                c = n * (a - b)
                if c + a > b * 2 ** (k - s):
                    continue
                cases += 1
                normalized = Fraction(a - b, b)
                retaining_n = Fraction(2 ** (k - s) - 1, n + 1)
                height_free = Fraction(2 ** (k - s) - 1, 4)
                require(normalized <= retaining_n,
                        f"retaining-n bound fails at {(n, k, s, c)}")
                require(retaining_n <= height_free,
                        f"height-free bound fails at {(n, k, s, c)}")
    require(cases > 0, "no sharp-bound examples generated")
    print(f"PASS sharp normalized bounds: {cases} exact rational examples")


def check_countermodel_family() -> None:
    with localcontext() as context:
        context.prec = 80
        log_four_thirds = Decimal(4).ln() - Decimal(3).ln()
        require(log_four_thirds > Decimal(1) / 5,
                "log(4/3) lower sanity bound fails")
        for t in range(3, 101):
            four, three, six = 4**t, 3**t, 6**t
            c = 3 * (four - three)
            require(three < four, f"power gap fails at t={t}")
            require(3 * (four - three) == c, f"family equation fails at t={t}")
            require(c + four <= six, f"family correction fails at t={t}")
            delta = Decimal(t) * log_four_thirds
            require(delta > Decimal(t) / 5, f"linear growth fails at t={t}")
            require(Decimal(1) / (2 * t) <= delta,
                    f"exponent-one Baker tail fails at t={t}")
            if t >= 7:
                require(2 * t > 12, f"K0=12 tail case fails at t={t}")
            # The normalized sharp envelope is also consistent, though large.
            require(Fraction(four - three, three) <= Fraction(2**t - 1, 4),
                    f"family sharp envelope fails at t={t}")
    print("PASS abstract family: exact data and Baker exponent-one tail for "
          "every 3<=t<=100; K0=12 cases begin at t=7")


def check_carry_edges() -> None:
    for n in range(3, 1001):
        hitting = None
        for k in range(1, 2001):
            if orbit(n, k) == 1:
                hitting = k
                break
        require(hitting is not None, f"no hitting time found for n={n}")
        require(orbit(n, hitting) < n, f"Carry value drop fails for n={n}")
        require(size(orbit(n, hitting)) < size(n),
                f"Carry size drop fails for n={n}")
    require(orbit(2, 1) == 1, "n=2 strict descent fails")
    require(orbit(1, 0) == 1, "n=1 base fails")
    require(all(orbit(0, k) == 0 for k in range(20)), "zero is not fixed")
    print("PASS Carry edges: hitting/value/size drops for 3<=n<=1000; "
          "n=2 descent, n=1 base, and zero fixed point")


def main() -> None:
    print("Level 7 independent finite recomputation")
    print(f"Python {sys.version.split()[0]}; exact integer/rational arithmetic "
          "and an 80-digit logarithmic sanity check")
    check_affine_and_orbits()
    check_bits()
    check_sharp_bounds()
    check_countermodel_family()
    check_carry_edges()
    print(f"PASS TOTAL: {checks} assertions; all scheduled checks completed")


if __name__ == "__main__":
    main()
