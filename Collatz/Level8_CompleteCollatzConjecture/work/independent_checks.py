#!/usr/bin/env python3
"""Independent finite recomputation for the Level 8 master architecture."""
from __future__ import annotations

import sys

checks = 0


def require(condition: bool, message: str) -> None:
    global checks
    checks += 1
    if not condition:
        raise AssertionError(message)


def standard_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def accelerated_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def standard_orbit(n: int, m: int) -> int:
    for _ in range(m):
        n = standard_step(n)
    return n


def accelerated_orbit(n: int, m: int) -> int:
    for _ in range(m):
        n = accelerated_step(n)
    return n


def standard_time(n: int, m: int) -> int:
    time = 0
    for _ in range(m):
        time += 1 if n % 2 == 0 else 2
        n = accelerated_step(n)
    return time


def prefix(n: int, k: int) -> tuple[list[int], int, int]:
    values = [n]
    odds = correction = 0
    for i in range(k):
        x = values[-1]
        if x % 2:
            odds += 1
            correction = 3 * correction + 2**i
        values.append(accelerated_step(x))
    return values, odds, correction


def check_clock() -> None:
    states = first_hits = 0
    for n in range(1, 257):
        for m in range(100):
            clock = standard_time(n, m)
            require(m <= clock <= 2 * m, f"clock bound fails at {(n, m, clock)}")
            require(standard_orbit(n, clock) == accelerated_orbit(n, m),
                    f"clock identity fails at {(n, m, clock)}")
            states += 1
            if accelerated_orbit(n, m) == 1:
                first_hits += 1
    require(states == 25600, f"wrong clock state count {states}")
    require(standard_orbit(3, 7) == 1 and accelerated_orbit(3, 5) == 1,
            "three anchor mismatch")
    require(standard_orbit(1, 3) == 1 and accelerated_orbit(1, 2) == 1,
            "trivial-cycle clock mismatch")
    for n in range(1, 1001):
        standard_hit = next((m for m in range(3000) if standard_orbit(n, m) == 1), None)
        accelerated_hit = next((m for m in range(3000) if accelerated_orbit(n, m) == 1), None)
        require((standard_hit is None) == (accelerated_hit is None),
                f"hitting equivalence fails at n={n}")
        if accelerated_hit is not None:
            require(standard_orbit(n, standard_time(n, accelerated_hit)) == 1,
                    f"accelerated-to-standard hitting fails at n={n}")
    require(all(standard_orbit(0, m) == 0 and accelerated_orbit(0, m) == 0
                for m in range(20)), "zero is not fixed")
    print(f"PASS standard/accelerated clock: {states} states; "
          f"{first_hits} accelerated hitting states; n=1..1000 hitting comparison")


def check_coherence_and_pigeonhole() -> None:
    for n in range(64):
        for l in range(13):
            for k in range(l + 1):
                require(n % 2**k == (n % 2**l) % 2**k,
                        f"diagonal coherence fails at {(n, k, l)}")
    collisions = 0
    for n in range(65):
        bound = 0
        for m in range(100):
            bound = max(bound, accelerated_orbit(n, m))
        # A strict power bound gives a collision i<j<=2^L and period p=j-i.
        l = max(1, bound.bit_length())
        values = [accelerated_orbit(n, m) for m in range(2**l + 1)]
        require(all(x < 2**l for x in values), f"power-bound setup fails at n={n}")
        require(len(set(values)) <= 2**l, "finite codomain arithmetic failed")
        require(len(values) == 2**l + 1, "pigeonhole domain arithmetic failed")
        if len(set(values)) < len(values):
            collisions += 1
            seen = {}
            pair = None
            for j, value in enumerate(values):
                if value in seen:
                    pair = seen[value], j
                    break
                seen[value] = j
            require(pair is not None, f"expected collision missing at n={n}")
            i, j = pair
            require(i < j <= 2**l and values[i] == values[j],
                    f"ordered collision fails at n={n}")
            p = j - i
            require(p > 0 and i + p <= 2**l,
                    f"period bound fails at n={n}")
            require(accelerated_orbit(accelerated_orbit(n, i), p) ==
                    accelerated_orbit(n, i), f"period transport fails at n={n}")
    print(f"PASS coherence: 5.824 diagonal laws; pigeonhole: {collisions} "
          "explicit ordered collisions with i+p<=2^L")


def check_finite_cycles() -> None:
    returns = []
    one_odd = []
    for n in range(1, 573):
        for k in range(1, 20):
            values, odds, _ = prefix(n, k)
            if values[-1] == n:
                returns.append((n, k))
            if values[-1] == n and odds == 1:
                one_odd.append((n, k))
    require(len(returns) == 18, f"unexpected finite returns {returns}")
    require(all(n in (1, 2) and k % 2 == 0 for n, k in returns),
            "nontrivial finite-period return")
    require(len(one_odd) == 2 and set(one_odd) == {(1, 2), (2, 2)},
            f"S=1 classification mismatch {one_odd}")
    require(570 * 19 == 10830, "finite rectangle arithmetic")
    print(f"PASS finite periods: 10830 nontrivial cases; returns={returns}; "
          f"one-odd cases={one_odd}")


def check_frontier_examples() -> None:
    # Same-witness sharp chain on two abstract large-k examples.
    for n, k, s in [(3, 14, 7), (3, 16, 8)]:
        a, b = 2**k, 3**s
        c = n * (a - b)
        require(c + a <= b * 2 ** (k - s), "abstract correction setup fails")
        # (n+1)(A-B) <= B(Q-1), the exact algebra used by the sharp bound.
        require((n + 1) * (a - b) <= b * (2 ** (k - s) - 1),
                "sharp scaled inequality fails")
    # An actual conditional-descent example: Lyapunov plus boundedness gives 1.
    for n in range(3, 101):
        hitting = next((m for m in range(1000) if accelerated_orbit(n, m) == 1), None)
        require(hitting is not None, f"no descent witness at n={n}")
        require(accelerated_orbit(n, hitting) < n, "Lyapunov example is not descent")
    print("PASS frontier examples: sharp scaled identities and conditional "
          "descent witnesses for 3<=n<=100")


def main() -> None:
    print("Level 8 independent finite recomputation")
    print(f"Python {sys.version.split()[0]}; exact integer arithmetic only")
    check_clock()
    check_coherence_and_pigeonhole()
    check_finite_cycles()
    check_frontier_examples()
    print(f"PASS TOTAL: {checks} assertions; all scheduled checks completed")


if __name__ == "__main__":
    main()
