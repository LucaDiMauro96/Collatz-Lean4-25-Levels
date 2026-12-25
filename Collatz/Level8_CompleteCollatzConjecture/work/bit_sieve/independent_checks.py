#!/usr/bin/env python3
"""Independent executable audit for the finite BitRunSieve claims."""


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def first_size_descent(n: int, limit: int = 1000) -> int:
    target = n.bit_length()
    x = n
    for k in range(1, limit + 1):
        x = step(x)
        if x.bit_length() < target:
            return k
    raise AssertionError(f"no size descent for {n} within {limit}")


def first_reaches_one(n: int, limit: int = 1000) -> int:
    x = n
    if x == 1:
        return 0
    for k in range(1, limit + 1):
        x = step(x)
        if x == 1:
            return k
    raise AssertionError(f"did not reach one for {n} within {limit}")


descent = {n: first_size_descent(n) for n in range(3, 4096)}
arrival = {n: first_reaches_one(n) for n in range(1, 4096)}
max_descent = max(descent.values())
max_arrival = max(arrival.values())
print(f"descent maximum = {max_descent}; witnesses = "
      f"{[n for n, k in descent.items() if k == max_descent]}")
print(f"arrival maximum = {max_arrival}; witnesses = "
      f"{[n for n, k in arrival.items() if k == max_arrival]}")
for n in (27, 31, 2223, 3711):
    print(f"n={n}: first descent={descent.get(n)}, first arrival={arrival[n]}")
assert descent[27] == 65
assert descent[31] == 62
assert descent[2223] == 88
assert max_descent == 88
assert max_arrival == 150
assert arrival[3711] == 150
assert all(1 <= k <= 88 for k in descent.values())
assert all(orbit(n, k) == 1 for n, k in arrival.items())
assert not any(orbit(27, k).bit_length() < (27).bit_length() for k in range(1, 61))
print(f"orbit(27,60)={orbit(27,60)}, size={orbit(27,60).bit_length()}, size(27)=5")

# Explicit boundary anchors, including the fixed point zero and the lower
# endpoints of the three modulo-four cases.
assert step(0) == 0 and all(orbit(0, k) == 0 for k in range(20))
assert orbit(4, 2) == 1 and orbit(4, 2).bit_length() + 2 == (4).bit_length()
assert orbit(5, 2) == 4 and orbit(5, 2).bit_length() == (5).bit_length()
assert step(6) == 3 and step(6).bit_length() + 1 == (6).bit_length()
assert arrival[1] == 0 and arrival[2] == 1
assert orbit(7, 3) == 26 and 7 + 1 == 2 ** 3 and (7).bit_length() == 3

# Exact modulo-four identities and the corrected residue-one size relation.
residue_one_size_failures = []
for n in range(3, 4096):
    if n % 4 == 0 and n >= 4:
        assert orbit(n, 2) == n // 4
        assert orbit(n, 2).bit_length() + 2 == n.bit_length()
    elif n % 4 == 2 and n >= 6:
        assert step(n) == n // 2
        assert step(n).bit_length() + 1 == n.bit_length()
    elif n % 4 == 1 and n >= 5:
        assert orbit(n, 2) == (3 * n + 1) // 4 < n
        assert orbit(n, 2).bit_length() <= n.bit_length()
        if not orbit(n, 2).bit_length() < n.bit_length():
            residue_one_size_failures.append(n)
    if not any(orbit(n, k).bit_length() < n.bit_length() for k in (1, 2)):
        assert n % 4 in (1, 3)
assert residue_one_size_failures[:5] == [5, 13, 21, 25, 29]
assert orbit(5, 2) == 4 and orbit(5, 2).bit_length() == (5).bit_length()
print(f"residue-one strict-size failures below 4096 = {len(residue_one_size_failures)}; "
      f"first five = {residue_one_size_failures[:5]}")

# Exhaustive small odd-prefix formula, positivity, and bit-bound audit.
odd_prefix_instances = 0
for n in range(4096):
    values = [orbit(n, j) for j in range(n.bit_length() + 1)]
    for r in range(n.bit_length() + 1):
        if not all(values[j] % 2 == 1 for j in range(r)):
            continue
        factor = 2 ** r
        assert (n + 1) % factor == 0
        m = (n + 1) // factor
        assert m >= 1
        assert values[r] == 3 ** r * m - 1
        assert factor <= n + 1
        odd_prefix_instances += 1
        if r == n.bit_length():
            assert values[r] % 2 == 0
print(f"odd-prefix instances checked = {odd_prefix_instances}")
print("all independent finite assertions passed")
