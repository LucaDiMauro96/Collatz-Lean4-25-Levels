#!/usr/bin/env python3
"""Independent finite recomputation for Level 5 bit dynamics and pigeonhole."""
from pathlib import Path
import json

LEVEL = Path(__file__).resolve().parents[1]


def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def size(n):
    return n.bit_length()


def orbit(n, m):
    for _ in range(m):
        n = step(n)
    return n


step_checks = 0
for n in range(256):
    L = size(n)
    T = step(n)
    if n % 2 == 0:
        assert size(T) == max(L - 1, 0)
    elif n > 0:
        assert size(T) in (L, L + 1)
        assert (size(T) == L + 1) == (2**(L + 1) <= 3*n + 1)
        assert (size(T) == L) == (3*n + 1 < 2**(L + 1))
    step_checks += 1
assert step(0) == 0 and size(step(0)) == 0
assert (step(1), size(step(1))) == (2, 2)
assert (step(3), size(step(3))) == (5, 3)
assert (step(5), size(step(5))) == (8, 4)
assert (step(9), size(step(9))) == (14, 4)

window_checks = 0
for L in range(10):
    for x in range(256):
        window = all(((x >> j) & 1) == 0 for j in range(L, x.bit_length() + 1))
        assert (x < 2**L) == window
        assert (size(x) <= L) == window
        window_checks += 1
assert not any(((1 >> j) & 1) for j in range(1, 2))  # empty window is not used below
assert all(((0 >> j) & 1) == 0 for j in range(5))

stabilization_checks = 0
for L in range(10):
    for x in range(256):
        stable = all(x % 2**k == x % 2**L for k in range(L, 11))
        assert stable == (x < 2**L)
        stabilization_checks += 1

collision_checks = 0
for n in range(16):
    values = [orbit(n, m) for m in range(128)]
    L = max(map(size, values))
    seen = {}
    found = None
    for j in range(2**L + 1):
        x = orbit(n, j)
        assert x < 2**L
        if x in seen:
            i = seen[x]
            found = (i, j - i, j)
            break
        seen[x] = j
    assert found is not None
    i, p, j = found
    assert 0 < p and i + p == j <= 2**L
    assert orbit(orbit(n, i), p) == orbit(n, i)
    collision_checks += 1

# A successor orbit defeats every finite window up to L=8.
for L in range(9):
    assert any(2 + m >= 2**L for m in range(2**L + 1))

summary = {
    "status": "PASS",
    "step_dynamics_checks": step_checks,
    "single_point_window_checks": window_checks,
    "coherent_stabilization_checks": stabilization_checks,
    "explicit_orbit_collision_checks": collision_checks,
    "successor_unbounded_window_checks": 9,
    "zero_bit_support": "empty",
}
(LEVEL / "checks" / "finite-tests-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
for key, value in summary.items():
    print(f"{key}: {value}")
print("PASS: independent Level 5 finite checks")
