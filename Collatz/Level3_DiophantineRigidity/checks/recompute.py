#!/usr/bin/env python3
"""Exhaustive finite checks of cycle correction, bounds and S=1 classification."""
from math import log


def T(n):
    return n//2 if n % 2 == 0 else (3*n+1)//2


def data(n, k):
    x, S, C = n, 0, 0
    odd_times = []
    for i in range(k):
        if x % 2:
            S += 1
            C = 3*C + 2**i
            odd_times.append(i)
        x = T(x)
    return x, S, C, odd_times

checked = 0
closed = 0
for n in range(1, 31):
    for k in range(9):
        x, S, C, times = data(n, k)
        assert 2**k*x == 3**S*n+C, (n, k, x, S, C)
        assert 2**S*(C+2**k) <= 3**S*2**k, (n, k, S, C)
        assert C+2**k <= 3**S*2**(k-S), (n, k, S, C)
        assert (S == 0) == (C == 0), (n, k, S, C)
        if S:
            assert C > 0
        if x == n:
            closed += 1
            assert 3**S <= 2**k
            if k:
                assert S > 0, (n, k)
            if S:
                assert 2**k-3**S >= 1
                lhs = k*log(2)-S*log(3)
                rhs = C/(n*3**S)
                assert 0 < lhs < rhs, (n, k, S, C, lhs, rhs)
            if S == 1:
                assert len(times) == 1
                i = times[0]
                assert C == 2**i
                assert (n, k, i) in {(1, 2, 0), (2, 2, 1)}, (n, k, i)
        checked += 1

assert data(1, 2)[:3] == (1, 1, 1)
assert data(2, 2)[:3] == (2, 1, 2)
# The all-odd prefix makes the scaled bound an equality.
for k in range(1, 7):
    C = 0
    for i in range(k):
        C = 3*C + 2**i
    assert C+2**k == 3**k, (k, C)
print(f"Exact identity and sharp bound passed for {checked} prefixes (n=1..30, k=0..8).")
print(f"Checked {closed} closed-orbit prefixes, including all S=1 cases: only (1,2,0) and (2,2,1).")
print("Trivial values C(1,2)=1 and C(2,2)=2, log reduction, and all-odd equality passed.")
