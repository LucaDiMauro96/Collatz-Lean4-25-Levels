#!/usr/bin/env python3
"""Finite sanity checks for the Terras density proof (not the Lean proof)."""
from itertools import product

assert 7**11 < 2**31
print(f"7^11={7**11} < 2^31={2**31}")

def step(n):
    return n // 2 if n % 2 == 0 else (3*n+1)//2

for N in range(1, 9):
    seen = set()
    for n in range(2**N):
        x = n
        bits = []
        for _ in range(N):
            bits.append(x % 2)
            x = step(x)
        seen.add(tuple(bits))
        if n < 2:
            continue
        x = n
        odd = 0
        bad = True
        for k in range(N+1):
            if x < n:
                bad = False
                break
            if k < N:
                odd += x % 2
                x = step(x)
        if bad:
            assert odd / N > 11/20, (N, n, odd)
    assert len(seen) == 2**N
    assert seen == set(product((0, 1), repeat=N))
    print(f"N={N}: prefix bijection and no-descent/high-frequency implication passed")
print("All finite checks passed for N=1..8.")
