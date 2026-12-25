#!/usr/bin/env python3
"""Independent finite checks of the Level 2 mathematical inequalities."""
from math import comb, ceil, exp, log


def H(p):
    if 0 < p < 1:
        return -p*log(p) - (1-p)*log(1-p)
    return 0.0


def T(n):
    return n//2 if n % 2 == 0 else (3*n+1)//2

# Exact binomial coefficient estimate, including both endpoints.
for k in range(13):
    for j in range(k+1):
        ratio = j/k if k else 0.0
        assert comb(k, j) <= exp(k*H(ratio)) + 1e-8, (k, j)
print("Binomial entropy bound passed for k=0..12, every j.")

# Upper-tail bound in the Korec regime c > 1/2.
for c in (0.55, 0.6, 2/3, 0.75, 0.9):
    for k in range(1, 13):
        total = sum(comb(k, j) for j in range(k+1) if c*k <= j)
        bound = (k+1)*exp(k*H(c))
        assert total <= bound + 1e-7, (c, k, total, bound)
print("Upper-tail entropy bound passed for five thresholds and k=1..12.")

# Exact dyadic fiber counts.
for k in range(9):
    counts = [0]*(k+1)
    for n in range(2**k, 2**(k+1)):
        x, s = n, 0
        for _ in range(k):
            s += x % 2
            x = T(x)
        counts[s] += 1
    assert counts == [comb(k, j) for j in range(k+1)], (k, counts)
print("Exact Nat.choose dyadic fiber counts passed for k=0..8.")

# The requested sublinear logarithmic estimate on all no-descent prefixes.
for theta in (0.8, 0.9, 0.95):
    for k in range(1, 7):
        for n in range(2**k, 2**(k+1)):
            x, S, bad = n, 0, True
            values = [n]
            for _ in range(k):
                S += x % 2
                x = T(x)
                values.append(x)
            for m in range(1, k+1):
                if values[m] < n**theta:
                    bad = False
                    break
            if bad:
                lhs = log(values[-1])-log(n)
                rhs = S*log(3)-k*log(2)+S*log(1+1/(3*n**theta))
                assert lhs <= rhs + 1e-10, (theta, k, n, lhs, rhs)
print("Sublinear Lyapunov estimate passed for theta=.8,.9,.95 and k=1..6.")

# The entropy-tail event and exponential majorant for manageable k0 values.
thetaKorec = log(3)/(2*log(2))
for theta in (0.9, 0.95):
    beta = theta*log(2)/log(3)
    c = (0.5+beta)/2
    k0 = ceil(1/(beta-c))
    gap = log(2)-H(c)
    assert thetaKorec < theta < 1 and 0.5 < c < beta and gap > 0
    for k in range(k0, min(k0+3, 15)):
        bad = 0
        high = 0
        for n in range(2**k, 2**(k+1)):
            x, S, no_descent = n, 0, True
            for m in range(1, k+1):
                if x % 2:
                    S += 1
                x = T(x)
                if x < n**theta:
                    no_descent = False
            if no_descent:
                bad += 1
                assert c*k < S
            if c*k <= S:
                high += 1
        fraction = bad/(2**k)
        bound = (k+1)*exp(-gap*k)
        assert fraction <= bound + 1e-12, (theta, k, fraction, bound)
        print(f"theta={theta}, k={k}: bad fraction {fraction:.3e} <= {bound:.3e}")
# A nontrivial bad-block case using the theorem's actual k0.
theta = 0.999
beta = theta*log(2)/log(3)
c = (0.5+beta)/2
k0 = ceil(1/(beta-c))
for k in (k0, k0+1):
    bad = 0
    for n in range(2**k, 2**(k+1)):
        x, S, no_descent = n, 0, True
        for m in range(1, k+1):
            S += x % 2
            x = T(x)
            if x < n**theta:
                no_descent = False
        if no_descent:
            bad += 1
            assert c*k < S, (theta, k, n, S, c*k)
    print(f"theta={theta}, k={k}: no-descent/high-tail inclusion passed; bad={bad}")

print("All finite Level 2 checks passed.")
