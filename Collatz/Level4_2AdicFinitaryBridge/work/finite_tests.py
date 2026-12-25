#!/usr/bin/env python3
"""Independent exhaustive finite recomputation for the Level 4 formulas."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[1]
MAX_WORD_K = 6
MAX_LEVEL = 8
MAX_EDGE_K = 64


def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n, k):
    for _ in range(k):
        n = step(n)
    return n


def parity_prefix(n, k):
    out = []
    for _ in range(k):
        out.append(n % 2 == 1)
        n = step(n)
    return tuple(out)


def counts(bits):
    """Chronological S,C recurrence, shared by both word presentations."""
    S = C = 0
    for i, bit in enumerate(bits):
        if bit:
            S += 1
            C = 3 * C + 2**i
    return S, C


def euler(bits):
    k = len(bits)
    modulus = 2**k
    S, C = counts(bits)
    inverse = pow(pow(3, S, modulus), -1, modulus)
    return (-C * inverse) % modulus


def affine_step(bit, z):
    return (3 * z + 1) / 2 if bit else z / 2


def affine_run(bits, z):
    for bit in bits:
        z = affine_step(bit, z)
    return z


def periodic_residue(bits, L):
    k = len(bits)
    assert k > 0
    S, C = counts(bits)
    lam = 2**k - 3**S
    modulus = 2**L
    return C * pow(lam % modulus, -1, modulus) % modulus


def words(k):
    return product((False, True), repeat=k)


# Hand-checkable anchors, before trusting the general enumeration.
assert counts((True,)) == (1, 1)
assert counts((True, False)) == (1, 1)
assert counts((False, True)) == (1, 2)
assert counts((True, True)) == (2, 5)
assert affine_run((True,), Fraction(-1)) == -1
assert affine_run((True, False), Fraction(1)) == 1
assert affine_run((False, True), Fraction(2)) == 2
assert affine_run((True, False, False), Fraction(1, 5)) == Fraction(1, 5)
assert euler(()) == 0
# Zero is finitary and has positive period one, so the strong cycle
# exclusion must range only over positive finitary programs.
zero_period_checks = 0
assert orbit(0, 1) == 0 and 0 not in (1, 2)
zero_period_checks += 1

word_count = candidate_count = projection_count = 0
periodic_count = periodic_level_count = periodic_projection_count = 0
integer_fixed_count = positive_nat_cycle_count = 0
for k in range(MAX_WORD_K + 1):
    for bits in words(k):
        word_count += 1
        S, C = counts(bits)
        modulus = 2**k
        e = euler(bits)
        assert (3**S * e + C) % modulus == 0
        assert ((2**k - 3**S) * e - C) % modulus == 0
        matches = []
        for x in range(modulus):
            candidate_count += 1
            if parity_prefix(x, k) == bits:
                matches.append(x)
        assert matches == [e], (k, bits, matches, e)
        for l in range(k + 1):
            projection_count += 1
            assert e % 2**l == euler(bits[:l])
        if k == 0:
            assert (S, C, e) == (0, 0, 0)
            continue
        lam = 2**k - 3**S
        assert lam % 2 == 1 and lam != 0
        z = Fraction(C, lam)
        assert affine_run(bits, z) == z
        divisible = C % lam == 0
        assert (z.denominator == 1) == divisible
        if divisible:
            integer_fixed_count += 1
            zi = z.numerator
            actual = zi
            for bit in bits:
                assert (actual % 2 == 1) == bit
                actual = step(actual)
            assert actual == zi
            assert (zi > 0) == (lam > 0 and S > 0)
            if zi > 0:
                positive_nat_cycle_count += 1
        residues = []
        for L in range(MAX_LEVEL + 1):
            periodic_level_count += 1
            r = periodic_residue(bits, L)
            residues.append(r)
            assert (lam * r - C) % 2**L == 0
            if L == 0:
                assert r == 0
        for L in range(MAX_LEVEL + 1):
            for M in range(L, MAX_LEVEL + 1):
                periodic_projection_count += 1
                assert residues[M] % 2**L == residues[L]
        periodic_count += 1

# Actual accelerated-prefix identity on small natural starts.
orbit_identity_count = 0
for n in range(65):
    for k in range(MAX_WORD_K + 1):
        bits = parity_prefix(n, k)
        S, C = counts(bits)
        assert 2**k * orbit(n, k) == 3**S * n + C
        assert euler(bits) == n % 2**k
        orbit_identity_count += 1

# Ordinary binary digits: the representative at level j+1 is read at index j.
binary_bit_count = 0
for n in range(65):
    for j in range(13):
        residue_val = n % 2**(j + 1)
        assert ((residue_val >> j) & 1) == ((n >> j) & 1)
        binary_bit_count += 1
assert ((1 % 2) & 1) == 1  # accelerated parity of 1 at time two
assert ((1 >> 2) & 1) == 0  # its binary digit at index two

# S=0 and S=1, including both and only the positive S=1 witnesses.
s0_count = s1_count = 0
positive_s1 = []
for k in range(MAX_EDGE_K + 1):
    bits = (False,) * k
    S, C = counts(bits)
    assert (S, C) == (0, 0)
    s0_count += 1
    if k == 0:
        continue
    lam = 2**k - 1
    assert affine_run(bits, Fraction(0)) == 0
    for L in range(MAX_LEVEL + 1):
        assert periodic_residue(bits, L) == 0
    for i in range(k):
        bits1 = tuple(j == i for j in range(k))
        S1, C1 = counts(bits1)
        assert (S1, C1) == (1, 2**i)
        lam1 = 2**k - 3
        z = Fraction(C1, lam1)
        assert affine_run(bits1, z) == z
        divisible = C1 % lam1 == 0
        if k == 1:
            assert z == -1 and divisible
        elif k == 2:
            assert z == 2**i and divisible
            positive_s1.append((z.numerator, k, i))
        else:
            # Exact reason, not only a finite observation: lam1 is odd and >=5,
            # while every divisor of C1=2^i is a power of two.
            assert lam1 >= 5 and lam1 % 2 == 1 and not divisible
        s1_count += 1
assert positive_s1 == [(1, 2, 0), (2, 2, 1)]
assert [n for n, _, _ in positive_s1 if n % 2 == 1] == [1]

# The degenerate ring ZMod 1 has one residue and all tested formulas trivialize.
zmod1_count = 0
for k in range(MAX_WORD_K + 1):
    for bits in words(k):
        if k == 0:
            assert euler(bits) == 0
            zmod1_count += 1
for k in range(1, MAX_WORD_K + 1):
    for bits in words(k):
        assert periodic_residue(bits, 0) == 0
        zmod1_count += 1

summary = {
    "status": "PASS",
    "words_exhaustive_through_length": MAX_WORD_K,
    "residue_levels_through": MAX_LEVEL,
    "edge_cases_S0_S1_through_period": MAX_EDGE_K,
    "words": word_count,
    "prefix_candidate_checks": candidate_count,
    "euler_projection_checks": projection_count,
    "periodic_words": periodic_count,
    "periodic_level_checks": periodic_level_count,
    "periodic_projection_checks": periodic_projection_count,
    "integer_affine_fixed_words": integer_fixed_count,
    "positive_natural_cycle_words": positive_nat_cycle_count,
    "actual_orbit_identity_checks": orbit_identity_count,
    "ordinary_binary_bit_checks": binary_bit_count,
    "S0_cases": s0_count,
    "S1_cases": s1_count,
    "positive_S1_witnesses": positive_s1,
    "zero_period_checks": zero_period_checks,
    "ZMod1_checks": zmod1_count,
}
(LEVEL / "checks" / "finite-tests-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
for key, value in summary.items():
    print(f"{key}: {value}")
print("PASS: all independent exhaustive finite checks")
