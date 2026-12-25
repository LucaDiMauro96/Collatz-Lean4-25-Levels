#!/usr/bin/env python3
"""Exact integer audit of AffineCorrection.lean; no floating point or Lean."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def tsub(a: int, b: int) -> int:
    """Lean Nat subtraction."""
    return max(a - b, 0)


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def trajectory(n: int, k: int) -> list[int]:
    xs = [n]
    for _ in range(k):
        xs.append(step(xs[-1]))
    return xs


def counts_and_correction(xs: list[int]) -> tuple[list[int], int, int]:
    counts = [0]
    c = 0
    for i, x in enumerate(xs[:-1]):
        if x % 2:
            c = 3 * c + 2**i
            counts.append(counts[-1] + 1)
        else:
            counts.append(counts[-1])
    return counts, counts[-1], c


def expanded_correction(xs: list[int], counts: list[int], s: int) -> int:
    return sum(
        3 ** tsub(s, counts[i + 1]) * 2**i
        for i, x in enumerate(xs[:-1])
        if x % 2
    )


def odd_suffix(xs: list[int]) -> bool:
    """No even input occurs after an odd input (time zero excluded)."""
    seen_odd = False
    for x in xs[:-1]:
        if x % 2:
            seen_odd = True
        elif seen_odd:
            return False
    return True


def audit_case(n: int, k: int) -> dict[str, int | bool]:
    xs = trajectory(n, k)
    counts, s, c = counts_and_correction(xs)
    expanded = expanded_correction(xs, counts, s)
    assert c == expanded, (n, k, c, expanded)
    assert (2**k) * xs[-1] == (3**s) * n + c, (n, k)
    assert (c > 0) == (s > 0), (n, k)
    assert s <= k

    scaled_left = 2**s * (c + 2**k)
    scaled_right = 3**s * 2**k
    assert scaled_left <= scaled_right, (n, k)
    assert c + 2**k <= 3**s * 2 ** tsub(k, s), (n, k)
    rhs = tsub(3**s, 2**s) * 2 ** tsub(k, s)
    assert c <= rhs, (n, k, c, rhs)

    suffix = odd_suffix(xs)
    scaled_equality = scaled_left == scaled_right
    direct_equality = c == rhs
    assert scaled_equality == direct_equality, (n, k)
    if suffix:
        assert scaled_equality and direct_equality, (n, k)
    # This stronger converse is not required by the Lean component, but is
    # checked here as an adversarial test of the induction and edge cases.
    assert scaled_equality == suffix, (n, k, scaled_equality, suffix)
    return {
        "n": n,
        "k": k,
        "s": s,
        "c": c,
        "rhs": rhs,
        "suffix": suffix,
        "equality": direct_equality,
    }


def audit_word(bits: list[int]) -> bool:
    """Audit an abstract parity word, independently of realizing it by an n."""
    k = len(bits)
    counts = [0]
    c = 0
    for i, bit in enumerate(bits):
        counts.append(counts[-1] + bit)
        if bit:
            c = 3 * c + 2**i
    s = counts[-1]
    expanded = sum(
        3 ** tsub(s, counts[i + 1]) * 2**i
        for i, bit in enumerate(bits)
        if bit
    )
    assert c == expanded
    rhs = tsub(3**s, 2**s) * 2 ** tsub(k, s)
    assert c <= rhs
    assert 2**s * (c + 2**k) <= 3**s * 2**k
    suffix = not any(bit == 0 and any(bits[:i]) for i, bit in enumerate(bits))
    equality = c == rhs
    assert equality == (2**s * (c + 2**k) == 3**s * 2**k)
    assert equality == suffix, (bits, c, rhs, suffix)
    return equality


def main() -> None:
    cases = 0
    equalities = 0
    nontrivial_equalities = 0
    max_ratio = (0, 1, 0, 0)  # numerator, denominator, n, k; C/RHS only if RHS>0
    edge_rows: list[dict[str, int | bool]] = []

    for n in range(0, 65):
        for k in range(0, 33):
            row = audit_case(n, k)
            cases += 1
            equalities += int(bool(row["equality"]))
            nontrivial_equalities += int(bool(row["equality"] and row["s"]))
            rhs = int(row["rhs"])
            if rhs and int(row["c"]) * max_ratio[1] > max_ratio[0] * rhs:
                max_ratio = (int(row["c"]), rhs, n, k)
            if (n, k) in {(0, 0), (0, 1), (0, 32), (1, 0), (1, 1), (3, 2), (8, 3)}:
                edge_rows.append(row)

    word_cases = 0
    word_equalities = 0
    for k in range(13):
        for mask in range(1 << k):
            bits = [(mask >> i) & 1 for i in range(k)]
            word_equalities += int(audit_word(bits))
            word_cases += 1
    assert word_cases == 8191
    assert word_equalities == 91  # each length k has k+1 odd-suffix words

    extremal = []
    for n, max_k in [(27, 70), (703, 100), (6171, 100)]:
        for k in range(max_k + 1):
            row = audit_case(n, k)
            cases += 1
            equalities += int(bool(row["equality"]))
            nontrivial_equalities += int(bool(row["equality"] and row["s"]))
            rhs = int(row["rhs"])
            if rhs and int(row["c"]) * max_ratio[1] > max_ratio[0] * rhs:
                max_ratio = (int(row["c"]), rhs, n, k)
        xs = trajectory(n, max_k)
        counts, s, c = counts_and_correction(xs)
        rhs = tsub(3**s, 2**s) * 2 ** tsub(max_k, s)
        extremal.append({
            "n": n,
            "k": max_k,
            "orbit_end": xs[-1],
            "S": s,
            "C_decimal": str(c),
            "bound_decimal": str(rhs),
            "identity_remainder": 2**max_k * xs[-1] - 3**s * n - c,
            "bound_slack_decimal": str(rhs - c),
        })

    # Concrete equality and strictness witnesses.
    n3 = audit_case(3, 2)       # odd, odd: C = (9-4) = 5
    assert n3["c"] == n3["rhs"] == 5 and n3["equality"]
    # The actual prefix 12 -> 6 -> 3 -> 5 -> 8 has odd suffix (times 2,3),
    # so use 3 -> 5 -> 8 -> 4 for an odd followed by an even instead.
    strict = audit_case(3, 3)
    assert strict["c"] < strict["rhs"] and not strict["equality"]

    source = (HERE / "AffineCorrection.lean").read_bytes()
    summary = {
        "cases": cases,
        "scaled_and_direct_equalities": equalities,
        "equalities_with_an_odd_step": nontrivial_equalities,
        "abstract_word_cases": word_cases,
        "abstract_word_equalities": word_equalities,
        "abstract_word_strict_cases": word_cases - word_equalities,
        "max_C_over_RHS_when_RHS_positive": {
            "C": str(max_ratio[0]),
            "RHS": str(max_ratio[1]),
            "n": max_ratio[2],
            "k": max_ratio[3],
        },
        "selected_edges": edge_rows,
        "equality_witness_n3_k2": n3,
        "strict_witness_n3_k3": strict,
        "extremal_prefixes": extremal,
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "checks": [
            "recursive C equals zero-based odd-step sum",
            "2^k*orbit = 3^S*n+C",
            "C>0 iff S>0",
            "S<=k",
            "scaled bound",
            "C+2^k bound",
            "requested truncated-Nat bound",
            "equality exactly for odd suffix in audited finite cases",
        ],
        "lean_run": False,
        "resource_claim": "No Lean process was run; no Lean RSS claim is made.",
    }
    out = HERE / "audit_affine_summary.json"
    out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
