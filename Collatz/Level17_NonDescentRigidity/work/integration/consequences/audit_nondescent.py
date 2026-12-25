#!/usr/bin/env python3
"""Exact audits for direction C. This script never invokes Lean or Lake."""

from __future__ import annotations

import hashlib
import json
import resource
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def trajectory(n: int, k: int) -> tuple[list[int], int, int]:
    """Return x[0..k], odd-input count, and the recursive natural correction."""
    xs = [n]
    odds = 0
    correction = 0
    for i in range(k):
        x = xs[-1]
        if x % 2:
            odds += 1
            correction = 3 * correction + 2**i
        xs.append(step(x))
    return xs, odds, correction


def qdiv(a: int, b: int) -> Fraction:
    """Lean's field division convention, including division by zero."""
    return Fraction(0) if b == 0 else Fraction(a, b)


def nat_ratio(p: int, q: int, n: int, c: int) -> int:
    return q * (1 + c // (q * n)) if q * n else q


def rat_ratio(p: int, q: int, n: int, c: int) -> Fraction:
    del p
    return q * (1 + qdiv(c, q * n))


def audit_generic() -> int:
    checked = 0
    for p in range(9):
        for q in range(9):
            for n in range(9):
                for x in range(9):
                    rhs = q * n
                    # The correction is nonnegative and at most p*x in this audit.
                    c = p * x - rhs
                    if not 0 <= c <= 81:
                        continue
                    assert p * x == q * n + c
                    if n <= x:
                        lower = p * n <= q * n + c
                        assert lower
                        assert max(p - q, 0) * n <= c
                        assert (p - q) * n <= c  # exact integer subtraction
                        if n > 0:
                            assert (p <= q + c // n) == lower
                    if 2 * q <= p and c < q * n:
                        assert x < n
                    if p > 0:
                        assert ((p * n < q * n + c) == (n < x))
                        assert ((p * n == q * n + c) == (x == n))
                    if n > 0 and q > 0:
                        assert (p <= rat_ratio(p, q, n, c)) == (p * n <= q * n + c)
                        assert (p < rat_ratio(p, q, n, c)) == (p * n < q * n + c)
                        if p > 0:
                            assert (p <= rat_ratio(p, q, n, c)) == (n <= x)
                            assert (p < rat_ratio(p, q, n, c)) == (n < x)
                            assert (p == rat_ratio(p, q, n, c)) == (x == n)
                    checked += 1
    # Exercise the natural division equivalence independently of an affine identity.
    for p in range(13):
        for q in range(13):
            for n in range(1, 13):
                for c in range(40):
                    assert (p <= q + c // n) == (p * n <= q * n + c)
    return checked


def audit_trajectories() -> tuple[int, int, int]:
    checked = 0
    nondescent_prefixes = 0
    criterion_prefixes = 0
    for n in range(65):
        for k in range(25):
            xs, odds, correction = trajectory(n, k)
            x = xs[k]
            p = 2**k
            q = 3**odds
            c = correction
            assert p * x == q * n + c
            hnd = all(n <= xs[j] for j in range(1, k + 1))
            if hnd:
                nondescent_prefixes += 1
                lower = p * n <= q * n + c
                assert lower
                assert max(p - q, 0) * n <= c
                assert (p - q) * n <= c
                if n > 0:
                    assert p <= q + c // n
                    assert (p <= q + c // n) == lower
                    assert p <= rat_ratio(p, q, n, c)
                    assert (p < rat_ratio(p, q, n, c)) == (n < x)
                    assert (p == rat_ratio(p, q, n, c)) == (x == n)
            if 2 * q <= p and c < q * n:
                criterion_prefixes += 1
                assert k > 0 and x < n
            checked += 1
    return checked, nondescent_prefixes, criterion_prefixes


def edge_cases() -> dict[str, dict[str, int | str | bool]]:
    result: dict[str, dict[str, int | str | bool]] = {}

    xs, s, c = trajectory(3, 0)
    assert xs == [3] and s == 0 and c == 0
    assert all(3 <= xs[j] for j in range(1, 1))  # vacuous non-descent
    assert rat_ratio(1, 1, 3, 0) == 1
    assert not 1 < rat_ratio(1, 1, 3, 0)
    result["n3_k0_strict_counterexample"] = {
        "n": 3, "k": 0, "x": xs[0], "S": s, "C": c,
        "rational_ratio": "1", "strict": False, "nonstrict": True,
    }

    xs, s, c = trajectory(1, 2)
    assert xs == [1, 2, 1] and s == 1 and c == 1
    assert all(1 <= xs[j] for j in range(1, 3))
    assert 4 * xs[2] == 3 * 1 + c
    assert rat_ratio(4, 3, 1, c) == 4
    assert not 4 < rat_ratio(4, 3, 1, c)
    assert nat_ratio(4, 3, 1, c) == 3
    assert not 4 <= nat_ratio(4, 3, 1, c)
    for j in range(21):
        extended, _, _ = trajectory(1, j + 2)
        base, _, _ = trajectory(1, j)
        assert extended[j + 2] == base[j]
    result["n1_k2_cycle_counterexample"] = {
        "n": 1, "k": 2, "x": xs[2], "S": s, "C": c,
        "rational_ratio": "4", "strict": False, "nonstrict": True,
        "nat_requested_shape_rhs": 3, "nat_requested_shape_nonstrict": False,
        "periodic_shift_checked_through_j": 20,
    }

    xs, s, c = trajectory(0, 1)
    assert xs == [0, 0] and s == 0 and c == 0
    assert rat_ratio(2, 1, 0, 0) == 1  # zero division is zero in Lean
    assert not 2 <= rat_ratio(2, 1, 0, 0)
    result["n0_k1_ratio_denominator_counterexample"] = {
        "n": 0, "k": 1, "x": 0, "S": s, "C": c,
        "rational_ratio": "1 (using c/0=0)", "nonstrict": False,
    }

    xs, s, c = trajectory(3, 1)
    assert xs == [3, 5] and s == 1 and c == 1
    assert 2 < rat_ratio(2, 3, 3, c)
    result["n3_k1_strict_growth_example"] = {
        "n": 3, "k": 1, "x": 5, "S": s, "C": c,
        "rational_ratio": "10/3", "strict": True,
    }
    return result


def source_audit() -> dict[str, object]:
    source = (ROOT / "NonDescentCore.lean").read_text(encoding="utf-8")
    forbidden = ["sorry", "admit", "native_decide", "opaque", "unsafe", "partial"]
    return {
        "path": "NonDescentCore.lean",
        "sha256": hashlib.sha256(source.encode()).hexdigest(),
        "imports": [line for line in source.splitlines() if line.startswith("import ")],
        "warningAsError": "set_option warningAsError true" in source,
        "forbidden_tokens_present": [word for word in forbidden if word in source],
        "theorem_declarations": sum(line.startswith("theorem ") for line in source.splitlines()),
        "compiled": False,
        "note": "Static audit only; swarm instructions prohibit invoking Lean/Lake.",
    }


def fragment_audit() -> dict[str, object]:
    source = (ROOT / "Consequences.inc.lean").read_text(encoding="utf-8")
    forbidden = ["sorry", "admit", "native_decide", "opaque", "unsafe", "partial"]
    assert "import " not in source and "set_option" not in source
    assert source.count("namespace CollatzNonDescentRigidity") == 1
    assert source.count("end CollatzNonDescentRigidity") == 1
    assert source.count("(") == source.count(")")
    assert source.count("{") == source.count("}")
    assert source.count("[") == source.count("]")
    return {
        "path": "Consequences.inc.lean",
        "sha256": hashlib.sha256(source.encode()).hexdigest(),
        "header_free": True,
        "namespace_balanced": True,
        "delimiters_balanced": True,
        "forbidden_tokens_present": [word for word in forbidden if word in source],
        "def_declarations": sum(line.startswith("def ") for line in source.splitlines()),
        "theorem_declarations": sum(line.startswith("theorem ") for line in source.splitlines()),
        "depends_on_direction_A": [
            "acceleratedStep", "acceleratedOrbit", "cycleOdds", "cycleCorrection",
            "two_pow_mul_orbit_eq_three_pow_mul_add_correction",
        ],
        "compiled": False,
    }


def main() -> None:
    generic = audit_generic()
    trajectories, prefixes, criteria = audit_trajectories()
    edges = edge_cases()
    summary = {
        "generic_affine_tuples_checked": generic,
        "natural_division_extra_tuples_checked": 13 * 13 * 12 * 40,
        "trajectory_prefixes_checked": trajectories,
        "nondescent_prefixes_checked": prefixes,
        "criterion_prefixes_checked": criteria,
        "edge_cases": edges,
        "source_audit": source_audit(),
        "fragment_audit": fragment_audit(),
        "open_literal_subclaim": (
            "For every n>=3 and k>=1, non-descent plus the affine identity implies "
            "the strict rational correction-ratio inequality. This would exclude "
            "nontrivial positive accelerated-Collatz cycles and is not proved here."
        ),
    }
    out = ROOT / "nondescent_audit.json"
    out.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    script_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    data_hash = hashlib.sha256(out.read_bytes()).hexdigest()
    print("PASS: all exact arithmetic assertions")
    print(f"generic affine tuples: {generic}")
    print(f"trajectory prefixes: {trajectories}")
    print(f"non-descent prefixes: {prefixes}")
    print(f"criterion prefixes: {criteria}")
    for name in edges:
        print(f"edge case verified: {name}")
    print(f"script sha256: {script_hash}")
    print(f"json sha256: {data_hash}")
    print(f"python maxrss KiB: {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}")
    print("Lean/Lake invoked: no; Lean RSS and warnings: not measured")


if __name__ == "__main__":
    main()
