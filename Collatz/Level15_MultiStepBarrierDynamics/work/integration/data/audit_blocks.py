#!/usr/bin/env python3
"""Independent exact-integer replay of the Level 15 block-dynamics component.

This script deliberately implements Nat subtraction as max(a-b, 0) and does
not import or evaluate any Lean artifact.  It proves nothing about Collatz
convergence or about a uniform potential bound.
"""

from __future__ import annotations

import csv
import json
from pathlib import Path

OUT = Path(__file__).resolve().parent
EXPECTED = {
    (1, 1): 1, (1, 2): 3, (1, 3): 3, (1, 4): 11,
    (2, 1): 1, (2, 2): 1, (2, 3): 1, (2, 4): 9,
    (3, 1): 1, (3, 2): 3, (3, 3): 3, (3, 4): 3,
    (4, 1): 1, (4, 2): 1, (4, 3): 1, (4, 4): 1,
}
DROP = {
    (1, 1): 3, (1, 2): 3, (1, 3): 3, (1, 4): 11,
    (2, 1): 7, (2, 2): 5, (2, 3): 1, (2, 4): 9,
    (3, 1): 19, (3, 2): 3, (3, 3): 3, (3, 4): 3,
    (4, 1): 19, (4, 2): 13, (4, 3): 41, (4, 4): 1,
}
ZERO = {
    (1, 1): 1, (1, 2): 199, (1, 3): 1827, (1, 4): 58251,
    (2, 1): 3, (2, 2): 1, (2, 3): 33, (2, 4): 777,
    (3, 1): 3, (3, 2): 7, (3, 3): 131, (3, 4): 259,
    (4, 1): 23, (4, 2): 41, (4, 3): 25, (4, 4): 17,
}
GROWTH = {
    (1, 1): 25, (1, 2): 227, (1, 3): 6371, (1, 4): 116507,
    (2, 1): 1, (2, 2): 33, (2, 3): 97, (2, 4): 4873,
    (3, 1): 1, (3, 2): 63, (3, 3): 259, (3, 4): 771,
    (4, 1): 1, (4, 2): 1, (4, 3): 1, (4, 4): 65,
}


def tsub(a: int, b: int) -> int:
    return max(a - b, 0)


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def potential(n: int) -> int:
    return n.bit_length() + n.bit_count() + (n ^ (n >> 1)).bit_count()


def potential_change(r: int, e: int, m: int) -> int:
    start = tsub(2**r * m, 1)
    return potential(orbit(start, r + e)) - potential(start)


def potential_formula(r: int, e: int, m: int) -> int:
    n = tsub(3**r * m, 1)
    q = n // 2**e
    return potential(n) - potential(tsub(m, 1)) - (2 * r + e + 1 + q % 2)


def main() -> None:
    odd_run_checks = 0
    odd_run_mismatches: list[tuple[int, int]] = []
    for r in range(9):
        for m in range(65):
            start = tsub(2**r * m, 1)
            end = tsub(3**r * m, 1)
            odd_run_checks += 1
            if orbit(start, r) != end:
                odd_run_mismatches.append((r, m))

    composite_checks = 0
    composite_mismatches: list[tuple[int, int, int]] = []
    for r in range(7):
        for e in range(7):
            for m in range(41):
                n = tsub(3**r * m, 1)
                if n % 2**e == 0:
                    composite_checks += 1
                    expected = n // 2**e
                    if orbit(tsub(2**r * m, 1), r + e) != expected:
                        composite_mismatches.append((r, e, m))

    rows: list[dict[str, int]] = []
    classification_checks = 0
    classification_mismatches: list[tuple[int, int, int]] = []
    signed_mismatches: list[tuple[int, int, int]] = []
    potential_checks = 0
    potential_mismatches: list[tuple[int, int, int]] = []
    potential_sign_mismatches: list[tuple[int, int, int]] = []
    witness_rows: list[dict[str, int]] = []
    for r in range(1, 5):
        for e in range(1, 5):
            modulus = 2**e
            # A positive representative is required at residue zero.  All
            # actual table residues are nonzero, so scanning 1..M-1 suffices;
            # the residue-zero case is separately checked below for m=M.
            residues = [
                a for a in range(1, modulus)
                if tsub(3**r * a, 1) % modulus == 0
            ]
            assert tsub(3**r * modulus, 1) % modulus != 0
            assert len(residues) == 1, (r, e, residues)
            residue = residues[0]
            assert residue == EXPECTED[r, e]
            start = tsub(2**r * residue, 1)
            odd_end = tsub(3**r * residue, 1)
            even_end = odd_end // modulus
            actual_end = orbit(start, r + e)
            assert actual_end == even_end
            scaled_delta = modulus * (even_end - start)
            closed_delta = (3**r - 2**(e + r)) * residue + modulus - 1
            assert scaled_delta == closed_delta
            rows.append({
                "r": r, "e": e, "modulus": modulus, "residue": residue,
                "start": start, "odd_end": odd_end, "even_end": even_end,
                "steps": r + e, "signed_delta": even_end - start,
                "scaled_signed_delta": scaled_delta,
                "closed_scaled_delta": closed_delta,
            })
            for m in range(1, 4097):
                n = tsub(3**r * m, 1)
                divisible = n % modulus == 0
                has_residue = m % modulus == residue
                classification_checks += 1
                if divisible != has_residue:
                    classification_mismatches.append((r, e, m))
                if divisible:
                    q = n // modulus
                    if orbit(tsub(2**r * m, 1), r + e) != q:
                        classification_mismatches.append((r, e, m))
                    lhs = modulus * (q - tsub(2**r * m, 1))
                    rhs = (3**r - 2**(e + r)) * m + modulus - 1
                    if lhs != rhs:
                        signed_mismatches.append((r, e, m))
                    if m % 2 == 1:
                        potential_checks += 1
                        change = potential_change(r, e, m)
                        formula = potential_formula(r, e, m)
                        if change != formula:
                            potential_mismatches.append((r, e, m))
                        start_potential = potential(tsub(2**r * m, 1))
                        threshold = potential(n) - potential(tsub(m, 1))
                        correction = 2 * r + e + 1 + q % 2
                        sign_ok = (
                            (change > 0) == (threshold > correction) and
                            (change == 0) == (threshold == correction) and
                            (change < 0) == (threshold < correction)
                        )
                        if not sign_ok:
                            potential_sign_mismatches.append((r, e, m))

            # Replay all three formal witness classes for this residue.
            witness_values: dict[str, int] = {"r": r, "e": e, "residue": residue}
            for label, table in (("drop", DROP), ("zero", ZERO), ("growth", GROWTH)):
                m = table[r, e]
                change = potential_change(r, e, m)
                assert m % 2 == 1 and m % modulus == residue
                assert change == potential_formula(r, e, m)
                assert (change < 0 if label == "drop" else
                        change == 0 if label == "zero" else change > 0)
                witness_values[f"{label}_m"] = m
                witness_values[f"{label}_change"] = change
                witness_values[f"{label}_start_P"] = potential(tsub(2**r * m, 1))
                witness_values[f"{label}_end_P"] = potential(
                    orbit(tsub(2**r * m, 1), r + e)
                )
            witness_rows.append(witness_values)

    zero_counterexample = {
        "divisibility_side": tsub(3 * 0, 1) % 16 == 0,
        "residue_side": 0 % 16 == EXPECTED[1, 4],
    }
    assert zero_counterexample == {
        "divisibility_side": True, "residue_side": False
    }
    zero_potential_counterexample = {
        "change": potential_change(1, 1, 0),
        "formula": potential_formula(1, 1, 0),
    }
    assert zero_potential_counterexample == {"change": 0, "formula": -4}

    with (OUT / "small_block_table.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    with (OUT / "small_block_potential_witnesses.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(witness_rows[0]))
        writer.writeheader()
        writer.writerows(witness_rows)

    summary = {
        "status": "PASS" if not (
            odd_run_mismatches or composite_mismatches or
            classification_mismatches or signed_mismatches or
            potential_mismatches or potential_sign_mismatches
        ) else "FAIL",
        "odd_run": {
            "range": "0<=r<=8, 0<=m<=64",
            "checks": odd_run_checks,
            "mismatches": odd_run_mismatches,
            "note": "Includes even m and m=0; Odd m is unnecessary.",
        },
        "composite_orbit": {
            "range": "0<=r,e<=6, 0<=m<=40, exactly divisible cases",
            "checks": composite_checks,
            "mismatches": composite_mismatches,
        },
        "small_blocks": {
            "range": "1<=r,e<=4, 1<=m<=4096",
            "checks": classification_checks,
            "classification_mismatches": classification_mismatches,
            "signed_identity_mismatches": signed_mismatches,
            "table_rows": len(rows),
        },
        "small_block_potential": {
            "range": "1<=r,e<=4, odd 1<=m<=4096 satisfying divisibility",
            "formula_checks": potential_checks,
            "formula_mismatches": potential_mismatches,
            "sign_mismatches": potential_sign_mismatches,
            "witness_rows": len(witness_rows),
            "witness_signs_per_row": ["drop", "zero", "growth"],
            "conclusion": "Every valid divisibility residue admits all three signs.",
        },
        "zero_multiplier_counterexample": zero_counterexample,
        "zero_potential_counterexample": zero_potential_counterexample,
        "scope": "Exact finite numerical audit only; no drift or convergence claim.",
    }
    (OUT / "audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    if summary["status"] != "PASS":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
