#!/usr/bin/env python3
"""Independent exact-integer audit for Level 16 direction G.

This does not enumerate earliest potential drops. It cross-checks primitive bit
functions, the sixteen Level15 growth blocks and their complete short orbits,
and exact small-step identities. All numerical findings are external evidence,
not Lean proofs.
"""
from __future__ import annotations

import csv
import hashlib
import json
import platform
import resource
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEVEL15 = ROOT / "Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean"
OUT = HERE / "data"
LIMIT = 1 << 16

# Transcribed from the displayed equations at lines 1206--1223 of LEVEL15.
GROWTH = {
    (1, 1): 25, (1, 2): 227, (1, 3): 6371, (1, 4): 116507,
    (2, 1): 1, (2, 2): 33, (2, 3): 97, (2, 4): 4873,
    (3, 1): 1, (3, 2): 63, (3, 3): 259, (3, 4): 771,
    (4, 1): 1, (4, 2): 1, (4, 3): 1, (4, 4): 65,
}
RESIDUE = {
    (1, 1): 1, (1, 2): 3, (1, 3): 3, (1, 4): 11,
    (2, 1): 1, (2, 2): 1, (2, 3): 1, (2, 4): 9,
    (3, 1): 1, (3, 2): 3, (3, 3): 3, (3, 4): 3,
    (4, 1): 1, (4, 2): 1, (4, 3): 1, (4, 4): 1,
}
NAMED_STEPS = [35, 67, 71, 131, 135, 143]


def bits_le(n: int) -> list[int]:
    """Canonical little-endian bits, independently using repeated divmod."""
    assert n >= 0
    ans = []
    while n:
        n, b = divmod(n, 2)
        ans.append(b)
    return ans


def metrics_a(n: int) -> dict[str, int]:
    """Direct implementation of the canonical XOR/shift definitions."""
    size = n.bit_length()
    pop = n.bit_count()
    islands = (n ^ (n >> 1)).bit_count()
    return {
        "size": size, "popCount": pop, "zeroBits": size - pop,
        "bitIslands": islands, "barrierPotential": size + pop + islands,
        "regPotential3": 3 * size + 2 * pop + islands,
    }


def metrics_b(n: int) -> dict[str, int]:
    """Independent implementation: adjacent changes in canonical bits plus 0."""
    bits = bits_le(n)
    size = len(bits)
    pop = sum(bits)
    islands = sum(
        bits[i] != (bits[i + 1] if i + 1 < size else 0)
        for i in range(size)
    )
    return {
        "size": size, "popCount": pop, "zeroBits": size - pop,
        "bitIslands": islands, "barrierPotential": size + pop + islands,
        "regPotential3": 3 * size + 2 * pop + islands,
    }


def reg_a(w: int, n: int) -> int:
    return w * n.bit_length() + 2 * n.bit_count() + (n ^ (n >> 1)).bit_count()


def reg_b(w: int, n: int) -> int:
    bits = bits_le(n)
    transitions = sum(
        bits[i] != (bits[i + 1] if i + 1 < len(bits) else 0)
        for i in range(len(bits))
    )
    return w * len(bits) + 2 * sum(bits) + transitions


def step_a(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def step_b(n: int) -> int:
    # Quotient/remainder formulation, with the odd standard step followed by /2.
    q, r = divmod(n, 2)
    if r == 0:
        return q
    standard_odd = 3 * (2 * q + 1) + 1
    qq, rr = divmod(standard_odd, 2)
    assert rr == 0
    return qq


def lowest_internal_00(n: int) -> int | None:
    """Least p<size with (n/2^p)%4=0; p=size-1 is impossible for n>0."""
    bits = bits_le(n)
    for p in range(max(0, len(bits) - 1)):
        if bits[p] == 0 and bits[p + 1] == 0:
            return p
    return None


def prefix_data(n: int) -> dict[str, int | None]:
    """Two explicit, different meanings of 'prefix above the first 00'."""
    p = lowest_internal_00(n)
    if p is None:
        low_len = low_value = None
    else:
        # Keep the canonical bits strictly above positions p and p+1.
        low_len = max(0, n.bit_length() - (p + 2))
        low_value = n >> (p + 2)
    s = bin(n)[2:] if n else ""
    idx = s.find("00")
    if idx < 0:
        left_len = left_value = None
    else:
        # In the MSB-first canonical word, retain s[:idx], before its first 00.
        left_len = idx
        left_value = int(s[:idx], 2) if idx else 0
    return {
        "lowestInternal00": p,
        "aboveLowest00_length": low_len,
        "aboveLowest00_value": low_value,
        "aboveLowest00OrWhole_length": low_len if low_len is not None else n.bit_length(),
        "aboveLowest00OrWhole_value": low_value if low_value is not None else n,
        "leftmost00_index": idx if idx >= 0 else None,
        "beforeLeftmost00_length": left_len,
        "beforeLeftmost00_value": left_value,
        "beforeLeftmost00OrWhole_length": left_len if left_len is not None else n.bit_length(),
        "beforeLeftmost00OrWhole_value": left_value if left_value is not None else n,
    }


def write_csv(path: Path, rows: list[dict], fieldnames: list[str] | None = None) -> None:
    if not rows:
        raise ValueError(f"no rows for {path}")
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames or list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def primitive_range_audit() -> dict:
    started = time.perf_counter()
    checked_even = 0
    for n in range(LIMIT):
        a, b = metrics_a(n), metrics_b(n)
        assert a == b, (n, a, b)
        assert a["bitIslands"] <= 2 * a["popCount"]
        if n >= 1:
            assert a["bitIslands"] <= 2 * a["zeroBits"] + 2, n
        if a["zeroBits"] >= a["bitIslands"] + 1:
            assert lowest_internal_00(n) is not None, n
        if n >= 2 and n % 2 == 0:
            q = n // 2
            assert q != 0
            for w in (0, 1, 3, 7):
                assert reg_a(w, n) == reg_b(w, n)
                assert reg_a(w, q) + w + q % 2 == reg_a(w, n), (w, n)
            checked_even += 1
    return {
        "range": "0 <= n < 65536",
        "rows": LIMIT,
        "implementations": "A: bit_length/bit_count/XOR; B: repeated-divmod bits/adjacent changes",
        "cross_checked_metrics": ["size", "popCount", "zeroBits", "bitIslands", "barrierPotential", "regPotential3"],
        "structural_inequalities_numerically_checked": True,
        "internal_00_implication_numerically_checked": True,
        "even_recurrence": "reg w (n/2) + w + (n/2)%2 = reg w n",
        "even_recurrence_w": [0, 1, 3, 7],
        "even_nonzero_quotient_rows": checked_even,
        "elapsed_seconds": time.perf_counter() - started,
    }


def block_audits() -> tuple[list[dict], list[dict], dict]:
    endpoint_rows = []
    orbit_rows = []
    violations = []
    max_steps = 0
    for (r, e), m in sorted(GROWTH.items()):
        n = (1 << r) * m - 1
        numerator = 3 ** r * m - 1
        divisor = 1 << e
        assert m % 2 == 1 and m > 0
        assert numerator % divisor == 0
        assert m % divisor == RESIDUE[r, e]
        q = numerator // divisor
        current = n
        trajectory = [current]
        for k in range(1, r + e + 1):
            nxt_a, nxt_b = step_a(current), step_b(current)
            assert nxt_a == nxt_b
            ma, mb = metrics_a(current), metrics_b(current)
            na, nb = metrics_a(nxt_a), metrics_b(nxt_a)
            assert ma == mb and na == nb
            di = na["bitIslands"] - ma["bitIslands"]
            dz = na["zeroBits"] - ma["zeroBits"]
            row = {
                "r": r, "e": e, "m": m, "k": k - 1,
                "n": current, "next": nxt_a,
                **{f"n_{key}": value for key, value in ma.items()},
                **{f"next_{key}": value for key, value in na.items()},
                "deltaBitIslands": di, "deltaZeroBits": dz,
                "deltaBarrierPotential": na["barrierPotential"] - ma["barrierPotential"],
                "deltaRegPotential3": na["regPotential3"] - ma["regPotential3"],
                "exactPlus2CompensationViolation": int(di == 2 and dz < 1),
            }
            orbit_rows.append(row)
            if row["exactPlus2CompensationViolation"]:
                violations.append({"kind": "growth-block-intermediate-step", **row})
            current = nxt_a
            trajectory.append(current)
        assert current == q, (r, e, m, current, q)
        max_steps = max(max_steps, r + e)
        start_a, start_b = metrics_a(n), metrics_b(n)
        end_a, end_b = metrics_a(q), metrics_b(q)
        assert start_a == start_b and end_a == end_b
        sp, ep = prefix_data(n), prefix_data(q)
        di = end_a["bitIslands"] - start_a["bitIslands"]
        dz = end_a["zeroBits"] - start_a["zeroBits"]
        # Exact Level15 formula: P(q)-P(n) = P(3^r*m-1)-P(m-1)-(2r+e+1+q%2).
        before_even = numerator
        formula = (
            metrics_a(before_even)["barrierPotential"] - metrics_a(m - 1)["barrierPotential"]
            - (2 * r + e + 1 + q % 2)
        )
        change = end_a["barrierPotential"] - start_a["barrierPotential"]
        assert formula == change, (r, e, m, formula, change)
        endpoint = {
            "r": r, "e": e, "m": m, "residue": m % divisor,
            "start": n, "afterOddRun": numerator, "end": q, "steps": r + e,
            "trajectory": trajectory,
            **{f"start_{key}": value for key, value in start_a.items()},
            **{f"end_{key}": value for key, value in end_a.items()},
            "deltaSize": end_a["size"] - start_a["size"],
            "deltaPopCount": end_a["popCount"] - start_a["popCount"],
            "deltaZeroBits": dz, "deltaBitIslands": di,
            "deltaBarrierPotential": change,
            "deltaRegPotential3": end_a["regPotential3"] - start_a["regPotential3"],
            "blockPotentialFormula": formula,
            "exactPlus2CompensationViolation": int(di == 2 and dz < 1),
            **{f"start_{key}": value for key, value in sp.items()},
            **{f"end_{key}": value for key, value in ep.items()},
        }
        endpoint_rows.append(endpoint)
        if endpoint["exactPlus2CompensationViolation"]:
            violations.append({"kind": "growth-block-endpoint", **endpoint})
    named = []
    for n in NAMED_STEPS:
        q = step_a(n)
        assert q == step_b(n)
        a, b = metrics_a(n), metrics_a(q)
        di, dz = b["bitIslands"] - a["bitIslands"], b["zeroBits"] - a["zeroBits"]
        row = {
            "kind": "named-one-step", "n": n, "next": q,
            "deltaBitIslands": di, "deltaZeroBits": dz,
            "deltaBarrierPotential": b["barrierPotential"] - a["barrierPotential"],
            "deltaRegPotential3": b["regPotential3"] - a["regPotential3"],
            "exactPlus2CompensationViolation": int(di == 2 and dz < 1),
        }
        assert row["exactPlus2CompensationViolation"] == 1
        named.append(row)
        violations.append(row)
    unique_intermediate = {
        (x["n"], x["next"]) for x in orbit_rows if x["exactPlus2CompensationViolation"]
    }
    reg_changes = [x["deltaRegPotential3"] for x in endpoint_rows]
    summary = {
        "growth_witnesses": 16,
        "all_positive_odd_and_residue_checked": True,
        "all_orbits_recomputed_by_two_step_implementations": True,
        "maximum_block_length": max_steps,
        "intermediate_transition_rows": len(orbit_rows),
        "block_formula_all_16_checked": True,
        "growth_endpoint_plus2_violations": sum(x["exactPlus2CompensationViolation"] for x in endpoint_rows),
        "growth_intermediate_plus2_violation_occurrences": sum(x["exactPlus2CompensationViolation"] for x in orbit_rows),
        "growth_intermediate_plus2_violation_unique_transitions": len(unique_intermediate),
        "growth_endpoint_reg3_sign_counts": {
            "negative": sum(x < 0 for x in reg_changes),
            "zero": sum(x == 0 for x in reg_changes),
            "positive": sum(x > 0 for x in reg_changes),
        },
        "aboveLowest00_defined_counts": {
            "start": sum(x["start_aboveLowest00_length"] is not None for x in endpoint_rows),
            "end": sum(x["end_aboveLowest00_length"] is not None for x in endpoint_rows),
            "both": sum(x["start_aboveLowest00_length"] is not None and
                        x["end_aboveLowest00_length"] is not None for x in endpoint_rows),
        },
        "named_one_step_violations": named,
        "all_violations": violations,
    }
    return endpoint_rows, orbit_rows, summary


def main() -> None:
    OUT.mkdir(exist_ok=True)
    started = time.perf_counter()
    primitive = primitive_range_audit()
    endpoints, orbit, block_summary = block_audits()
    endpoint_csv = [{**row, "trajectory": " ".join(map(str, row["trajectory"]))} for row in endpoints]
    write_csv(OUT / "growth_witness_endpoints.csv", endpoint_csv)
    write_csv(OUT / "growth_witness_transitions.csv", orbit)
    deterministic = {
        "status": "external exact-integer evidence; no global drift claim",
        "canonical_source": "Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean",
        "canonical_source_lines": "1206-1223",
        "growth_witnesses": {f"{r},{e}": m for (r, e), m in sorted(GROWTH.items())},
        "primitive_range_audit": {k: v for k, v in primitive.items() if k != "elapsed_seconds"},
        "block_audit": block_summary,
        "prefix_definitions": {
            "aboveLowest00": "least p<size with bits p,p+1 zero; retain n/2^(p+2), with size-(p+2) bits",
            "beforeLeftmost00": "first 00 in the MSB-first canonical word; retain the bits strictly before that occurrence",
            "OrWhole": "total variant: if the requested internal 00 does not exist, retain the whole canonical word",
            "total_prefix_counterexample": "r=3,e=1,m=1: 7→13, reg3 16→21, both above/before OrWhole lengths 3→4",
            "warning": "These are different measures; neither is asserted to be a Lyapunov invariant.",
        },
    }
    (OUT / "audit.json").write_text(json.dumps(deterministic, indent=2, sort_keys=True) + "\n")
    benchmark = {
        "python": platform.python_version(),
        "platform": platform.platform(),
        "primitive_elapsed_seconds": primitive["elapsed_seconds"],
        "whole_audit_elapsed_seconds": time.perf_counter() - started,
        "max_rss_kib_linux": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "note": "Timing/RSS are local observations, not reproducible data hashes or Lean kernel estimates.",
    }
    (OUT / "benchmark.json").write_text(json.dumps(benchmark, indent=2, sort_keys=True) + "\n")
    files = [Path(__file__), LEVEL15, OUT / "audit.json", OUT / "growth_witness_endpoints.csv",
             OUT / "growth_witness_transitions.csv", OUT / "benchmark.json"]
    lines = []
    for path in files:
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        name = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
        lines.append(f"{digest}  {name}")
    (OUT / "SHA256SUMS").write_text("\n".join(lines) + "\n")
    print(json.dumps({
        "primitive": primitive,
        "growth_endpoints": endpoints,
        "block_summary_without_violation_details": {k: v for k, v in block_summary.items() if k != "all_violations"},
        "benchmark": benchmark,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
