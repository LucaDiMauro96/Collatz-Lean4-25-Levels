#!/usr/bin/env python3
"""Exact, standard-library-only adversarial audit for Level 22.

No Lean/Lake process is invoked. Two independent enumerations are compared:
(1) every chronological Boolean word, using the literal Nat.xgcd/gcdA algorithm;
(2) every canonical representative n < 2^k, using its accelerated parity word.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

MAX_K = 12
MAX_N = 4096


def gcd_a_exact(x: int, y: int) -> int:
    """Literal iterative form of Mathlib's Nat.xgcdAux x 1 0 y 0 1."""
    r, s, t, rp, sp, tp = x, 1, 0, y, 0, 1
    while r != 0:
        q = rp // r
        r, s, t, rp, sp, tp = rp % r, sp - q * s, tp - q * t, r, s, t
    assert rp == __import__("math").gcd(x, y)
    assert x * sp + y * tp == rp
    return sp


def word_data(bits: tuple[bool, ...]) -> tuple[int, int]:
    """Return (odd count, chronological wordCorrection)."""
    odds = 0
    correction = 0
    for t, bit in enumerate(bits):
        if bit:
            odds += 1
            correction = 3 * correction + 2**t
    return odds, correction


def gauss_residue(bits: tuple[bool, ...]) -> int:
    """ZMod.val (-(gcdA (3^S) (2^k)) * C), with exact gcdA."""
    k = len(bits)
    modulus = 2**k
    odds, correction = word_data(bits)
    a = gcd_a_exact(3**odds, modulus)
    return (-a * correction) % modulus


def gauss_residue_inverse(bits: tuple[bool, ...]) -> int:
    """Independent computation using Python's modular inverse."""
    k = len(bits)
    modulus = 2**k
    odds, correction = word_data(bits)
    inverse = pow(3**odds, -1, modulus)
    return (-inverse * correction) % modulus


def is_rebel(bits: tuple[bool, ...]) -> bool:
    return 2 ** len(bits) <= 3 ** sum(bits)


def bits_of(mask: int, k: int) -> tuple[bool, ...]:
    """Bit i is the input at time i, so this is chronological order."""
    return tuple(bool((mask >> i) & 1) for i in range(k))


def word_name(bits: tuple[bool, ...]) -> str:
    return "".join("1" if bit else "0" for bit in bits)


def accelerated_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def parity_word(n: int, k: int) -> tuple[bool, ...]:
    answer = []
    for _ in range(k):
        answer.append(bool(n % 2))
        n = accelerated_step(n)
    return tuple(answer)


def first_one_time(n: int, hard_cap: int = 10000) -> int:
    if n == 1:
        return 0
    for k in range(1, hard_cap + 1):
        n = accelerated_step(n)
        if n == 1:
            return k
    raise AssertionError("hard cap exceeded; this is not a proof of nonconvergence")


def gauss_audit() -> dict:
    counts: dict[str, dict[str, int]] = {}
    rebel_counts: dict[str, int] = {}
    all_counts: dict[str, int] = {}
    sign_counterexamples = []
    witnesses = {}
    max_correction = 0

    for k in range(1, MAX_K + 1):
        direct = {}
        realized = {}
        words = [bits_of(mask, k) for mask in range(2**k)]
        for bits in words:
            residue_exact = gauss_residue(bits)
            residue_inverse = gauss_residue_inverse(bits)
            assert residue_exact == residue_inverse
            odds, correction = word_data(bits)
            max_correction = max(max_correction, correction)
            assert 0 <= residue_exact < 2**k
            assert (3**odds * residue_exact + correction) % 2**k == 0
            wrong = (gcd_a_exact(3**odds, 2**k) * correction) % 2**k
            if wrong != residue_exact and len(sign_counterexamples) < 8:
                sign_counterexamples.append({
                    "word": word_name(bits), "correct": residue_exact,
                    "without_outer_negative": wrong,
                })
            direct[bits] = residue_exact

        # Reconstruction independently checks enumeration, sign, and chronology.
        for n in range(2**k):
            bits = parity_word(n, k)
            realized[bits] = n
            assert gauss_residue(bits) == n
        assert realized == direct
        assert len(realized) == 2**k

        rebel_counts[str(k)] = sum(is_rebel(bits) for bits in words)
        all_counts[str(k)] = len(words)
        for shell in range(1, k + 1):
            selected = [
                bits for bits in words
                if is_rebel(bits) and 2 ** (shell - 1) <= direct[bits] < 2**shell
            ]
            counts.setdefault(str(shell), {})[str(k)] = len(selected)
            if k == shell and shell >= 5:
                assert selected
                bits = min(selected, key=lambda b: direct[b])
                witnesses[str(shell)] = {
                    "word_chronological": word_name(bits),
                    "residue": direct[bits],
                    "odds": word_data(bits)[0],
                    "correction": word_data(bits)[1],
                }

    # Exactly 78 (L,k) entries with 1 <= L <= k <= 12.
    assert sum(len(row) for row in counts.values()) == 78
    assert sign_counterexamples

    expected_cutoffs = {2: 4, 3: 7, 4: 8}
    threshold_checks = {}
    for shell in range(2, MAX_K + 1):
        diagonal_and_later = [counts[str(shell)][str(k)] for k in range(shell, MAX_K + 1)]
        threshold_checks[str(shell)] = {
            "counts_for_k_from_L_to_12": diagonal_and_later,
            "nonzero_at_k_eq_L": counts[str(shell)][str(shell)] != 0,
            "all_entries_nonzero": all(value != 0 for value in diagonal_and_later),
            "no_vanishing_cutoff_le_12": all(value != 0 for value in diagonal_and_later),
        }
        if shell in expected_cutoffs:
            cutoff = expected_cutoffs[shell]
            assert all(counts[str(shell)][str(k)] != 0 for k in range(shell, cutoff))
            assert all(counts[str(shell)][str(k)] == 0 for k in range(cutoff, MAX_K + 1))
        else:
            # Every entry rules out a candidate cutoff K1 <= 12: if
            # L <= K1 <= 12, take k=K1; smaller K1 are handled by k=L.
            assert all(value != 0 for value in diagonal_and_later)

    return {
        "word_convention": "left-to-right is chronological; 1=true=odd input",
        "gauss_convention": "(-Nat.gcdA (3^S) (2^k) * C) mod 2^k",
        "entries_1_le_L_le_k_le_12": 78,
        "counts_rebel_and_residue_in_shell": counts,
        "rebel_words_by_length": rebel_counts,
        "all_words_by_length": all_counts,
        "threshold_checks": threshold_checks,
        "diagonal_witnesses_L_5_to_12": witnesses,
        "outer_negative_counterexamples": sign_counterexamples,
        "max_correction_seen": max_correction,
        "cross_checks": [
            "literal Nat.xgcd gcdA agrees with modular-inverse computation for all 8190 nonempty words",
            "all 2^k parity words of canonical residues reproduce the direct word enumeration",
            "gaussCanonicalResidue (parityWord n k) = n for every n < 2^k, k <= 12",
            "3^S * residue + C = 0 mod 2^k for every audited word",
        ],
    }


def compare_sealed_counts(path: Path, counts: dict) -> dict:
    """Read-only comparison with sealed Level20 `by decide` count theorems."""
    text = path.read_text()
    pattern = re.compile(
        r"theorem shellRebelNatCount_(\d+)_(\d+)\s*:\s*"
        r"shellRebelNatCount\s+\1\s+\2\s*=\s*(\d+)\s*:=\s*by decide"
    )
    sealed = {(int(L), int(k)): int(value) for L, k, value in pattern.findall(text)}
    computed = {
        (int(L), int(k)): value
        for L, row in counts.items() for k, value in row.items()
    }
    assert len(sealed) == 78
    assert sealed == computed
    return {
        "path": str(path),
        "entries": 78,
        "zero_entries": sum(value == 0 for value in sealed.values()),
        "nonzero_entries": sum(value != 0 for value in sealed.values()),
        "exact_match": True,
    }


def reaches_one_audit() -> dict:
    times = {n: first_one_time(n) for n in range(1, MAX_N + 1)}
    bound = max(times.values())
    maxima = [n for n, t in times.items() if t == bound]
    # A second implementation compares against a full first-hit trajectory.
    peaks = {}
    for n in range(1, MAX_N + 1):
        current, k = n, 0
        seen = []
        while current != 1:
            seen.append(current)
            current = accelerated_step(current)
            k += 1
        assert k == times[n]
        assert all(value != 1 for value in seen)
        peaks[n] = max(seen + [1])
    max_peak = max(peaks.values())
    encoded = ",".join(str(times[n]) for n in range(1, MAX_N + 1)).encode()
    return {
        "range": "1 <= n <= 4096",
        "time_convention": "least k with acceleratedStep^[k] n = 1; k=0 for n=1",
        "safe_uniform_bound": bound,
        "fuel_search_bound": bound,
        "times_inspected": f"0,...,{bound}",
        "fuel_149_failures": [n for n, t in times.items() if t > 149],
        "bound_is_sharp": True,
        "maximizers": maxima,
        "all_times_verified_twice": True,
        "total_fused_checks_at_first_hit": sum(t + 1 for t in times.values()),
        "max_value_through_first_hit": max_peak,
        "max_value_starts": [n for n, peak in peaks.items() if peak == max_peak],
        "time_vector_sha256": hashlib.sha256(encoded).hexdigest(),
        "time_histogram": dict(sorted(Counter(times.values()).items())),
        "times_by_n": times,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("audit_results.json"))
    parser.add_argument("--full-times", action="store_true")
    parser.add_argument(
        "--counts-tsv", type=Path,
        help="optional output path for the deterministic 78-row shell table",
    )
    parser.add_argument(
        "--sealed-level20", type=Path,
        help="optional sealed Level20 source for a read-only 78-count comparison",
    )
    args = parser.parse_args()
    gauss = gauss_audit()
    if args.sealed_level20 is not None:
        gauss["sealed_level20_crosscheck"] = compare_sealed_counts(
            args.sealed_level20, gauss["counts_rebel_and_residue_in_shell"]
        )
    result = {
        "schema": 1,
        "limits": {"max_word_length": MAX_K, "max_start": MAX_N},
        "gauss": gauss,
        "reaches_one": reaches_one_audit(),
        "limitations": [
            "The finite shell table proves properties only for explicitly bounded k; it does not prove FiniteSupportNonTrapping.",
            "OscillatingNonCompensation quantifies over hypothetical minimal counterexamples and is not tested or proved by this finite computation.",
            "No conjunction, global consistency, or truth of either asymptotic bridge premise follows from these audits.",
        ],
    }
    if not args.full_times:
        result["reaches_one"].pop("times_by_n")
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    if args.counts_tsv is not None:
        counts = gauss["counts_rebel_and_residue_in_shell"]
        rows = ["L\tk\tcount"]
        for k in range(1, MAX_K + 1):
            for shell in range(1, k + 1):
                rows.append(f"{shell}\t{k}\t{counts[str(shell)][str(k)]}")
        assert len(rows) == 79
        args.counts_tsv.write_text("\n".join(rows) + "\n")
    print(json.dumps({
        "output": str(args.output),
        "shell_entries": result["gauss"]["entries_1_le_L_le_k_le_12"],
        "safe_uniform_bound": result["reaches_one"]["safe_uniform_bound"],
        "maximizers": result["reaches_one"]["maximizers"],
        "thresholds": {L: result["gauss"]["threshold_checks"][L] for L in ("2", "3", "4")},
    }, indent=2))


if __name__ == "__main__":
    main()
