#!/usr/bin/env python3
"""Exact audits for the word-only correction integration fragment."""

from __future__ import annotations

import hashlib
import itertools
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "WordCorrectionGlue.fragment.lean"
REPORT = HERE / "audit_word_glue.json"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def word(n: int, k: int) -> list[bool]:
    return [orbit(n, j) % 2 == 1 for j in range(k)]


def word_next(tc: tuple[int, int], bit: bool) -> tuple[int, int]:
    t, c = tc
    return t + 1, 3 * c + 2**t if bit else c


def word_data(bits: list[bool] | tuple[bool, ...]) -> tuple[int, int]:
    state = (0, 0)
    for bit in bits:
        state = word_next(state, bit)
    return state


def word_odds(bits: list[bool] | tuple[bool, ...]) -> int:
    return list(bits).count(True)


def word_correction(bits: list[bool] | tuple[bool, ...]) -> int:
    return word_data(bits)[1]


def cycle_correction(n: int, k: int) -> int:
    correction = 0
    for j in range(k):
        if n % 2 == 1:
            correction = 3 * correction + 2**j
        n = step(n)
    return correction


def direct_odd_sum(bits: tuple[bool, ...]) -> int:
    total_odds = sum(bits)
    preceding = 0
    result = 0
    for i, bit in enumerate(bits):
        if bit:
            preceding += 1
            result += 3 ** (total_odds - preceding) * 2**i
    return result


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    assert not re.search(r"^import\s", text, re.M)
    assert "set_option" not in text
    assert text.count("namespace CollatzNonDescentRigidity") == 1
    assert text.count("end CollatzNonDescentRigidity") == 1
    for token in ["sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom"]:
        assert not re.search(rf"\b{token}\b", text), token
    required = {
        "wordNext", "wordData", "wordOdds", "wordCorrection", "wordData_snoc",
        "foldl_wordNext_fst", "wordData_time", "wordOdds_snoc",
        "wordCorrection_snoc", "cycleOdds_eq_wordOdds",
        "cycleCorrection_eq_wordCorrection", "cycleOdds_eq_of_parityWord_eq",
        "cycleCorrection_eq_of_parityWord_eq",
        "cycleOdds_and_cycleCorrection_eq_of_parityWord_eq",
    }
    declarations = set(re.findall(r"^(?:@\[[^]]*\]\s*)?(?:def|theorem)\s+([A-Za-z0-9_']+)", text, re.M))
    assert required <= declarations, sorted(required - declarations)

    checks = 0
    words = 0
    for length in range(13):
        for bits in itertools.product((False, True), repeat=length):
            words += 1
            state = word_data(bits)
            assert state[0] == length
            assert state[1] == direct_odd_sum(bits)
            assert word_odds(bits) == sum(bits)
            for i in range(length):
                prefix = list(bits[:i])
                bit = bits[i]
                t, c = word_data(prefix)
                assert word_data(prefix + [bit]) == word_next((t, c), bit)
                assert word_odds(prefix + [bit]) == word_odds(prefix) + int(bit)
                expected = 3 * c + 2**i if bit else c
                assert word_correction(prefix + [bit]) == expected
                checks += 3
            checks += 3

    for n in range(257):
        for k in range(33):
            w = word(n, k)
            assert word_odds(w) == sum(w)
            assert word_correction(w) == cycle_correction(n, k)
            checks += 2

    # Concrete shared-word fibers: word equality transports both affine data.
    fibers = 0
    for k in range(9):
        seen = {}
        for n in range(256):
            w = tuple(word(n, k))
            data = (sum(w), cycle_correction(n, k))
            if w in seen:
                old_n, old_data = seen[w]
                assert data == old_data, (k, n, old_n, w, data, old_data)
                fibers += 1
            else:
                seen[w] = (n, data)
            assert data == (word_odds(w), word_correction(w))
            checks += 1
        assert len(seen) == 2**k, (k, len(seen))
        checks += 1

    report = {
        "component": "word-only correction and shared-word invariance",
        "python": sys.version.split()[0],
        "lean_or_lake_invoked": False,
        "source": SOURCE.name,
        "source_sha256": sha256(SOURCE),
        "script_sha256": sha256(Path(__file__)),
        "source_audit": {
            "imports": 0,
            "set_options": 0,
            "namespace_balanced": True,
            "required_declarations": len(required),
            "kernel_status": "not checked; coordinator elaboration required",
            "rss": "not measured",
        },
        "semantic_audit": {
            "checks_passed": checks,
            "all_binary_words_lengths_0_through_12": words,
            "shared_word_fiber_comparisons": fibers,
            "orbit_cases": 257 * 33,
        },
        "all_python_checks_passed": True,
    }
    REPORT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "all_python_checks_passed": True,
        "checks_passed": checks,
        "binary_words": words,
        "shared_word_fiber_comparisons": fibers,
        "source_sha256": report["source_sha256"],
        "report": REPORT.name,
        "lean_or_lake_invoked": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
