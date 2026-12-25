#!/usr/bin/env python3
"""Audit the Level 17 orbit/word component without invoking Lean or Lake."""

from __future__ import annotations

import hashlib
import json
import platform
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "OrbitWordInfrastructure.lean"
REPORT = HERE / "audit_infrastructure.json"
DECLS = Path("/opt/nucleus/docs/decls-full.tsv")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def parity_bit(n: int) -> bool:
    return n % 2 == 1


def parity_vector(n: int, j: int) -> bool:
    return parity_bit(orbit(n, j))


def parity_word(n: int, k: int) -> list[bool]:
    return [parity_vector(n, j) for j in range(k)]


def cycle_odds(n: int, k: int) -> int:
    total = 0
    for j in range(k):
        total += int(parity_vector(n, j))
    return total


def cycle_odds_incremental(n: int, k: int) -> int:
    total = 0
    for _ in range(k):
        total += n & 1
        n = step(n)
    return total


def source_audit(text: str) -> dict:
    lines = text.splitlines()
    imports = [line.strip() for line in lines if line.startswith("import ")]
    assert imports == ["import Mathlib"], imports
    assert "set_option warningAsError true" in lines
    assert "set_option autoImplicit false" in lines
    forbidden = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "native_decide": r"\bnative_decide\b",
        "opaque": r"\bopaque\b",
        "unsafe": r"\bunsafe\b",
        "partial": r"\bpartial\b",
        "axiom": r"\baxiom\b",
        "set_option_debug": r"set_option\s+debug",
        "kernel_skip": r"skipKernel|set_option\s+kernel",
        "eval": r"#eval\b",
    }
    hits = [name for name, pattern in forbidden.items() if re.search(pattern, text)]
    assert not hits, hits
    required = {
        "acceleratedStep", "acceleratedOrbit", "parityBit", "parityVector",
        "parityWord", "cycleOdds", "acceleratedOrbit_zero",
        "acceleratedOrbit_succ", "acceleratedOrbit_succ_apply",
        "acceleratedOrbit_add", "parityWord_zero", "parityWord_length",
        "parityWord_succ", "parityWord_succ_cons", "parityWord_get",
        "parityWord_eq_iff", "parityWord_add", "cycleOdds_eq_count_true",
        "cycleOdds_add_count_false", "count_false_parityWord", "cycleOdds_le",
        "cycleOdds_add", "cycleOdds_succ_apply", "cycleOdds_pos_iff",
        "true_mem_parityWord_iff", "cycleOdds_eq_zero_iff",
        "two_mul_acceleratedStep_of_even", "two_mul_acceleratedStep_of_odd",
        "acceleratedStep_pos", "acceleratedOrbit_pos",
        "acceleratedOrbit_add_eq_of_cycle", "acceleratedOrbit_add_mul_of_cycle",
    }
    declarations = set(re.findall(r"^(?:@\[[^]]*\]\s*)?(?:def|theorem)\s+([A-Za-z0-9_']+)", text, re.M))
    missing = sorted(required - declarations)
    assert not missing, missing
    return {
        "imports": imports,
        "warningAsError": True,
        "autoImplicitFalse": True,
        "forbidden_hits": hits,
        "required_declarations": len(required),
        "parsed_definition_and_theorem_count": len(declarations),
        "lean_compilation": "not run: prohibited during parallel swarm research",
        "warnings_errors_and_axioms": "source text only; kernel status requires coordinator build",
        "rss": "not measured; no resource claim",
    }


def api_audit() -> dict:
    wanted = {
        "Function.iterate_succ_apply", "Function.iterate_succ_apply'",
        "Function.iterate_add_apply", "List.ofFn_succ", "List.ofFn_succ'",
        "List.ofFn_inj", "List.get_ofFn", "List.count_append",
        "List.count_cons", "List.count_pos_iff", "List.count_true_add_count_false",
        "List.concat_eq_append", "Nat.odd_iff", "Nat.even_iff",
        "Nat.not_odd_iff_even", "Nat.not_even_iff_odd",
        "Nat.two_mul_div_two_of_even", "Nat.dvd_iff_mod_eq_zero",
        "Nat.mul_div_cancel'", "Nat.zero_add", "Fin.val_cast",
    }
    found = {}
    if DECLS.exists():
        with DECLS.open(encoding="utf-8", errors="replace") as handle:
            for line in handle:
                name = line.split("\t", 1)[0]
                if name in wanted:
                    fields = line.rstrip("\n").split("\t")
                    found[name] = {
                        "kind": fields[1] if len(fields) > 1 else None,
                        "module": fields[2] if len(fields) > 2 else None,
                        "type": fields[3] if len(fields) > 3 else None,
                    }
    return {
        "reference": str(DECLS),
        "reference_present": DECLS.exists(),
        "requested": len(wanted),
        "found": len(found),
        "missing": sorted(wanted - found.keys()),
        "entries": found,
        "note": "Reference lookup is not elaboration; the coordinator must use the active toolchain.",
    }


def semantic_audit() -> dict:
    checks = 0
    for n in range(10001):
        expected = n if n % 2 == 0 else 3 * n + 1
        assert 2 * step(n) == expected
        checks += 1

    for n in range(65):
        for k in range(25):
            w = parity_word(n, k)
            assert len(w) == k
            assert all(w[j] == parity_vector(n, j) for j in range(k))
            assert cycle_odds(n, k) == cycle_odds_incremental(n, k)
            s = cycle_odds(n, k)
            assert s == w.count(True)
            assert s <= k
            assert w.count(False) == k - s
            assert s + w.count(False) == k
            assert (s > 0) == any(n & 1 for n in [orbit(n, j) for j in range(k)])
            assert (s == 0) == all(orbit(n, j) % 2 == 0 for j in range(k))
            assert (True in w) == (s > 0)
            checks += 9
            if n > 0:
                assert orbit(n, k) > 0
                checks += 1
            if k:
                assert orbit(n, k) == step(orbit(n, k - 1))
                assert orbit(n, k) == orbit(step(n), k - 1)
                assert parity_vector(n, k) == parity_bit(step(orbit(n, k - 1)))
                assert parity_word(n, k) == parity_word(n, k - 1) + [parity_vector(n, k - 1)]
                assert parity_word(n, k) == [parity_bit(n)] + parity_word(step(n), k - 1)
                assert cycle_odds(n, k) == (n & 1) + cycle_odds(step(n), k - 1)
                checks += 6

    for n in range(25):
        for j in range(9):
            for k in range(9):
                assert orbit(n, j + k) == orbit(orbit(n, j), k)
                assert parity_word(n, j + k) == parity_word(n, j) + parity_word(orbit(n, j), k)
                assert cycle_odds(n, j + k) == cycle_odds(n, j) + cycle_odds(orbit(n, j), k)
                checks += 3

    for n, period in [(0, 1), (1, 2), (2, 2)]:
        assert orbit(n, period) == n
        for j in range(12):
            assert orbit(n, j + period) == orbit(n, j)
            for q in range(10):
                assert orbit(n, j + q * period) == orbit(n, j)
                checks += 1
            checks += 1

    # Independent direct lookup versus incremental parity/count recurrence.
    for n in range(3, 4096):
        value = n
        direct = []
        for _ in range(16):
            direct.append(value & 1)
            value = step(value)
        assert direct == [int(b) for b in parity_word(n, 16)]
        assert sum(direct) == cycle_odds(n, 16)
        checks += 2

    return {"checks_passed": checks, "edge_inputs": [0, 1, 2], "finite_orbit_inputs": "3 <= n < 4096, prefixes of length 16"}


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    report = {
        "component": "Level17 reusable orbit/parity/list infrastructure",
        "python": sys.version.split()[0],
        "platform": platform.platform(),
        "lean_or_lake_invoked": False,
        "source": SOURCE.name,
        "source_sha256": sha256(SOURCE),
        "script_sha256": sha256(Path(__file__)),
        "source_audit": source_audit(text),
        "api_audit": api_audit(),
        "semantic_audit": semantic_audit(),
    }
    report["all_python_checks_passed"] = True
    REPORT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "all_python_checks_passed": True,
        "checks_passed": report["semantic_audit"]["checks_passed"],
        "source_sha256": report["source_sha256"],
        "script_sha256": report["script_sha256"],
        "api_missing": report["api_audit"]["missing"],
        "report": REPORT.name,
        "lean_or_lake_invoked": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
