#!/usr/bin/env python3
"""Independent semantic/source audit for abstract bounded first descent."""

from __future__ import annotations

import hashlib
import itertools
import json
import re
import sys
from pathlib import Path
from typing import Callable, Sequence

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "FirstDescentSearch.lean"
WRAPPER = HERE / "FirstDescentAccelerated.fragment.lean"
REPORT = HERE / "audit_first_descent.json"
DECLS = Path("/opt/nucleus/docs/decls-full.tsv")

Seq = Callable[[int], int]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def as_function(values: Sequence[int]) -> Seq:
    return lambda j: values[j]


def is_first(o: Seq, j: int) -> bool:
    return j >= 1 and o(j) < o(0) and all(o(i) >= o(0) for i in range(1, j))


def search_from(o: Seq, start: int, fuel: int) -> int | None:
    if fuel == 0:
        return None
    if o(start) < o(0):
        return start
    return search_from(o, start + 1, fuel - 1)


def search(o: Seq, bound: int) -> int | None:
    return search_from(o, 1, bound)


def naive_bounded(o: Seq, bound: int) -> int | None:
    return next((j for j in range(1, bound + 1) if o(j) < o(0)), None)


def naive_global(o: Seq, last: int) -> int | None:
    return next((j for j in range(1, last + 1) if o(j) < o(0)), None)


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def accelerated_values(n: int, last: int) -> list[int]:
    values = [n]
    for _ in range(last):
        values.append(step(values[-1]))
    return values


def source_audit() -> dict:
    text = SOURCE.read_text(encoding="utf-8")
    wrapper = WRAPPER.read_text(encoding="utf-8")
    imports = re.findall(r"^import\s+(.+)$", text, re.M)
    assert imports == ["Mathlib"], imports
    assert "set_option warningAsError true" in text
    assert "set_option autoImplicit false" in text
    assert not re.search(r"^import\s|^set_option\s", wrapper, re.M)
    for name, body in [("source", text), ("wrapper", wrapper)]:
        assert body.count("namespace CollatzNonDescentRigidity.FirstDescent") == 1, name
        assert body.count("end CollatzNonDescentRigidity.FirstDescent") == 1, name
        for token in ["sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom"]:
            assert not re.search(rf"\b{token}\b", body), (name, token)
    required = {
        "IsFirstDescent", "isFirstDescent_unique", "exists_isFirstDescent_iff",
        "exists_isFirstDescent_le_of_descent", "searchFrom", "search",
        "searchFrom_sound", "searchFrom_complete", "search_sound", "search_complete",
        "search_exists_some_iff", "search_eq_none_iff", "search_some_eq_of_isFirstDescent",
    }
    declarations = set(re.findall(r"^(?:def|theorem)\s+([A-Za-z0-9_']+)", text, re.M))
    assert required <= declarations, sorted(required - declarations)
    wrapper_required = {
        "IsFirstAcceleratedDescent", "firstAcceleratedDescent",
        "isFirstAcceleratedDescent_iff", "isFirstAcceleratedDescent_unique",
        "firstAcceleratedDescent_sound", "firstAcceleratedDescent_exists_some_iff",
        "firstAcceleratedDescent_eq_none_iff", "firstAcceleratedDescent_some_eq_of_isFirst",
    }
    wrapper_declarations = set(re.findall(r"^(?:abbrev|theorem)\s+([A-Za-z0-9_']+)", wrapper, re.M))
    assert wrapper_required <= wrapper_declarations, sorted(wrapper_required - wrapper_declarations)
    return {
        "imports": imports,
        "required_generic_declarations": len(required),
        "required_wrapper_declarations": len(wrapper_required),
        "wrapper_has_no_import_or_options": True,
        "namespaces_balanced": True,
        "forbidden_hits": [],
        "kernel_status": "not checked; coordinator elaboration required",
        "rss": "not measured",
    }


def api_audit() -> dict:
    wanted = {"Nat.find", "Nat.find_spec", "Nat.find_le", "Nat.lt_of_not_ge"}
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
    assert wanted == found.keys(), sorted(wanted - found.keys())
    return {"reference": str(DECLS), "found": len(found), "entries": found}


def exhaustive_audit() -> tuple[int, int]:
    checks = 0
    sequence_count = 0
    for values in itertools.product(range(4), repeat=6):
        sequence_count += 1
        o = as_function(values)
        global_first = naive_global(o, 5)
        first_candidates = [j for j in range(1, 6) if is_first(o, j)]
        assert len(first_candidates) <= 1
        assert (global_first is not None) == any(values[j] < values[0] for j in range(1, 6))
        if global_first is not None:
            assert first_candidates == [global_first]
        checks += 2
        for bound in range(6):
            result = search(o, bound)
            naive = naive_bounded(o, bound)
            assert result == naive, (values, bound, result, naive)
            assert (result is None) == all(values[j] >= values[0] for j in range(1, bound + 1))
            checks += 2
            if result is not None:
                assert result <= bound
                assert is_first(o, result)
                assert result == global_first
                checks += 3
            for d in range(1, bound + 1):
                if values[d] < values[0]:
                    assert result is not None
                    assert result <= d
                    checks += 2
    return checks, sequence_count


def accelerated_audit() -> tuple[int, dict]:
    checks = 0
    anchors = {}
    for n in range(1408):
        values = accelerated_values(n, 100)
        o = as_function(values)
        global_first = naive_global(o, 100)
        if n in (27, 703, 1407):
            anchors[str(n)] = global_first
        for bound in (0, 1, 2, 10, 59, 60, 81, 100):
            result = search(o, bound)
            assert result == naive_bounded(o, bound)
            assert (result is None) == all(values[j] >= n for j in range(1, bound + 1))
            checks += 2
            if result is not None:
                assert result <= bound and is_first(o, result) and result == global_first
                checks += 3
    assert anchors == {"27": 59, "703": 81, "1407": 81}, anchors
    assert search(as_function(accelerated_values(0, 8)), 8) is None
    assert search(as_function(accelerated_values(1, 8)), 8) is None
    assert search(as_function(accelerated_values(2, 8)), 8) == 1
    checks += 3
    return checks, anchors


def main() -> None:
    exhaustive_checks, sequences = exhaustive_audit()
    accelerated_checks, anchors = accelerated_audit()
    report = {
        "component": "abstract first-descent specification and bounded search",
        "python": sys.version.split()[0],
        "lean_or_lake_invoked": False,
        "source_sha256": sha256(SOURCE),
        "wrapper_sha256": sha256(WRAPPER),
        "script_sha256": sha256(Path(__file__)),
        "source_audit": source_audit(),
        "api_audit": api_audit(),
        "semantic_audit": {
            "checks_passed": exhaustive_checks + accelerated_checks,
            "exhaustive_sequences": sequences,
            "sequence_values_and_length": "all functions from 0..5 to 0..3",
            "accelerated_inputs": "0 <= n <= 1407, bounds 0,1,2,10,59,60,81,100",
            "anchors": anchors,
            "edge_assertions": {"n0": None, "n1": None, "n2": 1},
        },
        "all_python_checks_passed": True,
    }
    REPORT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "all_python_checks_passed": True,
        "checks_passed": report["semantic_audit"]["checks_passed"],
        "exhaustive_sequences": sequences,
        "anchors": anchors,
        "source_sha256": report["source_sha256"],
        "wrapper_sha256": report["wrapper_sha256"],
        "lean_or_lake_invoked": False,
        "report": REPORT.name,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
