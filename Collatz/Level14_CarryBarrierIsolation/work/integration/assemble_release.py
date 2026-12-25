#!/usr/bin/env python3
"""Assemble the Level-14 core from frozen, independently replayed components.

Only namespace plumbing, duplicate canonical definitions, and explicit axiom
printing are changed.  Every mathematical declaration is copied from a checked
component, except the final specialization of the already-checked generic
conditional closure to `barrierPotential`.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).parent
OUT = ROOT / "results/Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean"

EXPECTED = {
    "finite": ("components/FiniteContraction.lean",
               "66bf1a7f667171e289c37862743672b76fbb4864a7299b529e4e28e8f5b8ed72"),
    "cut": ("components/PositionalCutFinal.lean",
            "f807e03ccafe6bd6904c927456bd654bd68bcd56acc3df6cf32ac29cbb695938"),
    "barrier": ("components/DoubleZeroFinal.lean",
                "0438d3ba79ed935163e673129f4f15dc04dd46a919b5036c2d304f8b0e012541"),
    "closure": ("components/Closure.lean",
                "75be84cf997d95f11d31d9a15f0634e19b84694f91c7ae8102f2ce5db995d942"),
    "islands": ("components/Islands.lean",
                "4d308bf88c4095d0a3f8b5f52591044cfe0502f306c57f6f3c4be2b0e9f1a3bf"),
}


def digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def load_frozen() -> dict[str, str]:
    result = {}
    for key, (relative, expected) in EXPECTED.items():
        text = (ROOT / relative).read_text()
        actual = digest(text)
        if actual != expected:
            raise ValueError(f"stale/changed {key} component: {actual}, expected {expected}")
        result[key] = text
    return result


def namespace_body(text: str, namespace: str) -> str:
    start_marker = f"namespace {namespace}\n"
    if text.count(start_marker) != 1:
        raise ValueError(f"expected one namespace {namespace}")
    body = text.split(start_marker, 1)[1]
    end_marker = f"\nend {namespace}\n"
    if end_marker not in body:
        raise ValueError(f"unclosed namespace {namespace}")
    body = body.split(end_marker, 1)[0]
    # Some components print inside, others outside their namespace.
    body = body.split("\n#print axioms", 1)[0]
    return body.strip() + "\n"


def assemble() -> tuple[str, dict]:
    sources = load_frozen()
    base = sources["finite"]
    cut = namespace_body(sources["cut"], "CollatzCarryBarrier")
    barrier = namespace_body(sources["barrier"], "Collatz.Level14")
    closure = namespace_body(sources["closure"], "CollatzCarryBarrier")
    islands = namespace_body(sources["islands"], "CollatzCarryBarrier")

    # The finite base already owns the canonical acceleratedStep/acceleratedOrbit.
    standard_marker = "/-- The unaccelerated (standard) Collatz map. -/"
    if closure.count(standard_marker) != 1:
        raise ValueError("closure adapter marker missing")
    closure = standard_marker + closure.split(standard_marker, 1)[1]

    # The finite base also owns Nat.popCount and bitIslands.  Retain every
    # semantic declaration after the duplicate bitIslands definition.
    transitions_marker = "/-- Number of transitions in a finite bit list"
    if islands.count(transitions_marker) != 1:
        raise ValueError("islands adapter marker missing")
    islands = transitions_marker + islands.split(transitions_marker, 1)[1]

    namespace_marker = "namespace CollatzCarryBarrier\n"
    if base.count(namespace_marker) != 1:
        raise ValueError("finite base namespace marker is not unique")
    prefix = """/-! ## Positional cut and one-affine-step carry barrier

The high-bit theorem concerns `3*n+1` only.  It does not assert an iterated
accelerated-orbit cascade, value descent, uniform drift, or convergence. -/

"""
    base = base.replace(namespace_marker,
                        namespace_marker + "\n" + prefix + cut + "\n" + barrier + "\n", 1)

    module_doc = """/-! # Level 14: carry-barrier isolation

This autonomous module combines five independently checked interfaces.  The
finite contraction theorem is restricted to `3 ≤ n < 16384`.  Conditional
closure retains `UniformNegativeDrift` as an explicit premise; neither that
premise nor either Collatz conjecture is asserted unconditionally.
-/

"""
    option_marker = "set_option maxRecDepth 100000\n"
    if base.count(option_marker) != 1:
        raise ValueError("resource-option marker missing")
    base = base.replace(option_marker, option_marker + "\n" + module_doc, 1)

    specialized = """
/-- Conditional closure specialized to the selected barrier potential.  The
uniform global drift premise is not supplied by the finite-range certificate. -/
theorem collatzConjectures_of_barrierPotentialDrift
    (hdrift : UniformNegativeDrift barrierPotential) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture :=
  collatzConjectures_of_uniformNegativeDrift barrierPotential hdrift

"""
    print_marker = "#print axioms all_chunks_valid\n"
    if base.count(print_marker) != 1:
        raise ValueError("finite axiom-print marker missing")
    base = base.replace(
        print_marker,
        "\n/-! ## Exact XOR-transition semantics and conditional closure -/\n\n" +
        islands + "\n" + closure + "\n" + specialized +
        "#print axioms carry_le_two\n" +
        "#print axioms double_zero_blocks_carry_cascade\n" +
        "#print axioms transitionCount_add_low_bit\n" +
        "#print axioms weighted_island_potential_correction\n" +
        "#print axioms bitIslands_le_size\n" +
        print_marker +
        "#print axioms collatzConjectures_of_barrierPotentialDrift\n",
        1)

    manifest = {
        "components": {
            key: {"path": relative, "sha256": digest(sources[key])}
            for key, (relative, _) in EXPECTED.items()
        },
        "adapters": [
            "finite: named the existing Decidable GoodAt instance for complete axiom coverage",
            "closure: removed duplicate canonical acceleratedStep/acceleratedOrbit prefix",
            "islands: removed duplicate Nat.popCount/bitIslands prefix",
            "barrier: moved Collatz.Level14 body into CollatzCarryBarrier",
            "added only a specialization of checked generic conditional closure",
        ],
        "output": str(OUT.relative_to(ROOT)),
        "output_sha256": digest(base),
    }
    return base, manifest


def main() -> None:
    text, manifest = assemble()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    temporary = OUT.with_suffix(".next.lean")
    temporary.write_text(text)
    if digest(temporary.read_text()) != manifest["output_sha256"]:
        raise ValueError("aggregate write/hash mismatch")
    temporary.replace(OUT)
    manifest_path = ROOT / "results/integration-manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    print(OUT.relative_to(ROOT))
    print(f"sha256={manifest['output_sha256']} bytes={OUT.stat().st_size}")


if __name__ == "__main__":
    main()
