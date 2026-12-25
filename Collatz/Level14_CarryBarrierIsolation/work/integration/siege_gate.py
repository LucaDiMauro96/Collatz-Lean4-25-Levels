#!/usr/bin/env python3
"""Final non-Lean release gate: cross-check independently generated evidence."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).parent
SOURCE = ROOT / "results/Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean"
CHECKS = ROOT / "checks/release"
REQUIRED = {
    "Nat.popCount",
    "CollatzCarryBarrier.acceleratedStep",
    "CollatzCarryBarrier.acceleratedOrbit",
    "CollatzCarryBarrier.bitIslands",
    "CollatzCarryBarrier.carry_le_two",
    "CollatzCarryBarrier.three_mul_add_one_positional_cut",
    "CollatzCarryBarrier.double_zero_blocks_carry_cascade",
    "CollatzCarryBarrier.double_zero_blocks_carry_cascade_shifted",
    "CollatzCarryBarrier.transitionCount_add_low_bit",
    "CollatzCarryBarrier.weighted_island_potential_correction",
    "CollatzCarryBarrier.barrierPotential",
    "CollatzCarryBarrier.finite_barrier_contraction_below_16384",
    "CollatzCarryBarrier.test_19",
    "CollatzCarryBarrier.test_27",
    "CollatzCarryBarrier.test_850",
    "CollatzCarryBarrier.warning_19_k8",
    "CollatzCarryBarrier.warning_35_k3",
    "CollatzCarryBarrier.warning_850_k3",
    "CollatzCarryBarrier.standardStep",
    "CollatzCarryBarrier.standardOrbit",
    "CollatzCarryBarrier.AcceleratedCollatzConjecture",
    "CollatzCarryBarrier.StandardCollatzConjecture",
    "CollatzCarryBarrier.UniformNegativeDrift",
    "CollatzCarryBarrier.collatzConjectures_of_barrierPotentialDrift",
}


def load(path: Path):
    return json.loads(path.read_text())


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    source = load(CHECKS / "source-summary.json")
    axioms = load(CHECKS / "axioms-summary.json")
    chunks = load(CHECKS / "chunk-structure.json")
    integration = load(ROOT / "results/integration-manifest.json")
    declarations = load(CHECKS / "declarations.json")
    names = {row["name"] for row in declarations["declarations"]}
    missing = sorted(REQUIRED - names)
    assert not missing, f"missing required declarations: {missing}"
    assert source["imports"] == ["Mathlib"] and source["warningAsError"] is True
    assert source["forbidden_constructs"] == {} and source["custom_axioms"] == []
    assert source["public_declarations"] == 352
    assert source["private_declarations"] == 0
    assert source["apostrophe_declarations"] == []
    assert len(source["attributed_declarations"]) == 5
    assert all(row["attributes"] == ["simp"]
               for row in source["attributed_declarations"])
    assert axioms["coverage"] == "352/352" and axioms["reports"] == 352
    assert axioms["unexpected_axioms"] == []
    assert set(axioms["allowed_axioms_seen"]) <= {
        "propext", "Classical.choice", "Quot.sound"}
    assert chunks["coverage"] == {
        "first": 3, "past_last": 16384, "entries": 16381,
        "contiguous_without_overlap": True}
    assert chunks["chunks"] == 127
    assert chunks["chunk_size_histogram"] == {"128": 2, "129": 125}
    assert chunks["ordinary_chunk_decide_proofs"] == 127
    assert chunks["global_decide_in_composition_or_final_theorem"] is False
    assert chunks["other_decide_token_counts"] == {
        "acceleratedStep_pos": 2, "checkChunk": 1, "test_19": 1,
        "test_27": 1, "test_850": 1, "warning_19_k8": 1,
        "warning_35_k3": 1, "warning_850_k3": 1}
    assert chunks["source_sha256"] == integration["output_sha256"] == sha(SOURCE)
    for log_name in ("build.log", "axioms.log"):
        log = (CHECKS / log_name).read_text()
        assert not re.search(r"(^|\s)(warning|error)(\[|:)", log), log_name
        assert "sorryAx" not in log, log_name
    replay = (CHECKS / "replay.log").read_text()
    assert "PASS axioms: 352/352" in replay
    assert "PASS compile: zero errors/warnings" in replay
    timing = (CHECKS / "verify.time").read_text().strip()
    assert re.fullmatch(r"verify_wall=\d+\.\d+ maxrss_kb=\d+", timing), timing

    auxiliary = {}
    for name in ("positional-cut-final", "double-zero-final", "closure", "islands",
                 "finite-contraction", "certificate-api", "cascade-counterexample",
                 "semantics-obstructions"):
        report = load(ROOT / "checks" / name / "axioms-summary.json")
        assert report["coverage"] == f"{report['declarations']}/{report['declarations']}"
        assert report["unexpected_axioms"] == []
        auxiliary[name] = report["coverage"]

    report = {
        "result": "SIEGE PASS",
        "source": str(SOURCE.relative_to(ROOT)),
        "source_sha256": sha(SOURCE),
        "release_notes_sha256": sha(ROOT / "results/README.md"),
        "lean_public_declarations": 352,
        "axiom_coverage": "352/352",
        "allowed_axioms_only": ["propext", "Classical.choice", "Quot.sound"],
        "chunks": {"count": 127, "sizes": {"128": 2, "129": 125},
                   "entries": 16381, "ordinary_decide_proofs": 127},
        "required_declarations_present": len(REQUIRED),
        "diagnostic_free_logs": ["build.log", "axioms.log"],
        "timing": timing,
        "auxiliary_axiom_coverage": auxiliary,
    }
    (CHECKS / "siege-gate.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
