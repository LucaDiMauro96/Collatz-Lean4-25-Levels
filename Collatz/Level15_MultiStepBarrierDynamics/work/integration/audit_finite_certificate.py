#!/usr/bin/env python3
"""Audit every finite-certificate witness and its balanced chunk structure."""
from __future__ import annotations
from pathlib import Path
import csv
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "Collatz/Level15_MultiStepBarrierDynamics/FiniteC13.lean"
EXPECTED_ORIGIN_SHA = "8f9012388f47ccc350bba5d3e520971b724db940229bb6aa169432c584c8f1fa"


def potential(n: int) -> int:
    return n.bit_length() + n.bit_count() + (n ^ (n >> 1)).bit_count()


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def main() -> None:
    raw = SOURCE.read_text(encoding="utf-8")
    digest = hashlib.sha256(raw.encode()).hexdigest()
    imports = re.findall(r"(?m)^import\s+(\S+)\s*$", raw)
    assert imports == ["Mathlib"], imports
    for banned in ("sorry", "admit", "native_decide", "opaque", "unsafe", "partial"):
        assert not re.search(rf"\b{banned}\b", raw), banned
    assert not re.search(r"(?m)^\s*axiom\s+", raw)
    assert "debug.skipKernelTC" not in raw
    origin_raw = (ROOT / "components/FiniteC13.origin.lean").read_text(encoding="utf-8")
    assert hashlib.sha256(origin_raw.encode()).hexdigest() == EXPECTED_ORIGIN_SHA
    extension = (ROOT / "components/FiniteC13Least.extension.lean").read_text(encoding="utf-8")
    decl_pattern = re.compile(
        r"(?m)^\s*(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?"
        r"(?:theorem|lemma|def|abbrev|instance)\s+([A-Za-z0-9_.']+)")
    origin_declarations = decl_pattern.findall(origin_raw)
    origin_printed = set(re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)\s*$", origin_raw))
    generated = [name for name in origin_declarations if name not in origin_printed]
    report_addition = ("\n/-! Complete public axiom coverage; proof declarations above are unchanged. -/\n"
                       + "\n".join(f"#print axioms {name}" for name in generated) + "\n")
    expected_raw = origin_raw.rstrip() + "\n" + report_addition + extension
    assert raw == expected_raw, "finite source differs from origin + reports + least-c extension"

    declarations = decl_pattern.findall(raw)
    assert len(declarations) == len(set(declarations))
    printed = set(re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)\s*$", raw))
    missing_prints = sorted(set(declarations) - printed)
    assert not missing_prints, missing_prints
    attributes = sorted(set(re.findall(r"(?m)^\s*@\[([^\n]+)\]", raw)))
    apostrophes = [name for name in declarations if "'" in name]

    starts = list(re.finditer(r"(?m)^theorem audit_chunk_(\d+) :", raw))
    assert len(starts) == 256, len(starts)
    final_pos = raw.index("theorem finite_c13 :")
    witnesses: dict[int, int] = {}
    chunk_rows = []
    for pos, match in enumerate(starts):
        index = int(match.group(1))
        assert index == pos
        end = starts[pos + 1].start() if pos + 1 < len(starts) else final_pos
        block = raw[match.start():end]
        lo = 3 if index == 0 else 256 * index
        hi = 255 if index == 0 else 256 * index + 255
        assert f"∀ n ∈ Finset.Icc {lo} {hi}, DropWithin 13 n" in block, (index, lo, hi)
        ks = [int(x) for x in re.findall(r"· exact ⟨(\d+), by decide, by decide⟩", block)]
        assert len(ks) == hi - lo + 1, (index, len(ks), hi - lo + 1)
        assert 128 <= len(ks) <= 256
        for n, k in zip(range(lo, hi + 1), ks):
            assert n not in witnesses
            witnesses[n] = k
        chunk_rows.append({"chunk": index, "first": lo, "last": hi, "entries": len(ks)})

    dispatch = raw[final_pos:raw.index("theorem finite_c13_sharp", final_pos)]
    used = [int(x) for x in re.findall(r"exact audit_chunk_(\d+)", dispatch)]
    assert used == list(range(256)), (len(used), used[:5], used[-5:])
    assert sorted(witnesses) == list(range(3, 65536))

    csv_rows = {}
    with (ROOT / "data/earliest_drops_3_65535.csv").open(newline="") as handle:
        for row in csv.DictReader(handle):
            csv_rows[int(row["n"])] = row
    assert sorted(csv_rows) == list(range(3, 65536))

    c12_failures = []
    max_k = -1
    max_k_ns = []
    max_ratio_n = -1
    max_ratio_num = -1
    max_ratio_den = 1
    for n in range(3, 65536):
        k = witnesses[n]
        p0 = potential(n)
        x = n
        first = None
        for j in range(1, k + 1):
            x = step(x)
            if first is None and potential(x) < p0:
                first = j
        assert first == k, (n, k, first)
        assert 1 <= k <= 13 * n.bit_length()
        px = potential(x)
        assert px < p0
        row = csv_rows[n]
        expected = [n, n.bit_length(), p0, k, x, px, p0 - px]
        actual = [int(row[key]) for key in
                  ("n", "size", "initial_P", "first_drop_k", "orbit_at_drop", "P_at_drop", "drop_amount")]
        assert actual == expected, (n, actual, expected)
        if k > 12 * n.bit_length():
            c12_failures.append(n)
        if k > max_k:
            max_k, max_k_ns = k, [n]
        elif k == max_k:
            max_k_ns.append(n)
        if k * max_ratio_den > max_ratio_num * n.bit_length():
            max_ratio_n, max_ratio_num, max_ratio_den = n, k, n.bit_length()

    assert c12_failures == [31], c12_failures
    assert max_k == 133 and max_k_ns == [45127], (max_k, max_k_ns)
    assert (max_ratio_n, max_ratio_num, max_ratio_den) == (31, 62, 5)
    least_c = (max_ratio_num + max_ratio_den - 1) // max_ratio_den
    assert least_c == 13

    summary = {
        "source": str(SOURCE.relative_to(ROOT)),
        "sha256": digest,
        "originSourceSha256BeforeGeneratedAxiomReports": EXPECTED_ORIGIN_SHA,
        "imports": imports,
        "publicDeclarationCount": len(declarations),
        "publicAxiomPrintCount": len(printed),
        "missingPublicAxiomPrints": missing_prints,
        "attributes": attributes,
        "apostropheDeclarationNames": apostrophes,
        "originRelationship": "origin + generated axiom reports + finite_c13_isLeast extension",
        "leastConstantExtensionSeparatelyAudited": True,
        "chunks": chunk_rows,
        "chunkCount": len(chunk_rows),
        "chunkSizeMin": min(row["entries"] for row in chunk_rows),
        "chunkSizeMax": max(row["entries"] for row in chunk_rows),
        "dispatchCoversAllChunksInOrder": True,
        "witnessesIndependentlyReplayed": len(witnesses),
        "allWitnessesEarliestAndWithinC13": True,
        "c12Failures": c12_failures,
        "leastIntegerC": least_c,
        "maximumFirstDrop": {"k": max_k, "nValues": max_k_ns},
        "maximumRatio": {"n": max_ratio_n, "k": max_ratio_num, "size": max_ratio_den},
        "scope": "Finite source/data audit only; no global drift or convergence claim",
    }
    (ROOT / "checks/finite-structure.json").write_text(json.dumps(summary, indent=2) + "\n")
    brief = {key: value for key, value in summary.items() if key != "chunks"}
    (ROOT / "checks/finite-structure.log").write_text(json.dumps(brief, indent=2) + "\n")
    print(json.dumps(brief, indent=2))


if __name__ == "__main__":
    main()
