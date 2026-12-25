#!/usr/bin/env python3
"""Check balanced chunks and witness/CSV agreement in the finite Lean certificate."""
from __future__ import annotations

import csv
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PENDING_SOURCE = ROOT / "components/50_FiniteRegCertificate.pending.lean"
LIVE_SOURCE = ROOT / "components/50_FiniteRegCertificate.inc.lean"
SOURCE = LIVE_SOURCE if LIVE_SOURCE.exists() else PENDING_SOURCE
CSV = ROOT / "data/reg_audit/first_drops.csv"


def main() -> None:
    source = SOURCE.read_text(encoding="utf-8")
    rows = list(csv.DictReader(CSV.open(encoding="utf-8")))
    expected = {int(row["n"]): int(row["first_k"]) for row in rows}
    assert sorted(expected) == list(range(3, 65536))

    chunks: dict[int, dict] = {}
    current: dict | None = None
    for line in source.splitlines():
        header = re.match(r"theorem reg_audit_chunk_(\d{3}) :", line)
        if header:
            index = int(header.group(1))
            assert index not in chunks
            current = {"index": index, "witnesses": [], "lines": [line]}
            chunks[index] = current
            continue
        if current is not None:
            current["lines"].append(line)
            interval = re.search(r"Finset\.Icc (\d+) (\d+), RegDropWithin 13", line)
            if interval:
                assert "lo" not in current
                current["lo"], current["hi"] = map(int, interval.groups())
                continue
            witness = re.match(r"\s*· exact ⟨(\d+), by decide, by decide⟩", line)
            if witness:
                current["witnesses"].append(int(witness.group(1)))
                continue
            if line.startswith("theorem finite_reg_c13 "):
                current = None

    assert sorted(chunks) == list(range(256)), (len(chunks), sorted(chunks)[:3], sorted(chunks)[-3:])
    actual: dict[int, int] = {}
    chunk_report = []
    for index in range(256):
        chunk = chunks[index]
        lo = 3 if index == 0 else 256 * index
        hi = 255 if index == 0 else 256 * index + 255
        assert (chunk["lo"], chunk["hi"]) == (lo, hi), (index, chunk.get("lo"), chunk.get("hi"))
        witnesses = chunk["witnesses"]
        assert len(witnesses) == hi - lo + 1
        assert 128 <= len(witnesses) <= 256
        for n, k in zip(range(lo, hi + 1), witnesses, strict=True):
            assert n not in actual
            actual[n] = k
        chunk_report.append({
            "index": index, "lo": lo, "hi": hi, "entries": len(witnesses),
            "sha256": hashlib.sha256("\n".join(chunk["lines"]).encode()).hexdigest(),
        })
    assert actual == expected
    assert sum(item["entries"] for item in chunk_report) == 65533

    dispatch = re.findall(r"exact reg_audit_chunk_(\d{3}) n", source)
    assert list(map(int, dispatch)) == list(range(256))
    forbidden = ["native_decide", "sorry", "admit", "opaque", "unsafe", "partial", "skipKernelTC"]
    assert not [word for word in forbidden if word in source]
    report = {
        "status": "PASS",
        "source": str(SOURCE.relative_to(ROOT)),
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "csv": str(CSV.relative_to(ROOT)),
        "csv_sha256": hashlib.sha256(CSV.read_bytes()).hexdigest(),
        "entries": len(actual),
        "chunks": 256,
        "chunk_sizes": [item["entries"] for item in chunk_report],
        "dispatch_branches": len(dispatch),
        "all_witnesses_equal_independently_regenerated_first_drop_csv": True,
        "ordinary_kernel_witness_form": "exact <k, by decide, by decide>",
        "scope": "Structural/data check only; Lean kernel validity is established separately by the compile log. Earliestness is audited in Python, not inferred from witness existence.",
        "chunk_report": chunk_report,
    }
    out = ROOT / "checks/finite-certificate-structure.json"
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key not in {"chunk_report", "chunk_sizes"}}, indent=2, sort_keys=True))
    print("chunk sizes:", report["chunk_sizes"][:4], "...", report["chunk_sizes"][-4:])


if __name__ == "__main__":
    main()
