#!/usr/bin/env python3
"""Direct-orbit audit, independent of the inverse-prefix dynamic program."""
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / ".ultramath/smy1f466l/m8"


def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def odds(n, k):
    total = 0
    for _ in range(k):
        total += n & 1
        n = step(n)
    return total


def min_growth(k):
    s = 0
    while 3 ** s < 2 ** k:
        s += 1
    return s


computed = {}
decompositions = {}
empty = []
for k in range(13):
    threshold = min_growth(k)
    rebel = [x for x in range(1 << k) if odds(x, k) >= threshold]
    assert len(rebel) == (1 if k == 0 else 0) + sum(
        len([x for x in range(1 << (L - 1), 1 << L) if odds(x, k) >= threshold])
        for L in range(1, k + 1))
    decompositions[k] = len(rebel)
    for L in range(1, k + 1):
        rows = [x for x in range(1 << (L - 1), 1 << L) if odds(x, k) >= threshold]
        computed[L, k] = len(rows)
        if not rows:
            empty.append((L, k))

with (SOURCE / "shell_rebel_counts.tsv").open() as handle:
    expected = {(int(row["L"]), int(row["k"])): int(row["count"])
                for row in csv.DictReader(handle, delimiter="\t")}
assert computed == expected, (computed, expected)
with (SOURCE / "empty_pairs.tsv").open() as handle:
    expected_empty = [(int(row["L"]), int(row["k"])) for row in csv.DictReader(handle, delimiter="\t")]
assert empty == expected_empty, (empty, expected_empty)
assert decompositions == {0: 1, 1: 1, 2: 1, 3: 4, 4: 5, 5: 6, 6: 22,
                          7: 29, 8: 37, 9: 130, 10: 176, 11: 562, 12: 794}
result = {"status": "PASS", "method": "direct acceleratedStep only",
          "pairs": len(computed), "empty_pairs": len(empty),
          "residues_checked": sum(1 << k for k in range(13)),
          "rebel_counts": decompositions}
out = ROOT / "Collatz/Level20_FiniteSupportTruncation/work/direct_count_audit.json"
out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps(result, indent=2, sort_keys=True))
