#!/usr/bin/env python3
"""Independent structural audit: list transitions vs canonical Nat operations."""
import hashlib
import json
from pathlib import Path

LIMIT = 1_000_000


def bits_list(n):
    out = []
    while n:
        out.append(n & 1)
        n //= 2
    return out


def list_measures(n):
    bits = bits_list(n)
    pop = sum(bits)
    transitions = sum(a != b for a, b in zip(bits, bits[1:] + [0]))
    internal_00 = [p for p in range(len(bits) - 1)
                   if bits[p] == 0 and bits[p + 1] == 0]
    return bits, len(bits), pop, len(bits) - pop, transitions, internal_00


def canonical(n):
    size = n.bit_length()
    pop = n.bit_count()
    return size, pop, size - pop, (n ^ (n >> 1)).bit_count()


failures = []
max_pop_slack = [-1, -1]
max_zero_slack = [-1, -1]
pigeon_witnesses = 0
for n in range(LIMIT):
    bits, size_l, pop_l, zero_l, islands_l, barriers = list_measures(n)
    size, pop, zero, islands = canonical(n)
    if (size_l, pop_l, zero_l, islands_l) != (size, pop, zero, islands):
        failures.append({"n": n, "kind": "semantics"})
        continue
    low = n & 1
    if islands + low > 2 * pop:
        failures.append({"n": n, "kind": "pop_bound"})
    if islands > 2 * zero + low or islands > 2 * zero + 1:
        failures.append({"n": n, "kind": "zero_bound"})
    if n and zero >= islands:
        if not barriers:
            failures.append({"n": n, "kind": "strong_pigeonhole"})
        else:
            pigeon_witnesses += 1
            assert all(((n >> p) & 3) == 0 for p in barriers)
    max_pop_slack = max(max_pop_slack, [2 * pop - islands - low, n])
    max_zero_slack = max(max_zero_slack, [2 * zero + low - islands, n])

rows = []
for n in [0, 1, 2, 3, 4, 5, 8, 10, 21, 42, 1023, 1024, 170, 341]:
    bits, size, pop, zero, islands, barriers = list_measures(n)
    rows.append({"n": n, "bits_lsb_first": bits, "size": size,
                 "popCount": pop, "zeroBits": zero, "bitIslands": islands,
                 "internal_double_zero_positions": barriers})

summary = {
    "range": [0, LIMIT - 1],
    "count": LIMIT,
    "failures": failures,
    "strong_pigeonhole_premise_count": pigeon_witnesses,
    "sharp_examples": {
        "both_bounds_odd": 21,
        "both_bounds_even": 42,
        "power_of_two": 1024,
        "all_ones": 1023,
    },
    "zero_excludes_strong_pigeonhole": True,
    "external_position_is_vacuous": "n // 2**n.bit_length() == 0 for every n",
    "rows": rows,
}
text = json.dumps(summary, indent=2, sort_keys=True) + "\n"
Path("StructuralAudit.json").write_text(text)
print(text, end="")
print("sha256=" + hashlib.sha256(text.encode()).hexdigest())
