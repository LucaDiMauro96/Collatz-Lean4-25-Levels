#!/usr/bin/env python3
"""Adversarial small-block potential-sign audit; external evidence only."""
from pathlib import Path
import json

RESIDUE = {
    (1, 1): 1, (1, 2): 3, (1, 3): 3, (1, 4): 11,
    (2, 1): 1, (2, 2): 1, (2, 3): 1, (2, 4): 9,
    (3, 1): 1, (3, 2): 3, (3, 3): 3, (3, 4): 3,
    (4, 1): 1, (4, 2): 1, (4, 3): 1, (4, 4): 1,
}


def pop_count(n):
    return n.bit_count()


def islands(n):
    return pop_count(n ^ (n >> 1))


def potential(n):
    return n.bit_length() + pop_count(n) + islands(n)


def main():
    report = {"scope": "m<=100000 exact scan, not a Lean proof", "blocks": {}}
    for r in range(1, 5):
        for e in range(1, 5):
            residue = RESIDUE[r, e]
            examples = {}
            checked = 0
            for m in range(1, 100001):
                block = 3 ** r * m - 1
                if block % (2 ** e):
                    continue
                assert m % (2 ** e) == residue
                q = block // (2 ** e)
                n = 2 ** r * m - 1
                assert potential(q) + e + q % 2 == potential(block)
                difference = potential(q) - potential(n)
                sign = (difference > 0) - (difference < 0)
                examples.setdefault(str(sign), {"m": m, "q": q, "n": n, "difference": difference})
                checked += 1
            report["blocks"][f"{r},{e}"] = {
                "residue": residue,
                "checked": checked,
                "signs": sorted(map(int, examples)),
                "examples": examples,
            }
    path = Path(__file__).resolve().parents[1] / "work/small_block_signs.json"
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
