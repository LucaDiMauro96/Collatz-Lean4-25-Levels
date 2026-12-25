#!/usr/bin/env python3
"""Integration spot check on named extremal trajectories (not the full G audit)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

EXPECTED = {
    27: (59, 23),
    703: (81, 628),
    1407: (81, 1256),
    1055: (80, 628),
    2111: (80, 1256),
}


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def first_drop_and_prefixes(n: int) -> tuple[int, int, list[dict]]:
    x, odds, correction = n, 0, 0
    rows = []
    first = None
    cap = 12 * n.bit_length()
    for k in range(cap + 1):
        left = 2**k * x
        right = 3**odds * n + correction
        assert left == right, (n, k, left, right)
        assert correction + 2**k <= 2**(k - odds) * 3**odds, (n, k)
        assert correction <= (3**odds - 2**odds) * 2**(k - odds), (n, k)
        assert (0 < correction) == (0 < odds), (n, k)
        rows.append({"k": k, "orbit": x, "S": odds, "C": correction})
        if k >= 1 and x < n:
            first = k
            break
        if k == cap:
            break
        odd = x % 2 == 1
        if odd:
            correction = 3 * correction + 2**k
            odds += 1
        x = step(x)
    assert first is not None, (n, cap)
    assert all(row["orbit"] >= n for row in rows[1:-1])
    assert rows[-1]["orbit"] < n
    return first, rows[-1]["orbit"], rows


def main() -> None:
    output = []
    for n, expected in EXPECTED.items():
        first, value, rows = first_drop_and_prefixes(n)
        assert (first, value) == expected, (n, first, value)
        assert first <= 12 * n.bit_length()
        output.append({"n": n, "size": n.bit_length(), "window": 12 * n.bit_length(),
                       "firstDrop": first, "dropValue": value, "prefixes": rows})
        print(f"n={n} firstDrop={first} value={value} size={n.bit_length()} "
              f"window={12*n.bit_length()} affine/bound prefixes={len(rows)} PASS")
    assert output[0]["firstDrop"] < output[1]["firstDrop"]
    print("n27 earliest 59: PASS")
    print("n27 maximum on 3<=n<4096: REFUTED by n=703 with firstDrop 81")
    print("total exact affine/additive-bound/subtractive-bound/positivity rows:",
          sum(len(row["prefixes"]) for row in output))
    encoded = (json.dumps(output, sort_keys=True, separators=(",", ":")) + "\n").encode()
    path = Path("checks/extremal-prefixes.json")
    path.write_bytes(encoded)
    print("data=checks/extremal-prefixes.json")
    print("sha256=", hashlib.sha256(encoded).hexdigest(), sep="")
    print("scope=named spot checks only; no full finite maximum proof and no Lean invocation")


if __name__ == "__main__":
    main()
