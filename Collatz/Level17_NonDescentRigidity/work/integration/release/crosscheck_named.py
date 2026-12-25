#!/usr/bin/env python3
"""Cross-check m6's named-prefix JSON against D and G read-only exports."""
from __future__ import annotations

import csv
import json
from pathlib import Path

BASE = Path("..")
MINE = json.loads(Path("checks/extremal-prefixes.json").read_text())


def rows(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as handle:
        return list(csv.DictReader(handle))


def main() -> None:
    mine = {entry["n"]: entry for entry in MINE}
    d_census = {int(row["n"]): row for row in rows(BASE / "m4/generated/first_descent_3_4095.csv")}
    g_census = {int(row["n"]): row for row in rows(BASE / "m8/data/first_drop.csv")}
    for n, entry in mine.items():
        final = entry["prefixes"][-1]
        d, g = d_census[n], g_census[n]
        assert entry["firstDrop"] == int(d["first_j"]) == int(g["first_drop"])
        assert entry["dropValue"] == int(d["drop_value"]) == int(g["drop_value"])
        assert entry["size"] == int(d["nat_size"]) == int(g["nat_size"])
        assert entry["window"] == int(d["bound_12_size"]) == int(g["drop_bound"])
        assert final["S"] == int(d["odds"]) == int(g["cycle_odds"])
        assert final["C"] == int(d["correction"]) == int(g["correction"])
        print(f"census n={n}: D=G=m6 all exported fields PASS")

    compared = 0
    for n, filename in ((27, "trajectory_27.csv"), (703, "extremal_703.csv"),
                        (1407, "extremal_1407.csv")):
        expected = mine[n]["prefixes"]
        d_rows = [row for row in rows(BASE / "m4/generated" / filename) if int(row["n"]) == n]
        g_rows = [row for row in rows(BASE / "m8/data/extremal_trajectories.csv")
                  if int(row["n"]) == n]
        assert len(expected) == len(d_rows) == len(g_rows)
        for own, d, g in zip(expected, d_rows, g_rows):
            assert own["k"] == int(d["k"]) == int(g["k"])
            assert own["orbit"] == int(d["orbit"]) == int(g["orbit"])
            assert own["S"] == int(d["odds"]) == int(g["cycle_odds"])
            assert own["C"] == int(d["correction"]) == int(g["correction"])
            compared += 1
        print(f"prefixes n={n}: {len(expected)} rows D=G=m6 PASS")
    assert compared == 224
    print("PASS: five final census rows and all 224 named extremal prefixes agree")
    print("scope=cross-check only; no Lean/Lake invocation and no independent full-range rerun")


if __name__ == "__main__":
    main()
