#!/usr/bin/env python3
"""Independent exact-integer checks for integration anchors (not finite-range closure)."""
from __future__ import annotations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def pop_count(n: int) -> int:
    return n.bit_count()


def islands(n: int) -> int:
    return pop_count(n ^ (n >> 1))


def potential(n: int) -> int:
    return n.bit_length() + pop_count(n) + islands(n)


def accelerated_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def standard_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def orbit(step, n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def double_zero(n: int, p: int) -> bool:
    return (n // 2**p) % 4 == 0


def main() -> None:
    even = {}
    for n in (2, 6):
        even[str(n)] = {
            "islands": islands(n),
            "after": islands(accelerated_step(n)),
            "potential": potential(n),
            "potentialAfter": potential(accelerated_step(n)),
            "actualDrop": potential(n) - potential(accelerated_step(n)),
        }
    assert even["2"] == {"islands": 2, "after": 1, "potential": 5, "potentialAfter": 3, "actualDrop": 2}
    assert even["6"]["actualDrop"] == 2

    odd_run = []
    for r, m in ((1, 1), (1, 3), (2, 1), (2, 3), (2, 5), (3, 7)):
        n = 2**r * m - 1
        difference = islands(n) - islands(m - 1)
        odd_run.append({"r": r, "m": m, "n": n, "difference": difference})
        assert difference == 1

    odd_run_full_checks = 0
    for n in range(1, 65536, 2):
        x = n + 1
        r = 0
        while x % 2 == 0:
            r += 1
            x //= 2
        m = x
        assert m % 2 == 1 and n == 2**r * m - 1
        assert islands(n) == islands(m - 1) + 1
        assert pop_count(n) == pop_count(m - 1) + r
        assert n.bit_length() == (m - 1).bit_length() + r
        assert potential(n) == potential(m - 1) + 2 * r + 1
        odd_run_full_checks += 1

    even_law_checks = 0
    for n in range(2, 65536, 2):
        q = n // 2
        assert islands(q) + q % 2 == islands(n)
        assert potential(q) + 1 + q % 2 == potential(n)
        if n % 4 == 0:
            assert potential(q) + 1 == potential(n)
        else:
            assert n % 4 == 2 and potential(q) + 2 == potential(n)
        even_law_checks += 1

    block_orbit_checks = 0
    for r in range(8):
        for m in range(41):
            start = max(2**r * m - 1, 0)
            middle = max(3**r * m - 1, 0)
            assert orbit(accelerated_step, start, r) == middle
            block_orbit_checks += 1
            for e in range(5):
                if middle % 2**e == 0:
                    assert orbit(accelerated_step, start, r + e) == middle // 2**e
                    block_orbit_checks += 1

    residue_table = {
        (1, 1): 1, (1, 2): 3, (1, 3): 3, (1, 4): 11,
        (2, 1): 1, (2, 2): 1, (2, 3): 1, (2, 4): 9,
        (3, 1): 1, (3, 2): 3, (3, 3): 3, (3, 4): 3,
        (4, 1): 1, (4, 2): 1, (4, 3): 1, (4, 4): 1,
    }
    small_block_checks = 0
    for (r, e), residue in residue_table.items():
        for m in range(1, 257):
            middle = 3**r * m - 1
            assert (middle % 2**e == 0) == (m % 2**e == residue)
            small_block_checks += 1

    double_zero_checks = 0
    for n in range(256):
        for p in range(7):
            assert double_zero(n // 2, p) == double_zero(n, p + 1)
            assert double_zero(n, p) == (((n >> p) & 1) == 0 and ((n >> (p + 1)) & 1) == 0)
            double_zero_checks += 1
        assert (n % 8 == 0) == (double_zero(n, 0) and double_zero(n, 1))
        double_zero_checks += 1

    assert orbit(accelerated_step, 27, 3) == 31
    assert potential(27) == 12 and potential(31) == 11
    assert (27 .bit_length(), pop_count(27)) == (5, 4)
    assert (31 .bit_length(), pop_count(31)) == (5, 5)

    trajectory31 = [orbit(accelerated_step, 31, k) for k in range(63)]
    drops = [k for k in range(1, 62) if potential(trajectory31[k]) < potential(31)]
    assert drops == []
    assert trajectory31[62] == 10 and potential(31) == 11 and potential(10) == 10

    simulation_checks = 0
    for n in range(1, 65):
        accelerated = n
        standard_time = 0
        for k in range(26):
            assert orbit(standard_step, n, standard_time) == accelerated
            simulation_checks += 1
            if k < 25:
                standard_time += 1 if accelerated % 2 == 0 else 2
                accelerated = accelerated_step(accelerated)
    assert simulation_checks == 1664

    unadjusted_e_step = []
    for n, e in ((2, 1), (6, 1), (12, 2)):
        row = {
            "n": n,
            "e": e,
            "lhs": potential(n // 2**e) + e,
            "rhs": potential(n),
            "correctedLhs": potential(n // 2**e) + e + (n // 2**e) % 2,
        }
        assert row["lhs"] != row["rhs"] and row["correctedLhs"] == row["rhs"]
        unadjusted_e_step.append(row)

    result = {
        "scope": "independent integration checks; finite computations imply no global drift or convergence",
        "definitions": "Python arbitrary-precision ints; bit_length/bit_count; XOR and right shift",
        "evenCounterexamples": even,
        "oddRunRequestedPlusTwoFailures": odd_run,
        "oddRunFull": {"oddStartsBelow65536": odd_run_full_checks, "allFourIdentitiesExact": True},
        "evenLawFull": {"positiveEvenStartsBelow65536": even_law_checks, "allExact": True},
        "blockOrbit": {"checks": block_orbit_checks, "range": "r=0..7, m=0..40, e=0..4 when divisible", "allExact": True},
        "smallBlockResidues": {"checks": small_block_checks, "range": "all 16 rows, positive m=1..256", "allExact": True},
        "doubleZero": {"checks": double_zero_checks, "range": "n=0..255, p=0..6 plus mod-eight checks", "allExact": True},
        "level12SameWitnessObstruction": {
            "n": 27, "k": 3, "orbit": 31,
            "barrierPotential": [12, 11], "size": [5, 5], "popCount": [4, 5],
            "consequence": "every alpha,beta with beta>=1 rises at this same time; no global implication refuted",
        },
        "n31": {
            "size": 31 .bit_length(),
            "initialPotential": potential(31),
            "dropTimesThrough61": drops,
            "earliestDrop": 62,
            "orbitAt62": trajectory31[62],
            "potentialAt62": potential(trajectory31[62]),
            "localConsequence": "c=12 fails; any locally valid integer c is at least 13",
        },
        "standardSimulation": {"starts": "1..64", "timesPerStart": "0..25", "checks": simulation_checks, "allExact": True},
        "excludedUnadjustedEStepLaw": unadjusted_e_step,
    }
    (ROOT / "data").mkdir(exist_ok=True)
    (ROOT / "data/integration-numerical.json").write_text(json.dumps(result, indent=2) + "\n")
    (ROOT / "checks/independent-numerical.log").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
