# Independent computation for claim #6

Command from the project root:

```bash
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/independent_checks.py
```

Exit status: 0. Full output is in `checks/bit_sieve/independent-checks.log` at the Level 8 directory.

The standard-library-only implementation uses Python arbitrary-precision integers and `bit_length`, independently of Lean. It checks:

- all 4093 inputs `3≤n<4096` for first strict size descent at most 88;
- all 4095 inputs `1≤n<4096` for first arrival at 1 at most 150;
- maximum descent 88, uniquely at 2223, and maximum arrival 150, uniquely at 3711;
- first descent 65 at 27 and 62 at 31, including exclusion of every positive time through 60 at 27;
- the exact odd-prefix formula, positivity, and bit bound on 8191 prefix instances;
- exact modulo-four formulas and size identities, the residue-1 counterexamples, and explicit lower-boundary anchors at 0, 1, 2, 4, 5, 6, and 7.

Observed output:

```text
descent maximum = 88; witnesses = [2223]
arrival maximum = 150; witnesses = [3711]
n=27: first descent=65, first arrival=70
n=31: first descent=62, first arrival=67
n=2223: first descent=88, first arrival=116
n=3711: first descent=66, first arrival=150
orbit(27,60)=35, size=6, size(27)=5
residue-one strict-size failures below 4096 = 682; first five = [5, 13, 21, 25, 29]
odd-prefix instances checked = 8191
all independent finite assertions passed
```

This recomputation covers only the stated finite ranges and tested general-lemma instances. It is not a substitute for the Lean proofs.
