# CollatzBitRunSieve — verification record

## Status

**Siege gate:** `PROVED #6. The argument was checked by: lean, model.` An independent `compute` check also passed.

The autonomous release module is `Collatz/Level8_CompleteCollatzConjecture/CollatzBitRunSieve.lean`.

- Source length: 1341 lines.
- Source SHA-256: `efa209b5411688c6dfed9cdcfd3fb54dd9ef4ba49958eeb6855698174e2893cc`.
- Sole import: `Mathlib`.
- Public declarations and real `#print axioms` reports: **141/141**.
- Private declarations: **0**.
- Allowed axioms observed: `propext`, `Classical.choice`, `Quot.sound`; no others.
- Forbidden constructs after stripping nested comments: zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, or custom `axiom` declarations.
- Definitions of `acceleratedStep` and `acceleratedOrbit`: exactly one each.

At the bit-sieve release, the sealed `CollatzMasterArchitecture.lean` had SHA-256 `a14cff6a4f1366c7234bee98d7dd618f2767e7173ed64a1d45d19159b9f4ef51` and no Level 1–7 source had been edited. A later Group 2 maintenance patch regenerated the master from the updated Levels 4–7 with `work/assemble.py`; its current SHA-256 is `c69ab5fce3b5914740baa9fada1511dbdacb596df6e6400e7520bb111d8a0b30`. The autonomous `CollatzBitRunSieve.lean` and the Lake configuration remain unchanged.

## Corrections to the literal brief

### The constant 60 is false

At `n=27`, no positive accelerated time through 60 gives strict `Nat.size` descent. Ordinary Lean decision proves the negative finite certificate and a descent at time 65. Independent exhaustive computation establishes that 65 is the first descent time.

The corrected certificate proves that every `3≤n<4096` has a positive size-descent time at most **88**. At `n=2223`, no positive time through 87 works, while time 88 lowers size from 12 to 11. Thus 87 cannot replace 88. Independent computation finds the maximum first descent time 88, uniquely at 2223.

Every `1≤n<4096` reaches 1 by accelerated time **150**. Time zero is allowed, as needed at `n=1`. At `n=3711`, no arrival through 149 occurs; independent computation verifies first arrival exactly at 150.

### Residue 1 modulo 4 is not a strict-size case

For `n%4=1` and `n≥5`, two accelerated steps give `(3*n+1)/4<n` and size at most `Nat.size n`. Strict size descent is false at `n=5`: the orbit is `5→8→4`, with sizes `3→4→3`.

The module therefore proves:

- exact value and size identities for residues 0 and 2;
- exact value, strict numerical descent, and size non-increase for residue 1;
- residue 3 from absence of two-step size-or-value descent;
- residue 1 or 3 from absence of two-step size descent alone;
- residue 3 for a numerical-minimal counterexample to eventual, unbounded-time strict size descent.

Neither false literal statement is asserted.

## Proved results and scope

1. **Odd prefixes:** positive multiplier, exact formulas `n+1=2^r*m` and `acceleratedOrbit n r=3^r*m-1`, bounds `2^r≤n+1` and `r≤Nat.size n`, next-even consequences, converse divisibility construction, and Mersenne sharpness.
2. **Modulo-four sieve:** the corrected formulas and minimality consequences above.
3. **Ordinary-kernel finite certificates:** 32 chunks for all 4093 descent inputs and 32 chunks for all 4095 arrival inputs, using fuel-bounded searches and ordinary `decide` only.
4. **Window/Carry architecture:** `(∃W,WindowedBitLengthDescent W)↔CarryOverflowNonPersistence`, with positivity and bounded witnesses retained throughout.
5. **Bounded constant window:** 88 for `3≤n` with `Nat.size n≤12`, equivalently `n<4096`.

The equivalence is global but conditional: neither side is inhabited. The constant-window theorem is finite. Nothing in the module claims Collatz, global size descent, global arrival, or a constant window 88 outside these finite certificates.

## Build and audit commands

Run from the repository root:

```bash
lake env lean -DwarningAsError=true \
  Collatz/Level8_CompleteCollatzConjecture/CollatzBitRunSieve.lean
lake build Collatz
lake build
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/independent_checks.py
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/audit_source.py
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/generate_axioms.py
lake env lean -DwarningAsError=true \
  Collatz/Level8_CompleteCollatzConjecture/checks/bit_sieve/Axioms.lean
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/check_axioms.py
python3 .skill/siege-workflow/scripts/ledger.py gate \
  Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve
```

Observed results:

| Check | Result | Resource/output |
|---|---|---|
| Direct release elaboration | PASS, zero errors/warnings | 57.14 s; maximum RSS 7,585,300 KB |
| `lake build Collatz` | PASS | 8715 jobs; 62.47 s |
| Full `lake build` | PASS | 8727 jobs; 2.71 s after the Collatz build |
| Public axiom audit | PASS | 141/141; only standard axioms |
| Source policy | PASS | Sole Mathlib import; no forbidden constructs |
| Independent Python suite | PASS | All finite ranges and boundary anchors |
| Siege gate | PROVED #6 | Checked by `lean`, `model`, and `compute` |

The original chunked working assembly was also repaired and verified separately: exit 0 in 3.27 seconds, with both finite theorems using only standard axioms. It is not imported by the release module.

## Independent numerical checks

`work/bit_sieve/independent_checks.py` uses ordinary Python arbitrary-precision integers and `bit_length`. It covers all 4093 descent inputs, all 4095 arrival inputs, 8191 odd-prefix instances, modulo-four formulas and lower-boundary cases, and the false 60 bound. Its output is:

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

This computation independently audits the formal claims; it does not replace the Lean kernel proofs and does not extend any claim beyond its finite range.

## Swarm review

Ultramath swarm `smxyfvbck` ended **solved with eight accepted solutions**. The coordinator recompiled all eight submissions with `warningAsError`; the integrated candidate was then copied unchanged into the project and verified again. Independent adversarial review identified both false literal bounds. The separate even-prefix and ordinary/accelerated semantic components were verified but are not dependencies of this release.

## Axiom-table generation

`generate_axioms.py` strips nested comments, records every named public declaration and its source attributes, and emits an audit file importing the actual Lake-built module. `check_axioms.py` requires exact name coverage, rejects duplicates and nonstandard axioms, and checks for forbidden markers. The table below is generated from the real `axioms.log`, not from memory. It includes the `@[simp]` attribute and the apostrophe in `acceleratedOrbit_succ'` explicitly.

<!-- AXIOM_TABLE_START -->
| # | Declaration | Attributes | Kind | Source line | Axioms |
|---:|---|---|---|---:|---|
| 1 | `CollatzBitRunSieve.acceleratedStep` | — | def | 25 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzBitRunSieve.acceleratedOrbit` | — | def | 29 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzBitRunSieve.acceleratedOrbit_zero` | `@[simp]` | theorem | 31 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzBitRunSieve.acceleratedOrbit_succ` | — | theorem | 33 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzBitRunSieve.acceleratedOrbit_succ'` | — | theorem | 37 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzBitRunSieve.acceleratedOrbit_one` | `@[simp]` | theorem | 41 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzBitRunSieve.acceleratedOrbit_two` | — | theorem | 45 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzBitRunSieve.acceleratedStep_of_even` | — | theorem | 49 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzBitRunSieve.acceleratedStep_of_odd` | — | theorem | 53 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzBitRunSieve.acceleratedStep_of_even_mod` | — | theorem | 58 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzBitRunSieve.acceleratedStep_of_odd_mod` | — | theorem | 62 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzBitRunSieve.size_le_twelve_iff_lt_4096` | — | theorem | 67 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzBitRunSieve.two_mul_acceleratedStep_of_odd` | — | theorem | 72 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzBitRunSieve.oddPrefix_data` | — | theorem | 82 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzBitRunSieve.oddPrefix_closedForm` | — | theorem | 131 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzBitRunSieve.oddPrefix_closedForm_pos` | — | theorem | 139 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzBitRunSieve.two_pow_le_add_one_of_oddPrefix` | — | theorem | 147 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzBitRunSieve.oddPrefix_le_size` | — | theorem | 157 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzBitRunSieve.add_one_le_size_of_oddPrefix_through` | — | theorem | 167 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzBitRunSieve.even_of_oddPrefix_of_size_le` | — | theorem | 174 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzBitRunSieve.even_after_oddPrefix_of_eq_size` | — | theorem | 189 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzBitRunSieve.oddPrefix_lt_size_add_one` | — | theorem | 197 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzBitRunSieve.even_of_maximalOddPrefix` | — | theorem | 204 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzBitRunSieve.exists_even_orbit_le_size` | — | theorem | 217 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzBitRunSieve.oddPrefix_of_add_one_eq` | — | theorem | 229 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzBitRunSieve.mersenne_oddPrefix` | — | theorem | 263 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzBitRunSieve.size_two_pow_sub_one` | — | theorem | 270 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzBitRunSieve.mersenne_attains_size_bound` | — | theorem | 287 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzBitRunSieve.size_acceleratedStep_add_one_of_even_pos` | — | theorem | 296 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzBitRunSieve.acceleratedOrbit_two_of_mod_four_eq_zero` | — | theorem | 314 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzBitRunSieve.acceleratedStep_of_mod_four_eq_two` | — | theorem | 323 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzBitRunSieve.acceleratedOrbit_two_of_mod_four_eq_one` | — | theorem | 328 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzBitRunSieve.acceleratedOrbit_two_lt_of_mod_four_eq_one` | — | theorem | 337 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzBitRunSieve.size_acceleratedOrbit_two_le_of_mod_four_eq_one` | — | theorem | 344 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzBitRunSieve.size_acceleratedOrbit_two_add_two_of_mod_four_eq_zero` | — | theorem | 351 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzBitRunSieve.size_acceleratedStep_add_one_of_mod_four_eq_two` | — | theorem | 366 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzBitRunSieve.residue_one_size_descent_counterexample_five` | — | theorem | 373 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzBitRunSieve.residue_one_size_descent_counterexample_thirteen` | — | theorem | 380 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzBitRunSieve.exists_two_step_size_or_value_descent_of_mod_four_ne_three` | — | theorem | 391 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzBitRunSieve.mod_four_eq_three_of_no_two_step_size_or_value_descent` | — | theorem | 410 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzBitRunSieve.mod_four_eq_one_or_three_of_no_two_step_size_descent` | — | theorem | 421 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzBitRunSieve.mod_four_eq_three_of_minimal_eventual_size_descent_counterexample` | — | theorem | 448 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzBitRunSieve.findSizeDescentAux` | — | def | 480 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzBitRunSieve.findSizeDescent` | — | def | 487 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzBitRunSieve.findSizeDescentAux_spec` | — | theorem | 491 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzBitRunSieve.findOneAux` | — | def | 514 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzBitRunSieve.findOne` | — | def | 520 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzBitRunSieve.findOneAux_spec` | — | theorem | 523 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzBitRunSieve.size_descent_search_certificate_00` | — | theorem | 546 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzBitRunSieve.size_descent_search_certificate_01` | — | theorem | 551 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzBitRunSieve.size_descent_search_certificate_02` | — | theorem | 556 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzBitRunSieve.size_descent_search_certificate_03` | — | theorem | 561 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzBitRunSieve.size_descent_search_certificate_04` | — | theorem | 566 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzBitRunSieve.size_descent_search_certificate_05` | — | theorem | 571 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzBitRunSieve.size_descent_search_certificate_06` | — | theorem | 576 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzBitRunSieve.size_descent_search_certificate_07` | — | theorem | 581 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzBitRunSieve.size_descent_search_certificate_08` | — | theorem | 586 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzBitRunSieve.size_descent_search_certificate_09` | — | theorem | 591 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzBitRunSieve.size_descent_search_certificate_10` | — | theorem | 596 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzBitRunSieve.size_descent_search_certificate_11` | — | theorem | 601 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzBitRunSieve.size_descent_search_certificate_12` | — | theorem | 606 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzBitRunSieve.size_descent_search_certificate_13` | — | theorem | 611 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzBitRunSieve.size_descent_search_certificate_14` | — | theorem | 616 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzBitRunSieve.size_descent_search_certificate_15` | — | theorem | 621 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzBitRunSieve.size_descent_search_certificate_16` | — | theorem | 626 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzBitRunSieve.size_descent_search_certificate_17` | — | theorem | 631 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzBitRunSieve.size_descent_search_certificate_18` | — | theorem | 636 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzBitRunSieve.size_descent_search_certificate_19` | — | theorem | 641 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzBitRunSieve.size_descent_search_certificate_20` | — | theorem | 646 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzBitRunSieve.size_descent_search_certificate_21` | — | theorem | 651 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzBitRunSieve.size_descent_search_certificate_22` | — | theorem | 656 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzBitRunSieve.size_descent_search_certificate_23` | — | theorem | 661 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzBitRunSieve.size_descent_search_certificate_24` | — | theorem | 666 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzBitRunSieve.size_descent_search_certificate_25` | — | theorem | 671 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzBitRunSieve.size_descent_search_certificate_26` | — | theorem | 676 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzBitRunSieve.size_descent_search_certificate_27` | — | theorem | 681 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzBitRunSieve.size_descent_search_certificate_28` | — | theorem | 686 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzBitRunSieve.size_descent_search_certificate_29` | — | theorem | 691 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzBitRunSieve.size_descent_search_certificate_30` | — | theorem | 696 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzBitRunSieve.size_descent_search_certificate_31` | — | theorem | 701 | propext, Classical.choice, Quot.sound |
| 81 | `CollatzBitRunSieve.reaches_one_search_certificate_00` | — | theorem | 706 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzBitRunSieve.reaches_one_search_certificate_01` | — | theorem | 711 | propext, Classical.choice, Quot.sound |
| 83 | `CollatzBitRunSieve.reaches_one_search_certificate_02` | — | theorem | 716 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzBitRunSieve.reaches_one_search_certificate_03` | — | theorem | 721 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzBitRunSieve.reaches_one_search_certificate_04` | — | theorem | 726 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzBitRunSieve.reaches_one_search_certificate_05` | — | theorem | 731 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzBitRunSieve.reaches_one_search_certificate_06` | — | theorem | 736 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzBitRunSieve.reaches_one_search_certificate_07` | — | theorem | 741 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzBitRunSieve.reaches_one_search_certificate_08` | — | theorem | 746 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzBitRunSieve.reaches_one_search_certificate_09` | — | theorem | 751 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzBitRunSieve.reaches_one_search_certificate_10` | — | theorem | 756 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzBitRunSieve.reaches_one_search_certificate_11` | — | theorem | 761 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzBitRunSieve.reaches_one_search_certificate_12` | — | theorem | 766 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzBitRunSieve.reaches_one_search_certificate_13` | — | theorem | 771 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzBitRunSieve.reaches_one_search_certificate_14` | — | theorem | 776 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzBitRunSieve.reaches_one_search_certificate_15` | — | theorem | 781 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzBitRunSieve.reaches_one_search_certificate_16` | — | theorem | 786 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzBitRunSieve.reaches_one_search_certificate_17` | — | theorem | 791 | propext, Classical.choice, Quot.sound |
| 99 | `CollatzBitRunSieve.reaches_one_search_certificate_18` | — | theorem | 796 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzBitRunSieve.reaches_one_search_certificate_19` | — | theorem | 801 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzBitRunSieve.reaches_one_search_certificate_20` | — | theorem | 806 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzBitRunSieve.reaches_one_search_certificate_21` | — | theorem | 811 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzBitRunSieve.reaches_one_search_certificate_22` | — | theorem | 816 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzBitRunSieve.reaches_one_search_certificate_23` | — | theorem | 821 | propext, Classical.choice, Quot.sound |
| 105 | `CollatzBitRunSieve.reaches_one_search_certificate_24` | — | theorem | 826 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzBitRunSieve.reaches_one_search_certificate_25` | — | theorem | 831 | propext, Classical.choice, Quot.sound |
| 107 | `CollatzBitRunSieve.reaches_one_search_certificate_26` | — | theorem | 836 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzBitRunSieve.reaches_one_search_certificate_27` | — | theorem | 841 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzBitRunSieve.reaches_one_search_certificate_28` | — | theorem | 846 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzBitRunSieve.reaches_one_search_certificate_29` | — | theorem | 851 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzBitRunSieve.reaches_one_search_certificate_30` | — | theorem | 856 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzBitRunSieve.reaches_one_search_certificate_31` | — | theorem | 861 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzBitRunSieve.size_descent_search_certificate` | — | theorem | 866 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzBitRunSieve.reaches_one_search_certificate` | — | theorem | 968 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzBitRunSieve.exists_size_descent_of_three_le_of_lt_4096` | — | theorem | 1071 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzBitRunSieve.exists_reaches_one_bounded_of_one_le_of_lt_4096` | — | theorem | 1091 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzBitRunSieve.exists_reaches_one_of_one_le_of_lt_4096` | — | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzBitRunSieve.no_size_descent_27_through_60` | — | theorem | 1115 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzBitRunSieve.size_descent_27_at_65` | — | theorem | 1121 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzBitRunSieve.requested_size_descent_60_is_false` | — | theorem | 1126 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzBitRunSieve.no_size_descent_2223_through_87` | — | theorem | 1136 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzBitRunSieve.no_arrival_3711_through_149` | — | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzBitRunSieve.acceleratedOrbit_add` | — | theorem | 1146 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzBitRunSieve.acceleratedStep_pos` | — | theorem | 1152 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzBitRunSieve.acceleratedOrbit_pos` | — | theorem | 1163 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzBitRunSieve.lt_of_size_lt` | — | theorem | 1172 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzBitRunSieve.CarryOverflowNonPersistence` | — | def | 1179 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzBitRunSieve.WindowedBitLengthDescent` | — | def | 1186 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzBitRunSieve.sizeDescent_of_carry` | — | theorem | 1194 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzBitRunSieve.exists_windowed_of_carry` | — | theorem | 1229 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzBitRunSieve.exists_windowed_iff_carry` | — | theorem | 1250 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzBitRunSieve.bounded_window_of_finite_certificate` | — | theorem | 1261 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzBitRunSieve.no_size_descent_27_le_60` | — | theorem | 1271 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzBitRunSieve.descent_27_at_65` | — | theorem | 1282 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzBitRunSieve.no_size_descent_2223_le_87` | — | theorem | 1288 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzBitRunSieve.descent_2223_at_88` | — | theorem | 1298 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzBitRunSieve.not_windowed_87_on_size_le_twelve` | — | theorem | 1303 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzBitRunSieve.not_windowed_60_on_size_le_twelve` | — | theorem | 1311 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzBitRunSieve.window_88_on_size_le_twelve` | — | theorem | 1321 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzBitRunSieve.window_88_below_4096` | — | theorem | 1330 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzBitRunSieve.orbit_27_60` | — | theorem | 1339 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
