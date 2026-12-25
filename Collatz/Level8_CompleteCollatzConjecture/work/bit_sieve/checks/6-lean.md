# Lean verification for claim #6

Environment: Lean 4.33.1, the project-pinned Mathlib, from the repository root.

The following checks were run against the actual project source `Collatz/Level8_CompleteCollatzConjecture/CollatzBitRunSieve.lean` (1341 lines, SHA-256 `efa209b5411688c6dfed9cdcfd3fb54dd9ef4ba49958eeb6855698174e2893cc`).

```bash
lake env lean -DwarningAsError=true \
  Collatz/Level8_CompleteCollatzConjecture/CollatzBitRunSieve.lean
lake build Collatz
lake build
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/generate_axioms.py
lake env lean -DwarningAsError=true \
  Collatz/Level8_CompleteCollatzConjecture/checks/bit_sieve/Axioms.lean
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/check_axioms.py
python3 Collatz/Level8_CompleteCollatzConjecture/work/bit_sieve/audit_source.py
```

Results:

- direct module elaboration: exit 0, no errors or warnings, 57.14 seconds;
- `lake build Collatz`: exit 0, 8715 jobs;
- full `lake build`: exit 0, 8727 jobs;
- axiom audit: exit 0, 141/141 named public declarations, zero private declarations;
- only `propext`, `Classical.choice`, and `Quot.sound` occur;
- the audit explicitly includes `@[simp] theorem acceleratedOrbit_zero` and the apostrophe declaration `acceleratedOrbit_succ'`;
- source policy: sole `import Mathlib`, `warningAsError` enabled, zero `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, or custom axioms after stripping nested comments;
- exactly one definition each of `acceleratedStep` and `acceleratedOrbit`.

The generated audit imports the Lake-built release module rather than duplicating its source. Logs and timing files are in `Collatz/Level8_CompleteCollatzConjecture/checks/bit_sieve/`.

No `sorryAx` or nonstandard axiom occurs. The statements were compared separately with the requested finite and conditional claims; a clean axiom list alone is not treated as source fidelity.
