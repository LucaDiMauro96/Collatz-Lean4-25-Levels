# Siege gate

## Literal objective

**REFUTED.** This is not a release of the requested universal even-step laws,
odd-run `+2`, unadjusted `e`-step/block potential identities, or `c = 12`.
The negations are Lean theorems in the two standalone modules.

## Admitted proof statuses

- **PROVED** means a declaration occurs in a standalone source file and its
  axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.
- **CONDITIONAL** means the theorem takes the stated global premise as an
  argument. No finite-range theorem is accepted as that premise.
- **REFUTED** means a kernel-checked negation or explicit numerical
  counterexample is present.
- **EXTERNAL** means exact numerical/source data, not a Lean theorem.
- **NOT_YET** means no proof or refutation is claimed.

The following remain **NOT_YET**:

1. deriving Level 12's weighted linear-window drift predicate from the global
   barrier-potential bounded-drop premise (same-time reuse is refuted, but the
   general implication is unresolved);
2. a general Lean proof of the non-divisibility cross-cut merge correction;
3. any global finite-constant drift theorem and any unconditional Collatz
   convergence theorem.

## Required artifacts

Main module:

- `CollatzBarrierDynamics.lean` and `../../checks/build.log` relative to this
  directory's member root layout;
- `source-summary.json` and `axioms-summary.json`: 418 public declarations,
  418 reports, no missing target, attributes `simp` and `reducible`, and no
  apostrophe names. This single module contains the finite and revised block
  potential-sign theorems.

Optional finite provenance module:

- `FiniteC13.lean`, its origin hash, append-only reports, and the explicit
  `finite_c13_isLeast` extension;
- `finite-structure.json`: 256 chunks of 253–256 entries, ordered complete
  dispatch, 65,533 independently replayed earliest witnesses, failure set
  `[31]` for `c = 12`, least constant 13;
- a successful **local** compile log covering all 271 public declarations and
  all 271 axiom targets. The origin compile log alone does not cover the new
  least-constant extension.

No gate accepts `sorryAx`, an error/warning diagnostic, `native_decide`, an
unapproved option, a custom axiom, or a kernel-skip setting.

## Reproduction

From `.ultramath/smy04kdb7/m4/`:

```bash
python3 assemble.py
python3 audit_release.py
python3 independent_audit.py
python3 audit_finite_certificate.py
python3 data/audit_blocks.py
python3 siege_gate.py
```

The shell script `verify_main.sh` performs the required combined high-resource main compile.
`verify_finite.sh` optionally replays the separate finite provenance copy and
records the source hash and timing. Neither script invokes Lake or builds the
project. A finite replay is run only when no other Lean process is active.
