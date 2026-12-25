# Structural repair — Lean check

PASS. Added `sixteenStepDescentCertificate_2`, `smallDescentCertificate_2`, refutations at cutoffs 0 and 1, and the corresponding `_2` closures. The exact least cutoff for the existential certificate is 2; the fixed-times 8/16 non-descent statement retains sharp cutoff 3.

Both `highOddDensity16_of_acceleratedCollatz` and `literalHighOddDensity16_of_acceleratedCollatz` now hold at every cutoff, without `1 < N₀`. The `_any_cutoff` alias is present in Bridge and canonical namespaces. Valid certificates and closures at cutoff 3 are preserved.

Verification:

- component assembled and direct module elaboration — exit 0 in 1:43.55, zero warnings;
- final full `lake build` — 8731 jobs, exit 0 in 1:46.27;
- regenerated public audit — 548/548 reports, only `propext`, `Classical.choice`, `Quot.sound`;
- independent reviewer `Probe.lean` replayed — tree/literal cutoffs and standard-only axioms.

No `sorry`, `admit`, `native_decide`, custom axiom, or `sorryAx`.
