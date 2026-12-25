# Recomputation check of entry #11

All numerical audits use exact Python integers and none invokes Lean/Lake.

## Coordinator arithmetic audit

`work/audit_arithmetic.py` reports PASS:

- 8,385 exact affine identities and 8,385 weighted odd-sum identities;
- 8,385 cross-multiplied cap checks;
- 4,102 odd-last lower bounds and 191 all-even prefix freezes;
- 263,343 exact critical-threshold checks;
- 22 cyclotomic identities for $3\le k\le24$.

The audit also checks the frozen even-tail identity and the fact that the $n=1$ example is not a minimal counterexample; it is not used to refute the literal conditional theorem.

## Direction A and even-tail audits

- 2,665 weighted-sum identities, 25,431 strict odd-count invariants, 13,137 old-term updates, 2,665 cap pairs, 1,277 odd-last bounds and 1,138 even-tail double freezes;
- 2,376 base even-tail cases and 626 genuine even-tail cases, including the distinct base-time/scaled and tail-end/unscaled criteria;
- 4,815 affine identities, 3,321 strict descent equivalences and 1,518 natural-gap lower bounds for the NoCompWindow reduction;
- 218 generic odd-base congruence lifts and all 8,191 words with 16,382 snoc extensions.

## Finite maxima

The independent enumeration computes every Boolean word through length 12 and checks the exact critical threshold from both sides. All 13 joint maxima agree with the Lean certificates. In particular, `maxWordMetrics 12 = (65888,35)`, restricted to non-rebel words. The rejected all-word value 527345 is not used.

## Finite reachability

The existing Level 22 audit remains available: all 4096 starts by two methods, 24,571 boundary comparisons, maximum first accelerated time 150 uniquely at 3711. The Level 23 proof reuses the 16 kernel certificates rather than rerunning a monolithic search.

These are finite computations only. They do not prove FSNT, NoCompensatedDropWindow, their conjunction, or unconditional Collatz.
