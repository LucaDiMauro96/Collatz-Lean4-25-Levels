# Recomputation check of entry #9

The independent Python audits were rerun with exact arbitrary-precision integers. None invokes Lean/Lake and none is treated as a substitute for the kernel certificates.

## Hitting times

`audit_finite_certificate.py` was run once to regenerate and once with `--check`; the JSON and 4096-row CSV are byte-identical across generations.

- all 4096 starts checked by direct accelerated iteration and grouped ordinary Collatz steps;
- 24,571 fused/direct boundary comparisons;
- maximum first accelerated hitting time 150, uniquely at 3711;
- failure at the List.range bound 150 (times through 149) exactly at 3711;
- 209,867 total fused scan checks at the successful bound;
- maximum orbit value through first hit 638,468;
- first-time uint16-little-endian table SHA-256 `b66b0b76b22592c89319cc1967c171200b2aaf7c32d684586c40e37f0bb62530`.

## Gauss and shell tables

`audit_finite.py` independently checks literal `Nat.gcdA` orientation, modular inverses, chronological parity reconstruction and complete shell data. It confirms all 78 entries against the sealed sources: 30 zero and 48 nonzero. Low cutoffs are sharp: positive before `(2,4),(3,7),(4,8)` and zero from those cutoffs through 12. All 36 high-shell pairs `5≤L≤k≤12` are positive. The optional cutoff 13 is explicitly only vacuous.

`audit_integrated.py` on the installed module reports `PASS_STATIC_AND_EXACT_DATA_ONLY`: sole import, 16 exact chunks, all required theorem names, no forbidden constructs or monolithic universe enumeration, and no global/joint consistency declaration.

## Other exact audits

- Direction A: 16,705 affine/growth checks, 3,631 non-drop compensation checks and 67,578 finite cutoff cases.
- Direction B: 1,161 orbit/affine/Gauss/shell checks and all 8,191 Gauss round trips through length 12.
- Semantic core: 6,425 affine prefixes, 4,623 Gauss reconstructions and 2,047 canonical realizations; provenance matches the sealed sources modulo the required `abbrev` changes.
- Bridge audit: the regenerated manifest is byte-identical and lists no asserted open premise.

The computations are finite evidence only. They do not establish global NonTrapping, global OscillatingNonCompensation, their conjunction, or unconditional Collatz.
