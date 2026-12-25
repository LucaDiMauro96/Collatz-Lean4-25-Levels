# Model reading of claim #6

I did not write the integrated candidate; this is a reading of the swarm submission and the project copy.

- **Odd-prefix quantifiers:** the hypothesis covers positions `0,…,r-1`, not the endpoint. The induction handles `r=0` and `n=0`; positivity of the multiplier is proved, not assumed. The two next-even formulations are not confused with the false assertion that every maximal odd run has length `Nat.size n`.
- **Modulo-four cases:** residue 0 uses two halvings, residue 2 one, and residue 1 an odd step followed by a halving. Lower bounds 4, 5, and 6 are present where needed. The `n=5` counterexample blocks the false strict-size version. The minimal-counterexample theorem concerns eventual unbounded-time size descent and correctly appends witnesses.
- **Finite coverage:** descent chunks cover all 4093 inputs `3≤n<4096`; arrival chunks cover all 4095 inputs `1≤n<4096`. Search indices are respectively `1..88` and `0..150`. Time zero is allowed only for arrival, as required at `n=1`.
- **Corrections:** 60 is refuted at 27; 87 is refuted as a replacement for 88 at 2223. The word “first” for 27/65 is supported by the independent exhaustive computation, not by the standalone time-65 Lean equality alone.
- **Window/Carry:** both implications were read. The reverse implication handles smaller iterates 1 and 2 explicitly and uniformizes over finitely many inputs of each size. Neither global predicate is inhabited.
- **Scope:** no declaration asserts global Collatz, global constant window 88, or a finite certificate outside its stated range.

No logical gap found. Proof status is checked separately by Lean and by the independent computation.
