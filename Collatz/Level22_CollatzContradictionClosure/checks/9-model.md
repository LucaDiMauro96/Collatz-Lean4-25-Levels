# Independent model check of entry #9

Ultramath run `smy1jwl6f` used `moonshotai/kimi-k3.1-pro`. All eight directions were accepted after coordinator review and appropriate Lean/Python checks; the swarm ended solved.

The final reviewer m8 wrote `NINE_PROOF_REVIEW.md` against `checks/9-proof.md` and the exact installed 383-declaration source, SHA-256 `f815606575a3eb1107439d7f68a328c744a862bc4dfcb3231c5b4ef4813bef32`. Verdict: **NO GAP FOUND**.

The review checks:

- the affine lower bound and the exact cutoff logic of the unconditional dichotomy;
- NonTrapping's size-shell elimination using `k = max K0 K1` and Gauss reconstruction;
- both explicit bridge premises, the `Nat.find` non-descent cases, positive hitting times and the exact final `1 ≤ n` quantifier;
- the 16 ordinary-`decide` fuel certificates, sharp bound 150 at 3711 and the minimal/size consequences;
- the low-shell exclusions and high-shell nonemptiness at `k=12`, including why this refutes every cutoff at most 12;
- the real 383/383 axiom log, 40 key checks, adversarial examples and the reported peak below 13 GB;
- the absence of any assertion of truth, existence, conjunction or joint consistency of the two open premises.

The coordinator also compiled m8's corrected optional 435-declaration complete artifact: zero errors/warnings in 57.26 s, peak 10.027 GB. Its full axiom file compiled in 58.68 s and produced 435/435 reports with only `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`. The earlier isolated-comment parser failure was fixed without changing any declaration. `release_audit.py self-test` and the complete static audit pass.

The optional 52-declaration extension does not alter the installed base or the scope of `9-proof.md`. It does not prove either bridge premise or their joint consistency.
