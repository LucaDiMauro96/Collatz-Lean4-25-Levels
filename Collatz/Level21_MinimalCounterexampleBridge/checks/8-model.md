# Independent model check of entry #8

The live Ultramath run `smy1hbslf` used `moonshotai/kimi-k3.1-pro`. All eight directions were accepted only after coordinator inspection and appropriate Lean/Python checks.

The final reviewer, m8, replaced its rejected stale-fragment candidate with `INSTALLED_AUDIT.md`, an adversarial review pinned to the exact installed source SHA-256 `675986d3e3faf5a6dcfb13c79b92f816b2d99b7143151b05a83d23b35f492885`. It read `checks/8-proof.md`, `checks/8-lean.md`, `checks/8-compute.md`, the actual declarations and the evidence logs. Its verdict is **NO GAP FOUND** in the A–G scope.

The review covers:

- affine/descent quantifiers, natural-subtraction guards, minimal non-drop and the sound stabilization proof of odd-count divergence;
- the signed `Nat.gcdA` orientation, canonical Gauss bound, modular uniqueness and parity reconstruction;
- the former realized-subset gap, now closed by parity-vector bijectivity and exact arbitrary-word membership;
- all 78 natural and 78 word-count statements and all 30 empty-set statements against Level 20;
- the exact NonTrapping quantifier order, the infinite corrected-time witness and the absence of any unconditional inhabitant;
- sole import, forbidden constructs, ordered declaration/axiom coverage, public checks, Lake success and resource records.

The coordinator reran:

```bash
python3 .ultramath/smy1hbslf/m8/installed_evidence_audit.py \
  --root . --out Collatz/Level21_MinimalCounterexampleBridge/checks/independent-installed-evidence.json
```

The output is byte-identical to m8's own `checks/installed-evidence.json`: `PASS`, empty `failures`, 298 declarations/reports, 78+78 certificates, 30 empty sets, 36 public checks, 8,728 Lake jobs, and NonTrapping OPEN. This was a static/evidence review by another model, not a claim that the reviewer invoked Lean. The coordinator performed the compiler checks recorded in `8-lean.md`.

Direction m7's resubmitted preview was also compared byte-for-byte with the installed source. The swarm ended solved with 8/8 accepted directions. No reviewer asserted or proved `FiniteSupportNonTrapping`.
