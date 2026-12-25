# Level 17 integration and release contract

Status of this directory: **source architecture and Python audits only**. No Lean
or Lake process was invoked by m6. No project source, `lakefile.toml`, or sealed
level was modified. A static pass is not a compile pass, and no RSS measurement
is claimed here.

**Authoritative status:** see `RELEASE_STATUS.md`. The coordinator has compiled
the final 213-declaration `work/release/` artifact with zero diagnostics and
213/213 standard-only axiom reports. m6's read-only audit replay finds only one
release failure: final RSS 7,324,958,720 bytes exceeds 5 GB; the import-only
baseline is also above 5 GB. The canonical Level 17 root installation is still
pending at that snapshot. Earlier without-B and component-error logs below are
historical integration evidence, not the final build status.

## 1. Final artifact and source discipline

The coordinator's target is
`Collatz/Level17_NonDescentRigidity/CollatzNonDescentRigidity.lean`.
The assembled file must have exactly one import:

```lean
import Mathlib
```

The header also sets `warningAsError true` and `autoImplicit false`. Recursion
and heartbeat limits may be repaired by the coordinator, but warningAsError may
not be disabled. The final build must have zero errors/warnings, no
`sorry`/`admit`/`native_decide`/`opaque`/`unsafe`/`partial`, no custom axioms,
no kernel skip or native-evaluation escape, and only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`.

Fragments supplied to `assemble.py` must be namespace/section balanced and must
not contain `import` or `set_option`; the common header owns those. Define each
canonical object once. In particular, do not concatenate two definitions of
`acceleratedStep`, `acceleratedOrbit`, `cycleOdds`, `parityWord`, or the natural
correction. Adapters between a list word and a `Fin k -> Bool` word must be
explicit theorems, not silent identification.

No declaration may assert global drift, a universal linear-size descent window,
or Collatz convergence. Hypothetical closure statements must retain their
hypotheses visibly.

## 2. Dependency order and ownership

| Order | Direction | Required exports / integration role |
|---|---|---|
| 00 | F | Canonical step/orbit and word infrastructure; iterate successor/addition, parity branch equations, chronological word recurrences, odd-count bounds and list/sum reindexing. |
| 10 | A | One natural correction `C` (or `affineCorrection`), its recursion, exact affine identity, sum formula, positivity and sharp correction bound. Use F's canonical orbit/count definitions. |
| 20 | B | `parityWord n1 k = parityWord n2 k ↔ n1 % 2^k = n2 % 2^k` (or the proved `Nat.ModEq` equivalent), at-most-one residue representative, invariance of `S` and `C` on a shared word, and numerator divisibility. |
| 30 | C | Non-descent inequalities, the computable sufficient descent criterion, exact equality/strictness analysis and natural/integer/rational replacements. |
| 40 | D | Sixteen or fewer ordinary-`decide` finite chunks, each covering at most 256 inputs, plus dispatch to the exact finite descent/window statements and named extremal certificates. |
| 50 | E | Edge-case and counterexample declarations, kept distinct from valid positive results. |
| 90 | H | Small release glue: concrete accelerated-orbit wrappers for C's generic arithmetic, exact strict/equality interfaces, periodicity, and a parameterized refutation of the 27-maximum clause. |
| data | G | Independent numerical table/source audit and hashes; never used as a Lean premise. |

The canonical definitions required by the prompt are:

```lean
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n
```

`cycleOdds n k` counts odd **inputs at times `0,...,k-1`**, and `parityWord n k`
records the same parities chronologically. The chosen word representation must
retain this convention at `k=0` and at the last index.

## 3. Mathematical statement checklist

### A. Affine recursion and correction

For the forward recursion (`i` zero-based),

```text
C(n,0) = 0
C(n,k+1) = if Odd (acceleratedOrbit n k)
           then 3*C(n,k) + 2^k else C(n,k).
```

This is definitionally aligned with the standard sum: an odd input at one-based
step `i` contributes `3^(S-S_i)*2^(i-1)`, where `S_i` is the cumulative odd
count through that step. Required exact statements are:

1. `2^k * acceleratedOrbit n k = 3^(cycleOdds n k)*n + C n k` for all `n,k`.
2. `cycleOdds n k ≤ k`.
3. `0 < C n k ↔ 0 < cycleOdds n k`; in particular `C n 0 = 0`, and an all-even
   positive-length prefix has correction zero. There is no unconditional strict
   positivity claim at `S=0`.
4. The addition-first sharp bound
   `C n k + 2^k ≤ 2^(k-S) * 3^S`, with `S = cycleOdds n k`.
5. Using `2^(k-S)*2^S = 2^k`, derive the requested truncated-subtraction form
   `C n k ≤ 2^(k-S) * (3^S - 2^S)`. This also proves the commuted factor order
   `(3^S-2^S)*2^(k-S)`. At `k=S=0`, both sides are zero; `k≥1` is not needed for
   the inequality itself.
6. Equality holds when the odd steps are exactly the last `S` positions. The
   equality statement should expose that word hypothesis, not merely an odd
   count hypothesis (odd count alone does not give equality).

The addition-first form is the safest Lean induction interface because it
avoids truncated subtraction until the final rewrite.

### B. Parity words and residues

The full equivalence must be proved in both directions, including `k=0` (empty
word and modulus one). A shared word must yield equal odd counts and corrections
by recursion. The reverse residue direction can be presented either as

```text
n1 % 2^k = n2 % 2^k
```

or `n1 ≡ n2 [MOD 2^k]`; provide the conversion needed by consumers. Uniqueness
means two representatives in `Fin (2^k)` realizing the same word are equal.
Surjectivity onto every abstract word is a valid optional strengthening, but is
not to be confused with the required uniqueness statement.

Divisibility is an immediate exact consequence of A, not a modular approximation:

```text
2^k ∣ 3^(cycleOdds n k)*n + C n k.
```

### C. Non-descent and Archimedean comparisons

Let `NonDescentPrefix n k` mean
`∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j`.

From non-descent at time `k` and the affine identity, the unconditional natural
statement is

```text
2^k*n ≤ 3^S*n + C n k.
```

No `k≥1` hypothesis is needed for this non-strict inequality; at `k=0` it is an
equality. If `3^S < 2^k`, derive
`(2^k-3^S)*n ≤ C n k` with an explicit subtraction decomposition.

The sufficient criterion is valid as stated:

```text
2^k ≥ 2*3^S  →  C n k < 3^S*n  →
  ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n.
```

Under the negated non-descent hypothesis, the previous inequalities imply
`3^S*n ≤ C n k`, contradiction. The power hypothesis itself rules out `k=0`.

For `n>0`, the exact rational non-strict replacement is equivalently

```text
(2:ℚ)^k ≤ 3^S * (1 + (C:ℚ)/(3^S*n))
```

or `2^k*n ≤ 3^S*n+C` before casting. Integer replacements should likewise use
casts of the natural non-strict inequality, avoiding `Int` truncated subtraction
unless its side condition is present.

**Strictness gate.** The literal strict rational inequality is equivalent,
after positive-denominator clearing and the affine identity, to
`n < acceleratedOrbit n k`. Non-descent gives only `n ≤ acceleratedOrbit n k`.
Under non-descent, equality in the affine comparison is equivalent to
`acceleratedOrbit n k = n`, and for `k≥1` this is a return/cycle.

* If the literal quantifier permits `k=0`, strictness is **refuted**: for any
  `n≥3`, `S=C=0`, both rational sides are `1`, and the orbit returns at time zero.
* If `1≤k` is explicitly imposed, the universal strict assertion for every
  non-descent prefix with `n≥3` is **OPEN**, not an arithmetic theorem. At a
  putative nontrivial positive cycle, choose its least element and its period;
  non-descent holds and the affine comparison is equality. The finite certificate
  does not settle this assertion.

The strict theorem may only be released with an additional hypothesis such as
`n < acceleratedOrbit n k`, or equivalently under non-descent,
`acceleratedOrbit n k ≠ n`. The unconditional theorem remains non-strict.

### D/G. Finite numerical status

m6's direct exact-integer spot check (not the independent full G audit) gives:

| input | first drop | value there | `Nat.size` | `12*Nat.size` |
|---|---:|---:|---:|---:|
| 27 | 59 | 23 | 5 | 60 |
| 703 | 81 | 628 | 10 | 120 |
| 1407 | 81 | 1256 | 11 | 132 |
| 1055 | 80 | 628 | 11 | 132 |
| 2111 | 80 | 1256 | 12 | 144 |

The complete trajectory through time 59 was checked for 27: every positive time
`<59` stays at least 27 and time 59 is 23. The same earliest-prefix computation
was applied at the other named rows. Consequently **`firstDrop 27 = 59` is
valid, but “27 is the unique maximum” is false**: 703 alone strictly refutes
even maximality. D and G's complete independent Python exports agree on maximum
81, attained exactly at 703 and 1407, and on all 4093 inputs satisfying the
size-12 window. Their full 4093-row census and 224 extremal-prefix rows were
also cross-checked by G; m6 independently reproduced and cross-checked the five
named final rows and all 224 prefixes. The remaining release step is kernel
elaboration of D's generated Lean certificates, not further numerical agreement.

The valid finite replacement should separately state:

1. exact earliest time 59 for 27;
2. exact earliest time 81 for 703 (and preferably 1407), refuting the requested
   maximum clause;
3. existence of a drop for every `3≤n<4096`;
4. a first drop within `12*Nat.size n` for every such `n`;
5. the D/G-confirmed exact finite maximum 81 and maximizer set `{703,1407}`;
6. affine identity and correction bound evaluated on the extremal prefixes.

None of these finite statements extends beyond `n<4096`.

## 4. Finite certificate manifest and chunking

D should emit JSON of this shape (additional hashes/fields are allowed):

```json
{
  "lower": 3,
  "upper": 4096,
  "chunks": [
    {"start": 3, "length": 256,
     "theorem": "CollatzNonDescentRigidity.finite_chunk_00"}
  ]
}
```

There are 4093 inputs. D's actual partition is **15 chunks of 256 and a final
chunk of 253**; this satisfies the hard limits and is accepted. (A 13-by-256
plus 3-by-255 equal-size partition would also be valid.) Contiguous ranges must
cover `[3,4096)` exactly once. The audit rejects more than 16 chunks, any chunk
larger than 256, gaps, overlaps, duplicate theorem names, and names absent from
the assembled source; it does not impose an additional equal-size condition.
`prepare_certificate_manifest.py` derives this JSON directly from D's generated
Lean declarations and requires every chunk proof to use ordinary `by decide`.
The global source audit rejects `native_decide`. The real Lean log, not the JSON
or Python computation, is the kernel evidence. A final single monolithic
`decide` over all 4093 inputs is not an acceptable substitute for the chunk
proofs.

## 5. Coordinator assembly, build, and release gate

From m6, regenerate the header-free fragments and the certificate manifest,
then supply every required fragment in dependency order. The 15_AffineData line
discharges B's shared-word affine-data dependency before the 20_Parity fragment.

```bash
python3 prepare_components.py
python3 prepare_certificate_manifest.py
python3 assemble.py \
  --component 00_Core=integrated/00_OrbitWordInfrastructure.inc.lean \
  --component 10_Affine=integrated/10_AffineCorrection.afterF.inc.lean \
  --component 15_AffineData=integrated/15_AffineDataWord.inc.lean \
  --component 20_Parity=integrated/20_ParityRigidity.inc.lean \
  --component 30_Consequences=integrated/30_NonDescentCore.inc.lean \
  --component 40_Certificate=integrated/40_FiniteDescentComponent.inc.lean \
  --component 45_Extremal=integrated/45_ExtremalAffineChecks.inc.lean \
  --component 50_Audit=integrated/50_EdgeArithmetic.inc.lean \
  --component 90_Integration=integrated/90_Integration.inc.lean \
  --certificate-manifest checks/certificate-manifest.json
```

`prepare_components.py` retains F's canonical core and removes nine duplicate A
declarations. Current F/A share the same `Odd n` hypothesis for
`two_mul_acceleratedStep_of_odd`, so no adapter is needed. Input/output hashes
and the zero A/F overlap check are in `checks/preparation.json`.

This writes only `build/CollatzNonDescentRigidity.lean` and
`checks/assembly.json` under m6. It appends `#print axioms` for every public
declaration and records all component/source hashes. Running it again with the
same inputs must produce identical bytes and manifest except for path spellings
chosen by the caller.

Static gate:

```bash
python3 audit_release.py static \
  --source build/CollatzNonDescentRigidity.lean \
  --assembly checks/assembly.json \
  --certificate-manifest checks/certificate-manifest.json \
  --out checks/static.json
```

Only the coordinator runs the real build, serially:

```bash
python3 coordinator_build.py build/CollatzNonDescentRigidity.lean \
  --out checks/build
```

The runner invokes `/usr/bin/time -v nice -n 10 lean ...` once, never Lake. It
writes `build.log`, `time.log`, and `build-meta.json`; the metadata pins the
source SHA-256 and actual exit status. If Lean fails, run the release audit
anyway to preserve diagnostics, but do not call the result a pass:

```bash
python3 audit_release.py release \
  --source build/CollatzNonDescentRigidity.lean \
  --assembly checks/assembly.json \
  --certificate-manifest checks/certificate-manifest.json \
  --build-log checks/build/build.log \
  --time-log checks/build/time.log \
  --build-meta checks/build/build-meta.json \
  --out checks/release.json
```

The release gate requires matching hashes, exit status zero, no diagnostics,
one axiom report per public declaration, no unexpected/nonstandard axiom, valid
chunks, and measured maximum RSS below 5 GB (decimal). It also reports the 5 GiB
comparison separately. Missing build/RSS evidence is a failure, never an assumed
pass.

To assess the import caveat honestly, the coordinator should separately time the
provided `baseline/ImportMathlib.lean` under the same runner and report baseline
and final RSS:

```bash
python3 coordinator_build.py baseline/ImportMathlib.lean --out checks/baseline-build
python3 report_resources.py \
  --baseline-time checks/baseline-build/time.log \
  --final-time checks/build/time.log \
  --out checks/resources.json
```

If the baseline already exceeds 5 GB, say so; do not relabel the final-minus-
baseline difference as certificate-only maximum RSS. Prior levels' resource
logs are not measurements of this module. Neither command has been run by m6.

## 6. Read-only proof-reference audit

The following sealed files were inspected for API/proof patterns only and are
not imported or required by the release:

* Level 9 `work/components/CollatzResidueSieve256Base.lean`, SHA-256
  `a5306388972660f44f1f8b19344207f3908285ea6cf2eb3d2829a3c0bb950bfc`:
  forward affine recursion, exact identity/divisibility, residue invariance,
  addition-first sharp correction bound and natural-subtraction descent tests.
* Level 16 `work/integration/components/00_Core.inc.lean`, SHA-256
  `c83ba9ce0f16fb2423ab5e95b8bf14ef3cb26b02c71de81d02b94d2f34196801`:
  canonical accelerated step/orbit shape.
* Level 16 `work/integration/assemble.py`, SHA-256
  `ee5402859cf11679c87fc3fed5d9065fd597d21b6df2cde3a1d4a3c0b4b85977`,
  and `audit_release.py`, SHA-256
  `51015b758bf5b4a73f038929babc5c93d7d533cba388cb7e50db886b7a4a927a`:
  assembly/audit architecture. m6's scripts add chunk-coverage checks,
  source/build hash binding, explicit compile status, and conservative RSS
  gating.

At inspection time the Level 17 directory did not yet exist. The project
`lean-toolchain` names `leanprover/lean4:v4.33.1`; this was read as text, not
verified by invoking Lean.
