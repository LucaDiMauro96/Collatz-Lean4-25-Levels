# Level 14 integration: carry-barrier isolation

## Release result

The autonomous candidate is

`results/Collatz/Level14_CarryBarrierIsolation/CollatzCarryBarrier.lean`

SHA-256:

`d32a97074f569f72b6ae5d77bac0e1b5066782c0fb04fb0d73d75988b04f3556`

It was assembled only from separately replayed components in `components/`.
No project source, `lakefile.toml`, or sealed Level 1--13 file was changed, and no
Level 15/16 work is included.

Verified compiler:

`Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`.

The aggregate uses exactly `import Mathlib`, enables `warningAsError`, and sets
only `maxRecDepth 100000` as a resource option for nested ordinary reduction.
It has no `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`,
custom axiom, or `debug.skipKernelTC` setting. There are no private or
apostrophe-named public declarations. The attribute inventory is exactly five
`simp` attributes on the local popcount/island computation lemmas.

Final aggregate replay:

- exit status 0, zero errors and zero warnings;
- 352/352 public source declarations covered by generated `#print axioms` checks;
- only `propext`, `Classical.choice`, and `Quot.sound` occur;
- wall time 182.69 s; maximum RSS 7,837,668 KB;
- build log `checks/release/build.log`;
- complete axiom log `checks/release/axioms.log`;
- machine summaries `checks/release/source-summary.json`,
  `checks/release/axioms-summary.json`, and
  `checks/release/chunk-structure.json`.

The key build-log reports are:

```text
'CollatzCarryBarrier.carry_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzCarryBarrier.double_zero_blocks_carry_cascade' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzCarryBarrier.transitionCount_add_low_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzCarryBarrier.weighted_island_potential_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzCarryBarrier.bitIslands_le_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzCarryBarrier.all_chunks_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzCarryBarrier.collatzConjectures_of_barrierPotentialDrift' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzCarryBarrier.finite_barrier_contraction_below_16384' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Exact mathematical interfaces

### 1. Positional cut and carry

The canonical definitions are

```lean
def Nat.popCount (n : Nat) : Nat := n.bits.count true

def acceleratedStep (n : Nat) : Nat :=
  if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n k : Nat) : Nat := acceleratedStep^[k] n

def bitIslands (n : Nat) : Nat := Nat.popCount (n ^^^ (n >>> 1))

def carry (p lo : ℕ) : ℕ := (3 * lo + 1) / 2 ^ p
```

The main cut statements in `CollatzCarryBarrier` are

```lean
theorem positional_cut (n p : ℕ) :
  n = (n / 2 ^ p) * 2 ^ p + n % 2 ^ p

theorem carry_le_two {p lo : ℕ} (hlo : lo < 2 ^ p) :
  carry p lo ≤ 2

theorem three_mul_add_one_positional_cut (n p : ℕ) :
  3 * n + 1 =
    (3 * (n / 2 ^ p) + carry p (n % 2 ^ p)) * 2 ^ p +
      (3 * (n % 2 ^ p) + 1) % 2 ^ p

theorem three_mul_add_one_div_two_pow (n p : ℕ) :
  (3 * n + 1) / 2 ^ p =
    3 * (n / 2 ^ p) + carry p (n % 2 ^ p)
```

`carry_mem_zero_one_two` gives membership in `({0,1,2} : Finset ℕ)`.
The odd package is `odd_positional_cut`. Oddness and `p ≥ 1` are retained in
that requested interface, although the general cut and carry bound need neither.

### 2. Exact double-zero high-bit barrier

The requested theorem is directly in namespace `CollatzCarryBarrier`:

```lean
theorem double_zero_blocks_carry_cascade {n p : ℕ}
    (_hn : Odd n) (_hp : 1 ≤ p)
    (hzero : (n / 2 ^ p) % 4 = 0) :
    (3 * (n / 2 ^ p) + (3 * (n % 2 ^ p) + 1) / 2 ^ p) / 4 =
        3 * ((n / 2 ^ p) / 4) ∧
      ∀ j : ℕ, p + 2 ≤ j →
        (3 * n + 1).testBit j =
          (3 * ((n / 2 ^ p) / 4)).testBit (j - (p + 2))
```

The subtraction-free version is
`double_zero_blocks_carry_cascade_shifted`, and
`double_zero_high_testBit_independent` proves literal equality for two inputs
whose quartered high parts agree. The proof uses the normal form

```text
3*n+1 = 2^(p+2) * (3*(hi/4)) + (carry*2^p+r)
```

with `carry ≤ 2`, `r < 2^p`, hence the whole low block is below `2^(p+2)`.
This is precisely the rigorous local meaning of “carry cannot cross” here: no
low-residue contribution reaches positions `j ≥ p+2` in this one affine output.

It is **not** a theorem about later accelerated-orbit steps. The independently
replayed audit `audits/CascadeCounterexample.lean` gives odd 17 and 19 at `p=2`
with equal quartered high parts and equal first affine high quotients, but
`acceleratedOrbit 17 2 = 13`, `acceleratedOrbit 19 2 = 44`, and different bit 5.

### 3. XOR transitions are not literally one-runs

The module defines `transitionCount`, `oneRunsFrom`, and `maximalOneRuns` and
proves

```lean
theorem transitionCount_add_low_bit (n : ℕ) :
  bitIslands n + n.bodd.toNat = 2 * maximalOneRuns n

theorem bitIslands_add_mod_two (n : ℕ) :
  bitIslands n + n % 2 = 2 * maximalOneRuns n

theorem weighted_island_potential_correction (a b c n : ℕ) :
  a * Nat.size n + b * Nat.popCount n + c * bitIslands n + c * (n % 2) =
    a * Nat.size n + b * Nat.popCount n + 2 * c * maximalOneRuns n
```

Thus even inputs have `bitIslands = 2*maximalOneRuns`, while odd inputs have
`bitIslands + 1 = 2*maximalOneRuns`. The module also proves the pointwise XOR
formula, low-bit recurrences, `bitIslands_eq_zero_iff`,
`bitIslands_le_two_popCount`, and `bitIslands_le_size`.

For example, `(n, bitIslands n, maximalOneRuns n)` is `(19,3,2)`,
`(27,3,2)`, and `(850,8,4)`. The frozen independent semantics report is
`data/islands-audit.txt`.

### 4. Selected potential and finite contraction

The selected potential is exactly

```lean
def barrierPotential (n : Nat) : Nat :=
  Nat.size n + Nat.popCount n + bitIslands n
```

The proved finite statement is

```lean
theorem finite_barrier_contraction_below_16384 (n : Nat)
    (hn : 3 ≤ n) (hN : n < 16384) :
    ∃ k, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧
      barrierPotential (acceleratedOrbit n k) < barrierPotential n
```

There are 127 consecutive chunks: 125 of 129 entries followed by two of 128.
They contain exactly 16,381 witnesses and cover every `n=3,...,16383` once.
`checkChunk_sound`, `ChunkValid.in_range`, `ChunksValid.in_range`, and
`totalLength_allChunks` compose the certificate. Lean checks each supplied
witness; earliestness is external metadata, not a premise of the theorem.

The 136 ordinary `decide` sites are classified as 127 chunk checks, one per-row
checker, six small explicit numerical anchors, and two tiny arithmetic side
conditions in `acceleratedStep_pos`. Neither `all_chunks_valid` nor the final
finite theorem uses `decide`. There is no whole-interval enumeration or
monolithic decide. The structural/data audit is
`checks/release/chunk-structure.json`.

### Mandatory numerical anchors

| start | `(size,popCount,bitIslands)` | initial `P` | chosen earliest `k` | orbit | new `P` |
|---|---|---:|---:|---:|---:|
| 19 | `(5,3,3)` | 11 | 4 | 11 | 10 |
| 27 | `(5,4,3)` | 12 | 3 | 31 | 11 |
| 850 | `(10,5,8)` | 23 | 1 | 425 | 21 |

These are explicit Lean theorems `test_19`, `test_27`, and `test_850`.
The full externally audited trajectories (75, 75, and 150 positive candidate
times, plus time zero) are frozen in `data/mandatory_trajectories.csv`.

The warning theorems record exactly:

- `warning_19_k8`: orbit 20, `19 < 20`, and `P(20)=P(19)=11`;
- `warning_35_k3`: orbit 40, `35 < 40`, and `P(40)=P(35)=12`;
- `warning_850_k3`: orbit 319, `P(319)=19 < P(850)=23`, but `k=1` is the
  selected earlier witness.

The chosen 27 witness itself grows in value (`27 → 31`). No value-descent
statement is made.

The frozen independent numerical audit evaluated 3,194,850 candidate times.
It found maximum earliest drop time `k=105` at `n=13449`, with orbit 30752 and
potential `29 → 24` (bound 210). The largest orbit value seen was 13,557,212 at
start 9663, time 26. See `data/d_independent_audit.json` and
`data/f_d_audit.json`. These scans justify selecting the potential and audit
the data; the Lean kernel certificate, not a CSV, proves the finite theorem.

### 5. Conditional closure only

The global hypothesis remains explicit:

```lean
def UniformNegativeDrift (potential : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧
      potential (acceleratedOrbit n k) < potential n
```

Standard convergence is honestly defined by `∃ k, standardOrbit n k = 1`, where
an odd standard step is `3*n+1` without the following division by two.
`standardReaches_acceleratedOrbit` simulates each accelerated step by one
standard even step or two standard odd steps.

The specialized conditional theorem is

```lean
theorem collatzConjectures_of_barrierPotentialDrift
    (hdrift : UniformNegativeDrift barrierPotential) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture
```

The proof uses strong induction on the natural potential and the standard-orbit
simulation. The finite theorem above does **not** discharge `hdrift`; this
release does not assert uniform drift or either Collatz conjecture
unconditionally.

## Independent replay inventory

Every component below was copied into this directory and independently rebuilt
with `verify_component.sh`; generated axiom checks cover every public source
declaration, not only the author's selected prints.

| component | axiom coverage | check directory |
|---|---:|---|
| positional cut | 12/12 | `checks/positional-cut-final/` |
| final double-zero barrier | 7/7 | `checks/double-zero-final/` |
| conditional closure | 24/24 | `checks/closure/` |
| final islands semantics | 34/34 | `checks/islands/` |
| finite certificate with named instance adapter | 278/278 | `checks/finite-contraction/` |
| auxiliary row/chunk API | 25/25 | `checks/certificate-api/` |
| cascade counterexample audit | 5/5 | `checks/cascade-counterexample/` |
| unenriched-potential obstructions | 16/16 | `checks/semantics-obstructions/` |
| assembled release | 352/352 | `checks/release/` |

`audits/SemanticsObstructions.lean` proves that pure `bitIslands` cannot drop
from `n=3` and pure `popCount` cannot drop from `n=4`, at any time. These are
obstructions to unenriched candidates, not to `barrierPotential`.

The only source adapter affecting the finite component names its previously
anonymous `Decidable (GoodAt n k)` instance, allowing complete axiom coverage;
see `checks/finite-contraction/adapter.diff`. Other adapters remove duplicate
canonical definitions or move the barrier body to the requested namespace.
Exact hashes and adapter notes are in `results/integration-manifest.json`.

## Reproduction and integrity

From this member directory run:

```bash
./verify_release.sh
```

This runs the audit unit tests, verifies frozen data hashes, reassembles from
hash-pinned components, checks all chunk boundaries and `decide` sites, and
runs sequential niced targeted Lean checks. It never invokes Lake or a project
build and refuses to start if another Lean process is active. Expect roughly
three minutes and 8 GB peak RSS. `verify_component.sh SOURCE MODULE OUT_DIR`
replays an individual component.

Hashes are in `results/SHA256SUMS`, `data/SHA256SUMS`, and the per-component
check directories. Numerical provenance is frozen under `data/`; the principal
source reports were Direction D's `results/independent_audit.json`, Direction
F's `d_audit.json`, Direction C's `islands-audit.txt`, and Direction B's
`audit_barrier.log` in the same swarm.
