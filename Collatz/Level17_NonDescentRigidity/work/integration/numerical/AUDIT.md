# Independent Level-17 numerical audit

## Outcome

Two independent standard-library Python implementations agree on every one of
the **4093** inputs `3 ≤ n < 4096` and on all exported fields.

1. `primary_audit.py` iterates the accelerated map directly on
   arbitrary-precision integers and simultaneously computes the natural
   correction recursion.
2. `secondary_residue_audit.py` does not call the direct orbit implementation.
   It evolves a residue modulo successively smaller powers of two, evaluates
   the correction by the closed odd-step sum, and reconstructs each orbit
   value by exact division from `2^k*x = 3^S*n+C`.

Both programs return `PASS`. The detailed outputs are
`data/primary_summary.json` and `data/secondary_summary.json`.

### First-drop results

For every audited `n`, the first `j≥1` with `acceleratedOrbit n j < n` was
found and independently checked for minimality. Every one satisfies
`j ≤ 12 * Nat.size n`, using binary representation length (`bit_length`).

| Claim | Audited result |
|---|---|
| `firstDrop 27 = 59` | **True**, with orbit value 23 |
| `27` is the unique maximum of `firstDrop` on the range | **False** |
| Maximum `firstDrop` on the range | **81** |
| Inputs attaining 81 | **703 and 1407** (not a unique input) |
| Unique maximum of `firstDrop / Nat.size` | **27**, with exact ratio **59/5 = 11.8** |
| Minimum of `12*Nat.size n - firstDrop n` | **1**, attained at 27 |

The largest first-drop times are 81 at `{703,1407}`, 80 at `{1055,2111}`,
78 at `1583`, 61 at `1819`, and 59 at `27`. Thus a final theorem saying that
27 is the unique maximum would be incorrect. A theorem saying only
`firstDrop 27 = 59`, or the scoped ratio statement, is supported.

## Mathematical checks on visited prefixes

For a chronological parity word, the direct implementation uses

```
C(0) = 0
C(i+1) = C(i)                 if input i is even
C(i+1) = 3*C(i) + 2^i         if input i is odd.
```

The second implementation instead computes

```
C = Σ 3^(S-S_i) * 2^(i-1)
```

over one-based odd step times `i`, where `S_i` is the odd count through `i`.
The programs check both against each other and against the affine identity.

The primary audit checked **18,570 prefixes**, including edge cases and all
prefixes through each first drop. The secondary checked **545,277 prefixes**,
including every prefix through the full `12*Nat.size n` horizon for every
input. For each visited prefix they checked:

* `2^k * orbit n k = 3^S*n+C` and `2^k ∣ 3^S*n+C`;
* `S≤k`, `C>0 ↔ S>0`, and equality of recursive and closed-sum corrections;
* the requested bound `C ≤ (3^S-2^S)*2^(k-S)`;
* the subtraction-free scaled bound `2^S*(C+2^k) ≤ 3^S*2^k`;
* `C+2^k ≤ 3^S*2^(k-S)`;
* equality in each bound exactly for the even-prefix/odd-suffix word;
* the non-descent inequalities and the criterion
  `2^k≥2*3^S ∧ C<3^S*n ⇒ a drop occurs at some positive time ≤k`;
* exact rational strict/non-strict/equality comparisons, with no floats.

The explicit edge replay includes `n=0`, `k=0`, `S=0`, all-even prefixes, and
trajectories continued beyond their first drop. In particular, positive `k`
alone does not imply positive `C`; an odd step (`S>0`) is required.

## Extremal trajectory certificates

`data/extremal_trajectories.csv` contains all **224 prefixes** (including time
zero) for `n=27,703,1407`. Every row was compared field-by-field by both
implementations. The final rows are:

| n | first drop k | orbit n k | S | C |
|---:|---:|---:|---:|---:|
| 27 | 59 | 23 | 37 | 1100931843921811423 |
| 703 | 81 | 628 | 51 | 4363973393857133714501915 |
| 1407 | 81 | 1256 | 51 | 6574252824638709662693083 |

Their exact final affine identities are respectively

```
2^59 * 23
  = 3^37 * 27 + 1100931843921811423
  = 13258597302978740224.

2^81 * 628
  = 3^51 * 703 + 4363973393857133714501915
  = 1518410829435974243430957056.

2^81 * 1256
  = 3^51 * 1407 + 6574252824638709662693083
  = 3036821658871948486861914112.
```

At those same final rows, the requested correction upper bounds are
respectively

```
1888627011153481500196864
2312511281832686406586608885170176
2312511281832686406586608885170176
```

and each displayed `C` is below its bound. The CSV contains the chronological
parity words; their lengths are 59, 81, 81 and their odd counts are 37, 51, 51.

## Residue/parity-word audit

For every `0≤k≤12`, the second implementation enumerated all least residues
modulo `2^k`. It found exactly `2^k` distinct chronological parity words, one
per residue class. It also checked representatives `r+q*2^k`, `0≤q<4`, for
identical words and divisibility, plus all `0≤n<4096` against their least
residues.

Totals: **8191 least residue classes** and **86012 congruence checks**. This is
strong finite evidence and a test of the exported algorithm, not a substitute
for the general Lean equivalence/uniqueness proof.

## Strictness audit

For `n>0`,

```
3^S * (1 + C/(3^S*n)) = 3^S + C/n.
```

Consequently the affine identity gives exact equivalences:

```
non-strict rational inequality  ↔ n ≤ orbit n k
strict rational inequality      ↔ n < orbit n k
rational equality               ↔ n = orbit n k.
```

Under non-descent, the unconditional rational conclusion is non-strict. At
`n=1,k=2`, the prefix is non-descending and `S=C=1`, `orbit 1 2=1`; both sides
are 4, so the strict inequality is false. With the restriction `n≥3`, the
universal strict strengthening over all non-descending prefixes remains
**OPEN**: at a positive-period return it would fail, and asserting it for all
such prefixes would exclude every nontrivial positive cycle (choose its least
element). A valid strict theorem needs an extra hypothesis such as
`orbit n k ≠ n` under non-descent, or directly `n < orbit n k`.

## Data and chunk layout

* `data/first_drop.csv`: one row per input, including least drop time/value,
  previous and maximum orbit, `S`, `C`, powers, affine right side, correction
  bound, and chronological parity word.
* `data/extremal_trajectories.csv`: every prefix for the three extremal inputs.
* `data/chunks/chunk_00.csv` through `chunk_15.csv`: consecutive input chunks.

| Chunk | n range, upper endpoint excluded | Inputs | Max first drop |
|---:|:---|---:|---:|
| 00 | 3..259 | 256 | 59 |
| 01 | 259..515 | 256 | 40 |
| 02 | 515..771 | 256 | 81 |
| 03 | 771..1027 | 256 | 37 |
| 04 | 1027..1283 | 256 | 80 |
| 05 | 1283..1539 | 256 | 81 |
| 06 | 1539..1795 | 256 | 78 |
| 07 | 1795..2051 | 256 | 61 |
| 08 | 2051..2307 | 256 | 80 |
| 09 | 2307..2563 | 256 | 40 |
| 10 | 2563..2819 | 256 | 43 |
| 11 | 2819..3075 | 256 | 54 |
| 12 | 3075..3331 | 256 | 42 |
| 13 | 3331..3587 | 256 | 48 |
| 14 | 3587..3843 | 256 | 39 |
| 15 | 3843..4096 | 253 | 51 |

The generated JSON and CSV were checked by concatenation. The total is 4093.
These are certificate **data**, not generated Lean proofs; direction D owns
the ordinary-`decide` source generator.

## Reproduction and resources

From this directory:

```bash
python3 primary_audit.py
python3 secondary_residue_audit.py
python3 make_manifest.py
sha256sum -c SHA256SUMS
```

`run_audit.sh` runs the same pipeline. `SHA256SUMS` covers scripts, reports,
and deterministic CSV/JSON data; run logs are excluded because OS-reported
maximum RSS can vary. `source_hashes.txt` separately records the read-only
Lean/Mathlib sources inspected.

Observed Python `ru_maxrss` from the latest full rerun on this VM:

* primary: **16,876 KiB**;
* secondary: **27,024 KiB**.

The initial run measured 16,856 KiB and 26,924 KiB respectively; this small
variation is why logs are not in the deterministic data manifest.

These are Python process measurements only. **No Lean or Lake process was run,
so no Lean certificate compile time, peak RSS, sub-5GB claim, warning status,
or axiom status is claimed.** The coordinator must measure those serially.
No global Collatz, global drift, or cycle assertion is made.
