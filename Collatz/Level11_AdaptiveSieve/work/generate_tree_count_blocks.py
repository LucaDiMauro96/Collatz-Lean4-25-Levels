#!/usr/bin/env python3
"""Generate the 64 ordinary-kernel parent-weight certificates.

The input table is the independently audited list of the 4127 surviving
16-bit parents.  No 24-bit residue is enumerated by this generator.
"""
from pathlib import Path
import csv

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "work"
BLOCK_SIZE = 1024
BLOCKS = 64
MODULUS = BLOCK_SIZE * BLOCKS
assert MODULUS == 65536

weights = [0] * MODULUS
with (WORK / "tree24_parents.csv").open(newline="") as handle:
    rows = list(csv.DictReader(handle))
assert len(rows) == 4127
for row in rows:
    r = int(row["parent"])
    a = int(row["a"])
    children = int(row["children"])
    expected = {11: 93, 12: 163, 13: 219, 14: 247, 15: 255, 16: 256}[a]
    assert children == expected
    assert 0 <= r < MODULUS and weights[r] == 0
    weights[r] = children
values = [sum(weights[b * BLOCK_SIZE:(b + 1) * BLOCK_SIZE])
          for b in range(BLOCKS)]
assert sum(values) == 559690
assert sum(weights) == 559690

names = [f"treeParentWeight_block_{b}" for b in range(BLOCKS)]
lines = [
    "/-! Chunked ordinary-kernel certification of the exact parent-weight sum.",
    "Each block inspects 1024 sixteen-bit residues.  The 256 lifts of a",
    "surviving parent have already been reduced to `suffixValue`; no `2^24`",
    "enumeration and no `native_decide` occurs. -/",
    "",
    "/-- Weight contributed by a sixteen-bit parent residue. -/",
    "def treeParentWeight (r : ℕ) : ℕ :=",
    "  if TreeSurvives16 r then suffixValue (cycleOdds r 16) else 0",
    "",
    "/-- One block of 1024 consecutive parent weights. -/",
    "def treeParentWeightBlock (b : ℕ) : ℕ :=",
    "  ∑ r ∈ range 1024, treeParentWeight (b * 1024 + r)",
    "",
    "/-- The fiber count rewritten as an unfiltered parent-weight sum. -/",
    "theorem treeN24_eq_sum_treeParentWeight :",
    "    TreeN24 = ∑ r ∈ range 65536, treeParentWeight r := by",
    "  rw [treeN24_eq_sum_tree16_fibers]",
    "  calc",
    "    (∑ r ∈ (range 65536).filter TreeSurvives16, parentFiberCount24 r) =",
    "        ∑ r ∈ (range 65536).filter TreeSurvives16,",
    "          suffixValue (cycleOdds r 16) := by",
    "      apply Finset.sum_congr rfl",
    "      intro r hr",
    "      simp only [Finset.mem_filter, Finset.mem_range] at hr",
    "      exact parentFiberCount24_eq_suffixValue r hr.1 hr.2",
    "    _ = ∑ r ∈ range 65536, treeParentWeight r := by",
    "      rw [Finset.sum_filter]",
    "      rfl",
    "",
    "/-- Split a range sum into consecutive blocks of equal length. -/",
    "theorem sum_range_blocks (f : ℕ → ℕ) (B N : ℕ) :",
    "    (∑ r ∈ range (N * B), f r) =",
    "      ∑ b ∈ range N, ∑ r ∈ range B, f (b * B + r) := by",
    "  induction N with",
    "  | zero => simp",
    "  | succ N ih =>",
    "      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]",
    "",
]
for b, value in enumerate(values):
    lines += [
        f"/-- Ordinary-kernel certificate for parent block `{b}`. -/",
        f"theorem {names[b]} : treeParentWeightBlock {b} = {value} := by",
        "  decide",
        "",
    ]
lines += [
    "/-- Exact kernel-certified tree count, assembled from 64 small blocks. -/",
    "theorem treeN24_exact : TreeN24 = 559690 := by",
    "  calc",
    "    TreeN24 = ∑ r ∈ range 65536, treeParentWeight r :=",
    "      treeN24_eq_sum_treeParentWeight",
    "    _ = ∑ b ∈ range 64, treeParentWeightBlock b := by",
    "      rw [show 65536 = 64 * 1024 by norm_num]",
    "      exact sum_range_blocks treeParentWeight 1024 64",
    "    _ = 559690 := by",
    "      norm_num [Finset.sum_range_succ, " + ", ".join(names) + "]",
    "",
]
snippet = "\n".join(lines)
(WORK / "TreeCountBlocksSnippet.lean").write_text(snippet)
(WORK / "tree_count_block_values.txt").write_text(
    "\n".join(f"{b} {v}" for b, v in enumerate(values)) + "\n")

candidate = Path(".ultramath/smxyx5ov1/m4/Collatz/Level11_AdaptiveSieve/CollatzAdaptiveSieve.lean").read_text()
old_suffix_theorem = '''/-- Every possible parent odd count has the corresponding certified suffix value. -/
theorem parentFiberCount24_eq_suffixValue (r : ℕ) (hr : r < 65536) :
    parentFiberCount24 r = suffixValue (cycleOdds r 16) := by
  rw [parentFiberCount24_eq_suffix_count r hr]
  have hA : cycleOdds r 16 ≤ 16 := cycleOdds_le r 16
  interval_cases hval : cycleOdds r 16 <;>
    norm_num [suffixValue, hval] <;> decide
'''
new_suffix_theorem = '''/-- Every surviving parent has its certified suffix value.  The parent
hypothesis is essential: unrestricted low odd counts have other suffix counts. -/
theorem parentFiberCount24_eq_suffixValue (r : ℕ) (hr : r < 65536)
    (hparent : TreeSurvives16 r) :
    parentFiberCount24 r = suffixValue (cycleOdds r 16) := by
  rw [parentFiberCount24_eq_suffix_count r hr]
  have hlower : 11 ≤ cycleOdds r 16 := hparent.2
  have hupper : cycleOdds r 16 ≤ 16 := cycleOdds_le r 16
  interval_cases hval : cycleOdds r 16 <;>
    norm_num [suffixValue, hval, suffix_count_11, suffix_count_12,
      suffix_count_13, suffix_count_14, suffix_count_15, suffix_count_16]
'''
assert candidate.count(old_suffix_theorem) == 1
candidate = candidate.replace(old_suffix_theorem, new_suffix_theorem)
old_margin = '''theorem treeN24_three_percent_margin :
    TreeN24 * 100 - 3 * 16777216 = 5637352 := by
  rw [treeN24_exact]
  decide
'''
new_margin = '''theorem treeN24_three_percent_margin :
    TreeN24 * 100 - 3 * 16777216 = 5637352 := by
  rw [treeN24_exact]
'''
if old_margin in candidate:
    candidate = candidate.replace(old_margin, new_margin, 1)
else:
    assert new_margin in candidate
start = candidate.index(new_suffix_theorem) + len(new_suffix_theorem)
end = candidate.index("/-- The requested strict three-percent inequality is false.", start)
probe = candidate[:start] + "\n" + snippet + "\n" + candidate[end:]
(WORK / "TreeCountBlocksProbe.lean").write_text(probe)
print(f"generated {BLOCKS} blocks; sum={sum(values)}; max={max(values)}")
print("block values:", values)
