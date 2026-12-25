/-! Chunked ordinary-kernel certification of the exact parent-weight sum.
Each block inspects 1024 sixteen-bit residues.  The 256 lifts of a
surviving parent have already been reduced to `suffixValue`; no `2^24`
enumeration and no `native_decide` occurs. -/

/-- Weight contributed by a sixteen-bit parent residue. -/
def treeParentWeight (r : ℕ) : ℕ :=
  if TreeSurvives16 r then suffixValue (cycleOdds r 16) else 0

/-- One block of 1024 consecutive parent weights. -/
def treeParentWeightBlock (b : ℕ) : ℕ :=
  ∑ r ∈ range 1024, treeParentWeight (b * 1024 + r)

/-- The fiber count rewritten as an unfiltered parent-weight sum. -/
theorem treeN24_eq_sum_treeParentWeight :
    TreeN24 = ∑ r ∈ range 65536, treeParentWeight r := by
  rw [treeN24_eq_sum_tree16_fibers]
  calc
    (∑ r ∈ (range 65536).filter TreeSurvives16, parentFiberCount24 r) =
        ∑ r ∈ (range 65536).filter TreeSurvives16,
          suffixValue (cycleOdds r 16) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact parentFiberCount24_eq_suffixValue r hr.1 hr.2
    _ = ∑ r ∈ range 65536, treeParentWeight r := by
      rw [Finset.sum_filter]
      rfl

/-- Split a range sum into consecutive blocks of equal length. -/
theorem sum_range_blocks (f : ℕ → ℕ) (B N : ℕ) :
    (∑ r ∈ range (N * B), f r) =
      ∑ b ∈ range N, ∑ r ∈ range B, f (b * B + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Ordinary-kernel certificate for parent block `0`. -/
theorem treeParentWeight_block_0 : treeParentWeightBlock 0 = 8932 := by
  decide

/-- Ordinary-kernel certificate for parent block `1`. -/
theorem treeParentWeight_block_1 : treeParentWeightBlock 1 = 9520 := by
  decide

/-- Ordinary-kernel certificate for parent block `2`. -/
theorem treeParentWeight_block_2 : treeParentWeightBlock 2 = 8986 := by
  decide

/-- Ordinary-kernel certificate for parent block `3`. -/
theorem treeParentWeight_block_3 : treeParentWeightBlock 3 = 8830 := by
  decide

/-- Ordinary-kernel certificate for parent block `4`. -/
theorem treeParentWeight_block_4 : treeParentWeightBlock 4 = 8229 := by
  decide

/-- Ordinary-kernel certificate for parent block `5`. -/
theorem treeParentWeight_block_5 : treeParentWeightBlock 5 = 8729 := by
  decide

/-- Ordinary-kernel certificate for parent block `6`. -/
theorem treeParentWeight_block_6 : treeParentWeightBlock 6 = 8620 := by
  decide

/-- Ordinary-kernel certificate for parent block `7`. -/
theorem treeParentWeight_block_7 : treeParentWeightBlock 7 = 8734 := by
  decide

/-- Ordinary-kernel certificate for parent block `8`. -/
theorem treeParentWeight_block_8 : treeParentWeightBlock 8 = 9050 := by
  decide

/-- Ordinary-kernel certificate for parent block `9`. -/
theorem treeParentWeight_block_9 : treeParentWeightBlock 9 = 8454 := by
  decide

/-- Ordinary-kernel certificate for parent block `10`. -/
theorem treeParentWeight_block_10 : treeParentWeightBlock 10 = 8333 := by
  decide

/-- Ordinary-kernel certificate for parent block `11`. -/
theorem treeParentWeight_block_11 : treeParentWeightBlock 11 = 9114 := by
  decide

/-- Ordinary-kernel certificate for parent block `12`. -/
theorem treeParentWeight_block_12 : treeParentWeightBlock 12 = 7927 := by
  decide

/-- Ordinary-kernel certificate for parent block `13`. -/
theorem treeParentWeight_block_13 : treeParentWeightBlock 13 = 8380 := by
  decide

/-- Ordinary-kernel certificate for parent block `14`. -/
theorem treeParentWeight_block_14 : treeParentWeightBlock 14 = 9068 := by
  decide

/-- Ordinary-kernel certificate for parent block `15`. -/
theorem treeParentWeight_block_15 : treeParentWeightBlock 15 = 8948 := by
  decide

/-- Ordinary-kernel certificate for parent block `16`. -/
theorem treeParentWeight_block_16 : treeParentWeightBlock 16 = 8281 := by
  decide

/-- Ordinary-kernel certificate for parent block `17`. -/
theorem treeParentWeight_block_17 : treeParentWeightBlock 17 = 9409 := by
  decide

/-- Ordinary-kernel certificate for parent block `18`. -/
theorem treeParentWeight_block_18 : treeParentWeightBlock 18 = 7354 := by
  decide

/-- Ordinary-kernel certificate for parent block `19`. -/
theorem treeParentWeight_block_19 : treeParentWeightBlock 19 = 10378 := by
  decide

/-- Ordinary-kernel certificate for parent block `20`. -/
theorem treeParentWeight_block_20 : treeParentWeightBlock 20 = 8248 := by
  decide

/-- Ordinary-kernel certificate for parent block `21`. -/
theorem treeParentWeight_block_21 : treeParentWeightBlock 21 = 8347 := by
  decide

/-- Ordinary-kernel certificate for parent block `22`. -/
theorem treeParentWeight_block_22 : treeParentWeightBlock 22 = 9655 := by
  decide

/-- Ordinary-kernel certificate for parent block `23`. -/
theorem treeParentWeight_block_23 : treeParentWeightBlock 23 = 7900 := by
  decide

/-- Ordinary-kernel certificate for parent block `24`. -/
theorem treeParentWeight_block_24 : treeParentWeightBlock 24 = 8072 := by
  decide

/-- Ordinary-kernel certificate for parent block `25`. -/
theorem treeParentWeight_block_25 : treeParentWeightBlock 25 = 8713 := by
  decide

/-- Ordinary-kernel certificate for parent block `26`. -/
theorem treeParentWeight_block_26 : treeParentWeightBlock 26 = 9504 := by
  decide

/-- Ordinary-kernel certificate for parent block `27`. -/
theorem treeParentWeight_block_27 : treeParentWeightBlock 27 = 8239 := by
  decide

/-- Ordinary-kernel certificate for parent block `28`. -/
theorem treeParentWeight_block_28 : treeParentWeightBlock 28 = 8966 := by
  decide

/-- Ordinary-kernel certificate for parent block `29`. -/
theorem treeParentWeight_block_29 : treeParentWeightBlock 29 = 9043 := by
  decide

/-- Ordinary-kernel certificate for parent block `30`. -/
theorem treeParentWeight_block_30 : treeParentWeightBlock 30 = 7970 := by
  decide

/-- Ordinary-kernel certificate for parent block `31`. -/
theorem treeParentWeight_block_31 : treeParentWeightBlock 31 = 9948 := by
  decide

/-- Ordinary-kernel certificate for parent block `32`. -/
theorem treeParentWeight_block_32 : treeParentWeightBlock 32 = 8258 := by
  decide

/-- Ordinary-kernel certificate for parent block `33`. -/
theorem treeParentWeight_block_33 : treeParentWeightBlock 33 = 9315 := by
  decide

/-- Ordinary-kernel certificate for parent block `34`. -/
theorem treeParentWeight_block_34 : treeParentWeightBlock 34 = 8742 := by
  decide

/-- Ordinary-kernel certificate for parent block `35`. -/
theorem treeParentWeight_block_35 : treeParentWeightBlock 35 = 8809 := by
  decide

/-- Ordinary-kernel certificate for parent block `36`. -/
theorem treeParentWeight_block_36 : treeParentWeightBlock 36 = 7974 := by
  decide

/-- Ordinary-kernel certificate for parent block `37`. -/
theorem treeParentWeight_block_37 : treeParentWeightBlock 37 = 8342 := by
  decide

/-- Ordinary-kernel certificate for parent block `38`. -/
theorem treeParentWeight_block_38 : treeParentWeightBlock 38 = 9049 := by
  decide

/-- Ordinary-kernel certificate for parent block `39`. -/
theorem treeParentWeight_block_39 : treeParentWeightBlock 39 = 8748 := by
  decide

/-- Ordinary-kernel certificate for parent block `40`. -/
theorem treeParentWeight_block_40 : treeParentWeightBlock 40 = 8756 := by
  decide

/-- Ordinary-kernel certificate for parent block `41`. -/
theorem treeParentWeight_block_41 : treeParentWeightBlock 41 = 8909 := by
  decide

/-- Ordinary-kernel certificate for parent block `42`. -/
theorem treeParentWeight_block_42 : treeParentWeightBlock 42 = 9057 := by
  decide

/-- Ordinary-kernel certificate for parent block `43`. -/
theorem treeParentWeight_block_43 : treeParentWeightBlock 43 = 9669 := by
  decide

/-- Ordinary-kernel certificate for parent block `44`. -/
theorem treeParentWeight_block_44 : treeParentWeightBlock 44 = 7863 := by
  decide

/-- Ordinary-kernel certificate for parent block `45`. -/
theorem treeParentWeight_block_45 : treeParentWeightBlock 45 = 8793 := by
  decide

/-- Ordinary-kernel certificate for parent block `46`. -/
theorem treeParentWeight_block_46 : treeParentWeightBlock 46 = 8962 := by
  decide

/-- Ordinary-kernel certificate for parent block `47`. -/
theorem treeParentWeight_block_47 : treeParentWeightBlock 47 = 8997 := by
  decide

/-- Ordinary-kernel certificate for parent block `48`. -/
theorem treeParentWeight_block_48 : treeParentWeightBlock 48 = 8830 := by
  decide

/-- Ordinary-kernel certificate for parent block `49`. -/
theorem treeParentWeight_block_49 : treeParentWeightBlock 49 = 8448 := by
  decide

/-- Ordinary-kernel certificate for parent block `50`. -/
theorem treeParentWeight_block_50 : treeParentWeightBlock 50 = 8542 := by
  decide

/-- Ordinary-kernel certificate for parent block `51`. -/
theorem treeParentWeight_block_51 : treeParentWeightBlock 51 = 8971 := by
  decide

/-- Ordinary-kernel certificate for parent block `52`. -/
theorem treeParentWeight_block_52 : treeParentWeightBlock 52 = 8324 := by
  decide

/-- Ordinary-kernel certificate for parent block `53`. -/
theorem treeParentWeight_block_53 : treeParentWeightBlock 53 = 8668 := by
  decide

/-- Ordinary-kernel certificate for parent block `54`. -/
theorem treeParentWeight_block_54 : treeParentWeightBlock 54 = 7635 := by
  decide

/-- Ordinary-kernel certificate for parent block `55`. -/
theorem treeParentWeight_block_55 : treeParentWeightBlock 55 = 9749 := by
  decide

/-- Ordinary-kernel certificate for parent block `56`. -/
theorem treeParentWeight_block_56 : treeParentWeightBlock 56 = 7950 := by
  decide

/-- Ordinary-kernel certificate for parent block `57`. -/
theorem treeParentWeight_block_57 : treeParentWeightBlock 57 = 9171 := by
  decide

/-- Ordinary-kernel certificate for parent block `58`. -/
theorem treeParentWeight_block_58 : treeParentWeightBlock 58 = 8711 := by
  decide

/-- Ordinary-kernel certificate for parent block `59`. -/
theorem treeParentWeight_block_59 : treeParentWeightBlock 59 = 8783 := by
  decide

/-- Ordinary-kernel certificate for parent block `60`. -/
theorem treeParentWeight_block_60 : treeParentWeightBlock 60 = 8947 := by
  decide

/-- Ordinary-kernel certificate for parent block `61`. -/
theorem treeParentWeight_block_61 : treeParentWeightBlock 61 = 8757 := by
  decide

/-- Ordinary-kernel certificate for parent block `62`. -/
theorem treeParentWeight_block_62 : treeParentWeightBlock 62 = 8536 := by
  decide

/-- Ordinary-kernel certificate for parent block `63`. -/
theorem treeParentWeight_block_63 : treeParentWeightBlock 63 = 9544 := by
  decide

/-- Exact kernel-certified tree count, assembled from 64 small blocks. -/
theorem treeN24_exact : TreeN24 = 559690 := by
  calc
    TreeN24 = ∑ r ∈ range 65536, treeParentWeight r :=
      treeN24_eq_sum_treeParentWeight
    _ = ∑ b ∈ range 64, treeParentWeightBlock b := by
      rw [show 65536 = 64 * 1024 by norm_num]
      exact sum_range_blocks treeParentWeight 1024 64
    _ = 559690 := by
      norm_num [Finset.sum_range_succ, treeParentWeight_block_0, treeParentWeight_block_1, treeParentWeight_block_2, treeParentWeight_block_3, treeParentWeight_block_4, treeParentWeight_block_5, treeParentWeight_block_6, treeParentWeight_block_7, treeParentWeight_block_8, treeParentWeight_block_9, treeParentWeight_block_10, treeParentWeight_block_11, treeParentWeight_block_12, treeParentWeight_block_13, treeParentWeight_block_14, treeParentWeight_block_15, treeParentWeight_block_16, treeParentWeight_block_17, treeParentWeight_block_18, treeParentWeight_block_19, treeParentWeight_block_20, treeParentWeight_block_21, treeParentWeight_block_22, treeParentWeight_block_23, treeParentWeight_block_24, treeParentWeight_block_25, treeParentWeight_block_26, treeParentWeight_block_27, treeParentWeight_block_28, treeParentWeight_block_29, treeParentWeight_block_30, treeParentWeight_block_31, treeParentWeight_block_32, treeParentWeight_block_33, treeParentWeight_block_34, treeParentWeight_block_35, treeParentWeight_block_36, treeParentWeight_block_37, treeParentWeight_block_38, treeParentWeight_block_39, treeParentWeight_block_40, treeParentWeight_block_41, treeParentWeight_block_42, treeParentWeight_block_43, treeParentWeight_block_44, treeParentWeight_block_45, treeParentWeight_block_46, treeParentWeight_block_47, treeParentWeight_block_48, treeParentWeight_block_49, treeParentWeight_block_50, treeParentWeight_block_51, treeParentWeight_block_52, treeParentWeight_block_53, treeParentWeight_block_54, treeParentWeight_block_55, treeParentWeight_block_56, treeParentWeight_block_57, treeParentWeight_block_58, treeParentWeight_block_59, treeParentWeight_block_60, treeParentWeight_block_61, treeParentWeight_block_62, treeParentWeight_block_63]
