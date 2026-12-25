namespace CollatzFiniteSupportTruncation

/-- Direct natural-number counter for rebel values in one shell. -/
def shellRebelNatCount (L k : ℕ) : ℕ :=
  (List.range' (2 ^ (L - 1)) (2 ^ (L - 1))).countP
    (fun x => decide (2 ^ k ≤ 3 ^ cycleOdds x k))

/-- The direct list computation is exactly the shell/Rebel intersection cardinality. -/
theorem shellRebel_inter_card_eq_natCount {L k : ℕ} (hL : 1 ≤ L) (hLk : L ≤ k) :
    (FiniteSupportShell L k ∩ RebelSet k).card = shellRebelNatCount L k := by
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    calc
      2 ^ L = 2 ^ (L - 1 + 1) := by rw [show L - 1 + 1 = L by omega]
      _ = 2 ^ (L - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (L - 1) := Nat.mul_comm _ _
  unfold shellRebelNatCount
  rw [← (List.nodup_range').card_eq_countP]
  symm
  refine Finset.card_bij (fun a ha => ⟨a, ?_⟩) ?_ ?_ ?_
  · have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hmem
    have hpowle : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hLk
    omega
  · intro a ha
    have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    have hrebel := (Finset.mem_filter.mp ha).2
    have hlo := List.left_le_of_mem_range' hmem
    have hupper : a < 2 ^ L := by
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hmem
      omega
    rw [Finset.mem_inter, mem_finiteSupportShell, mem_RebelSet]
    exact ⟨⟨hlo, hupper⟩, hrebel⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    exact Fin.ext_iff.mp heq
  · intro b hb
    rw [Finset.mem_inter, mem_finiteSupportShell, mem_RebelSet] at hb
    refine ⟨b.val, ?_, Fin.ext rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply List.mem_toFinset.mpr
      apply List.mem_range'.mpr
      refine ⟨b.val - 2 ^ (L - 1), by omega, by omega⟩
    · exact hb.2

end CollatzFiniteSupportTruncation
