
/-- `13` is the least natural constant valid on the entire certified range. -/
theorem finite_c13_isLeast {c : Nat}
    (hc : ∀ n ∈ Finset.Icc 3 65535, DropWithin c n) : 13 ≤ c := by
  by_contra hlt
  have hc12 : c ≤ 12 := by omega
  obtain ⟨k, hk, hdrop⟩ := hc 31 (by decide)
  rw [Finset.mem_Icc] at hk
  have hsize : Nat.size 31 = 5 := by decide
  have hk61 : k ∈ Finset.Icc 1 61 := by
    rw [Finset.mem_Icc]
    rw [hsize] at hk
    omega
  have hno := n31_first_drop.2.2 k hk61
  exact (not_le_of_gt hdrop) hno

#print axioms finite_c13_isLeast
