import Collatz.Level8_CompleteCollatzConjecture.work.bit_sieve.components.Chunks

namespace BitRunSieve

/-- Ordinary-kernel certificate: every `3 ≤ n < 4096` has a strict bit-size
descent at some `1 ≤ k ≤ 88`.  The bound 60 would be false at 27. -/
theorem size_descent_88_finite :
    ∀ n : Fin 4096, 3 ≤ n.val → ∃ k : Fin 89, 1 ≤ k.val ∧
      Nat.size (acceleratedOrbit n k) < Nat.size n := by
  intro n hn3
  generalize hq : n.val / 256 = q
  have hq : q < 16 := by omega
  interval_cases q
  · have hn : n.val = 0 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 0 + n.val % 256 := by omega
    rw [hn]
    apply descentRange_0_256 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩
    change 3 ≤ 0 + n.val % 256
    omega
  · have hn : n.val = 256 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 256 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_256_512 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 512 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 512 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_512_768 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 768 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 768 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_768_1024 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1024 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1024 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_1024_1280 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1280 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1280 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_1280_1536 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1536 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1536 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_1536_1792 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1792 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1792 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_1792_2048 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2048 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2048 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_2048_2304 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2304 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2304 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_2304_2560 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2560 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2560 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_2560_2816 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2816 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2816 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_2816_3072 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3072 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3072 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_3072_3328 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3328 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3328 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_3328_3584 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3584 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3584 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_3584_3840 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3840 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3840 + n.val % 256 := by omega
    rw [hn]
    exact descentRange_3840_4096 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)

/-- Ordinary-kernel certificate: every `1 ≤ n < 4096` reaches one at time at
most 150 (the maximum, attained at 3711). -/
theorem reachesOne_finite :
    ∀ n : Fin 4096, 1 ≤ n.val → ∃ m : Fin 151,
      acceleratedOrbit n m = 1 := by
  intro n hnpos
  generalize hq : n.val / 256 = q
  have hq : q < 16 := by omega
  interval_cases q
  · have hn : n.val = 0 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 0 + n.val % 256 := by omega
    rw [hn]
    apply reachesOneRange_0_256 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩
    change 1 ≤ 0 + n.val % 256
    omega
  · have hn : n.val = 256 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 256 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_256_512 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 512 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 512 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_512_768 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 768 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 768 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_768_1024 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1024 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1024 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_1024_1280 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1280 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1280 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_1280_1536 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1536 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1536 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_1536_1792 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 1792 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 1792 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_1792_2048 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2048 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2048 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_2048_2304 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2304 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2304 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_2304_2560 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2560 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2560 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_2560_2816 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 2816 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 2816 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_2816_3072 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3072 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3072 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_3072_3328 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3328 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3328 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_3328_3584 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3584 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3584 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_3584_3840 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)
  · have hn : n.val = 3840 + n.val % 256 := by
      calc
        n.val = n.val % 256 + 256 * (n.val / 256) := (Nat.mod_add_div _ _).symm
        _ = 3840 + n.val % 256 := by omega
    rw [hn]
    exact reachesOneRange_3840_4096 ⟨n.val % 256, Nat.mod_lt _ (by norm_num)⟩ (by omega)

end BitRunSieve

#print axioms BitRunSieve.size_descent_88_finite
#print axioms BitRunSieve.reachesOne_finite
