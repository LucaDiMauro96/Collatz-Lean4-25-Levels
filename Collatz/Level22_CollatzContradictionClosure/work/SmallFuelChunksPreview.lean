import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace CollatzContradictionClosure

def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

abbrev ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Linear-time bounded search: the orbit is traversed only once. -/
def reachesOneFuel (n : ℕ) : ℕ → Bool
  | 0 => n == 1
  | fuel + 1 => n == 1 || reachesOneFuel (acceleratedStep n) fuel

theorem reachesOne_of_reachesOneFuel {n fuel : ℕ}
    (h : reachesOneFuel n fuel = true) : ReachesOne n := by
  induction fuel generalizing n with
  | zero =>
      simp only [reachesOneFuel, beq_iff_eq] at h
      subst n
      exact ⟨0, rfl⟩
  | succ fuel ih =>
      simp only [reachesOneFuel, Bool.or_eq_true, beq_iff_eq] at h
      cases h with
      | inl hn =>
          subst n
          exact ⟨0, rfl⟩
      | inr htail =>
          obtain ⟨k, hk⟩ := ih (n := acceleratedStep n) htail
          exact ⟨k + 1, (Function.iterate_succ_apply acceleratedStep k n).trans hk⟩

/-- Kernel certificate for the 256-value chunk starting at 1. -/
theorem reachesOneFuel_all_1_256 :
    (List.range' 1 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 257. -/
theorem reachesOneFuel_all_257_256 :
    (List.range' 257 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 513. -/
theorem reachesOneFuel_all_513_256 :
    (List.range' 513 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 769. -/
theorem reachesOneFuel_all_769_256 :
    (List.range' 769 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1025. -/
theorem reachesOneFuel_all_1025_256 :
    (List.range' 1025 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1281. -/
theorem reachesOneFuel_all_1281_256 :
    (List.range' 1281 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1537. -/
theorem reachesOneFuel_all_1537_256 :
    (List.range' 1537 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1793. -/
theorem reachesOneFuel_all_1793_256 :
    (List.range' 1793 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2049. -/
theorem reachesOneFuel_all_2049_256 :
    (List.range' 2049 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2305. -/
theorem reachesOneFuel_all_2305_256 :
    (List.range' 2305 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2561. -/
theorem reachesOneFuel_all_2561_256 :
    (List.range' 2561 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2817. -/
theorem reachesOneFuel_all_2817_256 :
    (List.range' 2817 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3073. -/
theorem reachesOneFuel_all_3073_256 :
    (List.range' 3073 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3329. -/
theorem reachesOneFuel_all_3329_256 :
    (List.range' 3329 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3585. -/
theorem reachesOneFuel_all_3585_256 :
    (List.range' 3585 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3841. -/
theorem reachesOneFuel_all_3841_256 :
    (List.range' 3841 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Membership soundness for any 256-value chunk. -/
theorem reachesOne_of_mem_fuel_chunk {start n : ℕ}
    (hcert : (List.range' start 256).all (fun n => reachesOneFuel n 150) = true)
    (hn : n ∈ List.range' start 256) : ReachesOne n := by
  rw [List.all_eq_true] at hcert
  exact reachesOne_of_reachesOneFuel (hcert n hn)

/-- Every positive integer through 4096 reaches one, by sixteen separate
ordinary-decide kernel certificates. -/
theorem reachesOne_of_pos_of_le_4096 {n : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 4096) :
    ReachesOne n := by
  by_cases h256 : n ≤ 256
  · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1_256
      (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  · by_cases h512 : n ≤ 512
    · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_257_256
        (List.mem_range'.mpr ⟨n - 257, by omega, by omega⟩)
    · by_cases h768 : n ≤ 768
      · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_513_256
          (List.mem_range'.mpr ⟨n - 513, by omega, by omega⟩)
      · by_cases h1024 : n ≤ 1024
        · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_769_256
            (List.mem_range'.mpr ⟨n - 769, by omega, by omega⟩)
        · by_cases h1280 : n ≤ 1280
          · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1025_256
              (List.mem_range'.mpr ⟨n - 1025, by omega, by omega⟩)
          · by_cases h1536 : n ≤ 1536
            · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1281_256
                (List.mem_range'.mpr ⟨n - 1281, by omega, by omega⟩)
            · by_cases h1792 : n ≤ 1792
              · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1537_256
                  (List.mem_range'.mpr ⟨n - 1537, by omega, by omega⟩)
              · by_cases h2048 : n ≤ 2048
                · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1793_256
                    (List.mem_range'.mpr ⟨n - 1793, by omega, by omega⟩)
                · by_cases h2304 : n ≤ 2304
                  · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2049_256
                      (List.mem_range'.mpr ⟨n - 2049, by omega, by omega⟩)
                  · by_cases h2560 : n ≤ 2560
                    · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2305_256
                        (List.mem_range'.mpr ⟨n - 2305, by omega, by omega⟩)
                    · by_cases h2816 : n ≤ 2816
                      · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2561_256
                          (List.mem_range'.mpr ⟨n - 2561, by omega, by omega⟩)
                      · by_cases h3072 : n ≤ 3072
                        · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2817_256
                            (List.mem_range'.mpr ⟨n - 2817, by omega, by omega⟩)
                        · by_cases h3328 : n ≤ 3328
                          · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3073_256
                              (List.mem_range'.mpr ⟨n - 3073, by omega, by omega⟩)
                          · by_cases h3584 : n ≤ 3584
                            · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3329_256
                                (List.mem_range'.mpr ⟨n - 3329, by omega, by omega⟩)
                            · by_cases h3840 : n ≤ 3840
                              · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3585_256
                                  (List.mem_range'.mpr ⟨n - 3585, by omega, by omega⟩)
                              · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3841_256
                                  (List.mem_range'.mpr ⟨n - 3841, by omega, by omega⟩)

end CollatzContradictionClosure
