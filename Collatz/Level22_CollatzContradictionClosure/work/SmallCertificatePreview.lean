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

/-- Bounded Boolean search for an accelerated-orbit hit of one. -/
def reachesOneWithin (n bound : ℕ) : Bool :=
  (List.range bound).any (fun k => acceleratedOrbit n k == 1)

/-- Soundness does not depend on the particular time bound. -/
theorem reachesOne_of_reachesOneWithin {n bound : ℕ}
    (h : reachesOneWithin n bound = true) : ReachesOne n := by
  simp only [reachesOneWithin, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨k, _hk, hk1⟩ := h
  exact ⟨k, hk1⟩

/-- The full finite certificate over natural list representatives. -/
theorem reachesOneWithin_all_1_4096 :
    (List.range' 1 4096).all (fun n => reachesOneWithin n 151) = true := by
  decide

theorem reachesOne_of_mem_1_4096 {n : ℕ}
    (hn : n ∈ List.range' 1 4096) : ReachesOne n := by
  have hall := reachesOneWithin_all_1_4096
  rw [List.all_eq_true] at hall
  exact reachesOne_of_reachesOneWithin (hall n hn)

theorem reachesOne_of_pos_of_le_4096 {n : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 4096) :
    ReachesOne n := by
  apply reachesOne_of_mem_1_4096
  exact List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩

end CollatzContradictionClosure
