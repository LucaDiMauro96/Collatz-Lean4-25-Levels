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

/-- Full linear-fuel certificate over all 4096 natural representatives. -/
theorem reachesOneFuel_all_1_4096 :
    (List.range' 1 4096).all (fun n => reachesOneFuel n 150) = true := by
  decide

end CollatzContradictionClosure
