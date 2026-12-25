import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

/- Generated deterministically by generate_certificate.py.  This standalone
wrapper supplies only the canonical definitions needed by the finite component. -/
namespace CollatzNonDescentRigidity

def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

end CollatzNonDescentRigidity

namespace CollatzNonDescentRigidity.Finite

/-- Fused search for the first strict descent below the starting value.
The current orbit value is carried along, so each candidate costs one step. -/
def descentSearch (n current elapsed : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
      let next := acceleratedStep current
      if next < n then some (elapsed + 1)
      else descentSearch n next (elapsed + 1) fuel

/-- Search from time zero with the supplied fuel. -/
def firstDescent (n fuel : ℕ) : Option ℕ := descentSearch n n 0 fuel

/-- The local orbit equations keep this component independent of other proof APIs. -/
@[simp] theorem orbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem orbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Soundness and firstness of the fused search. -/
theorem descentSearch_some {n current elapsed fuel k : ℕ}
    (hc : current = acceleratedOrbit n elapsed)
    (h : descentSearch n current elapsed fuel = some k) :
    elapsed < k ∧ k ≤ elapsed + fuel ∧ acceleratedOrbit n k < n ∧
      ∀ j, elapsed < j → j < k → ¬ acceleratedOrbit n j < n := by
  induction fuel generalizing current elapsed with
  | zero => simp [descentSearch] at h
  | succ fuel ih =>
      rw [descentSearch] at h
      by_cases hd : acceleratedStep current < n
      · simp [hd] at h
        subst k
        have hnext : acceleratedOrbit n (elapsed + 1) = acceleratedStep current := by
          rw [orbit_succ, ← hc]
        exact ⟨by omega, by omega, by simpa [hnext] using hd, by omega⟩
      · have hrec : descentSearch n (acceleratedStep current) (elapsed + 1) fuel = some k := by
          simpa [hd] using h
        have hc' : acceleratedStep current = acceleratedOrbit n (elapsed + 1) := by
          rw [orbit_succ, ← hc]
        obtain ⟨hlo, hhi, hk, hfirst⟩ := ih hc' hrec
        refine ⟨by omega, by omega, hk, ?_⟩
        intro j hj hjk
        by_cases hje : j = elapsed + 1
        · subst j
          simpa [← hc'] using hd
        · exact hfirst j (by omega) hjk

/-- A returned time is positive, within fuel, a descent, and earliest. -/
theorem firstDescent_some {n fuel k : ℕ} (h : firstDescent n fuel = some k) :
    1 ≤ k ∧ k ≤ fuel ∧ acceleratedOrbit n k < n ∧
      ∀ j, 1 ≤ j → j < k → ¬ acceleratedOrbit n j < n := by
  obtain ⟨hlo, hhi, hk, hfirst⟩ :=
    descentSearch_some (n := n) (current := n) (elapsed := 0) (fuel := fuel) (k := k)
      (by simp) (by simpa [firstDescent] using h)
  exact ⟨by omega, by omega, hk, fun j hj ↦ hfirst j (by omega)⟩

/-- `IsFirstDescent n k` includes both descent and absence of every earlier descent. -/
def IsFirstDescent (n k : ℕ) : Prop :=
  1 ≤ k ∧ acceleratedOrbit n k < n ∧
    ∀ j, 1 ≤ j → j < k → ¬ acceleratedOrbit n j < n

/-- Per-input Boolean certificate.  Besides the requested size bound, it checks
the sharp maximum 81 and its two maximizers.  In particular, 27 is not maximal. -/
def smallDescentCheck (n : ℕ) : Bool :=
  match firstDescent n (12 * Nat.size n) with
  | none => false
  | some k => decide (k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407))

theorem smallDescentCheck_sound {n : ℕ} (h : smallDescentCheck n = true) :
    ∃ k, IsFirstDescent n k ∧ k ≤ 12 * Nat.size n ∧ k ≤ 81 ∧
      (k = 81 → n = 703 ∨ n = 1407) := by
  cases hk : firstDescent n (12 * Nat.size n) with
  | none => simp [smallDescentCheck, hk] at h
  | some k =>
      have hraw : k ≤ 81 ∧ (¬ k = 81 ∨ n = 703 ∨ n = 1407) := by
        simpa [smallDescentCheck, hk] using h
      have hmax : k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407) := by
        refine ⟨hraw.1, fun hk81 => ?_⟩
        rcases hraw.2 with hne | hn
        · exact (hne hk81).elim
        · exact hn
      obtain ⟨hk1, hkbound, hkdrop, hkfirst⟩ := firstDescent_some hk
      exact ⟨k, ⟨hk1, hkdrop, hkfirst⟩, hkbound, hmax⟩

/-- A Boolean certificate for at most 256 consecutive inputs. -/
def descentChunkCertified (start len : ℕ) : Bool :=
  (List.range len).all fun i ↦ smallDescentCheck (start + i)

/-- The strengthened proposition certified by one Boolean interval check. -/
def DescentCertified (start len : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → n < start + len →
    ∃ k, IsFirstDescent n k ∧ k ≤ 12 * Nat.size n ∧ k ≤ 81 ∧
      (k = 81 → n = 703 ∨ n = 1407)

theorem descentChunkCertified_sound {start len : ℕ}
    (h : descentChunkCertified start len = true) : DescentCertified start len := by
  intro n hlo hhi
  have hmem : n - start ∈ List.range len := List.mem_range.mpr (by omega)
  have hi := List.all_eq_true.mp h (n - start) hmem
  have hn : start + (n - start) = n := by omega
  rw [hn] at hi
  exact smallDescentCheck_sound hi

theorem descentCertified_union {start left right : ℕ}
    (hl : DescentCertified start left)
    (hr : DescentCertified (start + left) right) :
    DescentCertified start (left + right) := by
  intro n hlo hhi
  by_cases hn : n < start + left
  · exact hl n hlo hn
  · exact hr n (by omega) (by omega)

/-- Ordinary `decide` certificate for `3 ≤ n < 259` (256 inputs). -/
theorem descent_chunk_000 : descentChunkCertified 3 256 = true := by decide

/-- Ordinary `decide` certificate for `259 ≤ n < 515` (256 inputs). -/
theorem descent_chunk_001 : descentChunkCertified 259 256 = true := by decide

/-- Ordinary `decide` certificate for `515 ≤ n < 771` (256 inputs). -/
theorem descent_chunk_002 : descentChunkCertified 515 256 = true := by decide

/-- Ordinary `decide` certificate for `771 ≤ n < 1027` (256 inputs). -/
theorem descent_chunk_003 : descentChunkCertified 771 256 = true := by decide

/-- Ordinary `decide` certificate for `1027 ≤ n < 1283` (256 inputs). -/
theorem descent_chunk_004 : descentChunkCertified 1027 256 = true := by decide

/-- Ordinary `decide` certificate for `1283 ≤ n < 1539` (256 inputs). -/
theorem descent_chunk_005 : descentChunkCertified 1283 256 = true := by decide

/-- Ordinary `decide` certificate for `1539 ≤ n < 1795` (256 inputs). -/
theorem descent_chunk_006 : descentChunkCertified 1539 256 = true := by decide

/-- Ordinary `decide` certificate for `1795 ≤ n < 2051` (256 inputs). -/
theorem descent_chunk_007 : descentChunkCertified 1795 256 = true := by decide

/-- Ordinary `decide` certificate for `2051 ≤ n < 2307` (256 inputs). -/
theorem descent_chunk_008 : descentChunkCertified 2051 256 = true := by decide

/-- Ordinary `decide` certificate for `2307 ≤ n < 2563` (256 inputs). -/
theorem descent_chunk_009 : descentChunkCertified 2307 256 = true := by decide

/-- Ordinary `decide` certificate for `2563 ≤ n < 2819` (256 inputs). -/
theorem descent_chunk_010 : descentChunkCertified 2563 256 = true := by decide

/-- Ordinary `decide` certificate for `2819 ≤ n < 3075` (256 inputs). -/
theorem descent_chunk_011 : descentChunkCertified 2819 256 = true := by decide

/-- Ordinary `decide` certificate for `3075 ≤ n < 3331` (256 inputs). -/
theorem descent_chunk_012 : descentChunkCertified 3075 256 = true := by decide

/-- Ordinary `decide` certificate for `3331 ≤ n < 3587` (256 inputs). -/
theorem descent_chunk_013 : descentChunkCertified 3331 256 = true := by decide

/-- Ordinary `decide` certificate for `3587 ≤ n < 3843` (256 inputs). -/
theorem descent_chunk_014 : descentChunkCertified 3587 256 = true := by decide

/-- Ordinary `decide` certificate for `3843 ≤ n < 4096` (253 inputs). -/
theorem descent_chunk_015 : descentChunkCertified 3843 253 = true := by decide

/-- The requested value at 27, computed by the same fused search. -/
theorem firstDescent_27 : firstDescent 27 60 = some 59 := by decide

theorem isFirstDescent_27 : IsFirstDescent 27 59 := by
  obtain ⟨hk1, _hkbound, hkdrop, hkfirst⟩ := firstDescent_some firstDescent_27
  exact ⟨hk1, hkdrop, hkfirst⟩

theorem descent_27_value : acceleratedOrbit 27 59 = 23 := by decide

/-- The actual maximum is attained at both 703 and 1407, not at 27. -/
theorem firstDescent_703 : firstDescent 703 120 = some 81 := by decide

theorem isFirstDescent_703 : IsFirstDescent 703 81 := by
  obtain ⟨hk1, _hkbound, hkdrop, hkfirst⟩ := firstDescent_some firstDescent_703
  exact ⟨hk1, hkdrop, hkfirst⟩

theorem descent_703_value : acceleratedOrbit 703 81 = 628 := by decide

theorem firstDescent_1407 : firstDescent 1407 132 = some 81 := by decide

theorem isFirstDescent_1407 : IsFirstDescent 1407 81 := by
  obtain ⟨hk1, _hkbound, hkdrop, hkfirst⟩ := firstDescent_some firstDescent_1407
  exact ⟨hk1, hkdrop, hkfirst⟩

theorem descent_1407_value : acceleratedOrbit 1407 81 = 1256 := by decide

/-- Balanced logical union of the sixteen small certificates; this is not a
monolithic enumeration.  The length 4093 gives `3 + 4093 = 4096`. -/
theorem descentCertified_3_4093 : DescentCertified 3 4093 :=
  (descentCertified_union
    (descentCertified_union
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_000)
          (descentChunkCertified_sound descent_chunk_001))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_002)
          (descentChunkCertified_sound descent_chunk_003)))
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_004)
          (descentChunkCertified_sound descent_chunk_005))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_006)
          (descentChunkCertified_sound descent_chunk_007))))
    (descentCertified_union
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_008)
          (descentChunkCertified_sound descent_chunk_009))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_010)
          (descentChunkCertified_sound descent_chunk_011)))
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_012)
          (descentChunkCertified_sound descent_chunk_013))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_014)
          (descentChunkCertified_sound descent_chunk_015)))))

/-- Every requested input has an earliest descent within its individual size bound. -/
theorem smallDescent_below_4096 {n : ℕ} (hn3 : 3 ≤ n) (hn : n < 4096) :
    ∃ k, IsFirstDescent n k ∧ k ≤ 12 * Nat.size n ∧ k ≤ 81 ∧
      (k = 81 → n = 703 ∨ n = 1407) := by
  exact descentCertified_3_4093 n hn3 (by omega)

/-- The requested finite drop statement; no convergence or global drift is asserted. -/
theorem exists_descent_below_4096 {n : ℕ} (hn3 : 3 ≤ n) (hn : n < 4096) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 * Nat.size n ∧ acceleratedOrbit n k < n := by
  obtain ⟨k, hkfirst, hkbound, _hk81, _hkmax⟩ := smallDescent_below_4096 hn3 hn
  exact ⟨k, hkfirst.1, hkbound, hkfirst.2.1⟩

/-- The sharp maximum and its complete set of maximizers on the certified range. -/
theorem firstDescent_maximum_81 :
    IsFirstDescent 703 81 ∧ IsFirstDescent 1407 81 ∧
      ∀ n : ℕ, 3 ≤ n → n < 4096 →
        ∃ k, IsFirstDescent n k ∧ k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407) := by
  refine ⟨isFirstDescent_703, isFirstDescent_1407, ?_⟩
  intro n hn3 hn
  obtain ⟨k, hkfirst, _hkbound, hk81, hkmax⟩ := smallDescent_below_4096 hn3 hn
  exact ⟨k, hkfirst, hk81, hkmax⟩

/-- Explicit refutation of the requested claim that 27 is the unique maximum. -/
theorem firstDescent_27_not_unique_maximum :
    ∃ n : ℕ, 3 ≤ n ∧ n < 4096 ∧ n ≠ 27 ∧
      ∃ k, IsFirstDescent n k ∧ 59 < k := by
  exact ⟨703, by decide, by decide, by decide, 81, isFirstDescent_703, by decide⟩

end CollatzNonDescentRigidity.Finite

#print axioms CollatzNonDescentRigidity.Finite.firstDescent_27_not_unique_maximum
#print axioms CollatzNonDescentRigidity.Finite.exists_descent_below_4096
#print axioms CollatzNonDescentRigidity.Finite.firstDescent_maximum_81
