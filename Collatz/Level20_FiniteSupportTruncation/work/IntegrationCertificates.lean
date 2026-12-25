import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace CollatzFiniteSupportTruncation

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The endpoint after `k` accelerated steps. -/
def acceleratedOrbit (n k : ℕ) : ℕ :=
  acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- The number of odd inputs among the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- The additive constant in the exact accelerated affine formula. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleOdds_le (n k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · simpa [cycleOdds, h] using ih.trans (Nat.le_succ k)
      · simpa [cycleOdds, h] using Nat.succ_le_succ ih

theorem two_mul_acceleratedStep (n : ℕ) :
    2 * acceleratedStep n = if Even n then n else 3 * n + 1 := by
  by_cases h : Even n
  · simp [acceleratedStep, h, Nat.two_mul_div_two_of_even h]
  · have hOdd : Odd n := Nat.not_even_iff_odd.mp h
    have hn : n % 2 = 1 := Nat.odd_iff.mp hOdd
    have hEven : Even (3 * n + 1) := by
      rw [Nat.even_iff]
      omega
    simp [acceleratedStep, h, Nat.two_mul_div_two_of_even hEven]

/-- The exact affine identity, with no truncating subtraction. -/
theorem affine_identity (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  induction k with
  | zero => simp [acceleratedOrbit]
  | succ k ih =>
      have hs := two_mul_acceleratedStep (acceleratedOrbit n k)
      by_cases h : Even (acceleratedOrbit n k)
      · rw [if_pos h] at hs
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [acceleratedOrbit_succ, pow_succ]
                ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [hs]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
          _ = 3 ^ cycleOdds n (k + 1) * n + cycleCorrection n (k + 1) := by
                simp [cycleOdds, cycleCorrection, h]
      · rw [if_neg h] at hs
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [acceleratedOrbit_succ, pow_succ]
                ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by rw [hs]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
                rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
                (3 * cycleCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                ring
          _ = 3 ^ cycleOdds n (k + 1) * n + cycleCorrection n (k + 1) := by
                simp [cycleOdds, cycleCorrection, h]

/-- The odd-step recurrence for the sharp correction cap. -/
theorem correctionCap_odd (S k : ℕ) (hSk : S ≤ k) :
    (3 ^ (S + 1) - 2 ^ (S + 1)) * 2 ^ (k + 1 - (S + 1)) =
      3 * ((3 ^ S - 2 ^ S) * 2 ^ (k - S)) + 2 ^ k := by
  have h23 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
  have hsub : 3 ^ (S + 1) - 2 ^ (S + 1) = 3 * (3 ^ S - 2 ^ S) + 2 ^ S := by
    simp only [pow_succ]
    omega
  have hpow : 2 ^ S * 2 ^ (k - S) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hSk]
  rw [show k + 1 - (S + 1) = k - S by omega, hsub, add_mul, ← mul_assoc, hpow]

/-- The sharp uniform bound on the affine correction. -/
theorem cycleCorrection_le (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ (k - cycleOdds n k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
      by_cases h : Even (acceleratedOrbit n k)
      · simp only [cycleOdds, cycleCorrection, if_pos h, Nat.add_zero]
        exact ih.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · simp only [cycleOdds, cycleCorrection, if_neg h]
        rw [correctionCap_odd (cycleOdds n k) k hSk]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) (2 ^ k)

/-- Arithmetic used in the `3 ^ S ≤ 2 ^ k` case of quasi-rebel capture. -/
theorem affine_shell_inequality {a n p q C : ℕ} (ha : a ≤ n)
    (hmain : p * n ≤ q * n + C) (hqp : q ≤ p) :
    p * a ≤ q * a + C := by
  have hsub : (p - q) * n ≤ C := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    simpa [Nat.add_comm] using hmain
  have hsub_a : (p - q) * a ≤ C :=
    (Nat.mul_le_mul_left (p - q) ha).trans hsub
  calc
    p * a = q * a + (p - q) * a := by
      rw [← add_mul, Nat.add_sub_of_le hqp]
    _ ≤ q * a + C := Nat.add_le_add_left hsub_a _

/-- The exact numerical quasi-rebel inequality for a non-dropping endpoint. -/
theorem quasiRebel_inequality_of_size {n L k : ℕ} (hsize : Nat.size n = L)
    (hL : 2 ≤ L) (hdrop : n ≤ acceleratedOrbit n k) :
    2 ^ k * 2 ^ (L - 1) ≤
      3 ^ cycleOdds n k * 2 ^ (L - 1) +
        (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ (k - cycleOdds n k) := by
  have ha : 2 ^ (L - 1) ≤ n := Nat.lt_size.mp (by omega)
  have hmain : 2 ^ k * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
    calc
      2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k := Nat.mul_le_mul_left _ hdrop
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k
  have hcap := cycleCorrection_le n k
  by_cases h : 3 ^ cycleOdds n k ≤ 2 ^ k
  · exact (affine_shell_inequality ha hmain h).trans
      (Nat.add_le_add_left hcap _)
  · exact (Nat.mul_le_mul_right _ (Nat.le_of_not_ge h)).trans (Nat.le_add_right _ _)

/-- Canonical residue representative modulo `2 ^ k`. -/
def residue (n k : ℕ) : Fin (2 ^ k) :=
  ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

@[simp] theorem residue_val_of_lt {n k : ℕ} (h : n < 2 ^ k) :
    (residue n k).val = n := by
  simp [residue, Nat.mod_eq_of_lt h]

/-- The shell of residues whose binary size is `L`; for `L = 0` it is empty. -/
def FiniteSupportShell (L k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => 2 ^ (L - 1) ≤ x.val ∧ x.val < 2 ^ L

@[simp] theorem mem_FiniteSupportShell {L k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ FiniteSupportShell L k ↔ 2 ^ (L - 1) ≤ x.val ∧ x.val < 2 ^ L := by
  simp [FiniteSupportShell]

@[simp] theorem FiniteSupportShell_zero (k : ℕ) : FiniteSupportShell 0 k = ∅ := by
  ext x
  simp only [mem_FiniteSupportShell, Nat.zero_sub, pow_zero, Finset.notMem_empty,
    iff_false]
  omega

/-- This definition is deliberately not `RebelSet`: its inequality includes the correction cap. -/
def QuasiRebelSet (L k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x =>
    2 ^ k * 2 ^ (L - 1) ≤
      3 ^ cycleOdds x.val k * 2 ^ (L - 1) +
        (3 ^ cycleOdds x.val k - 2 ^ cycleOdds x.val k) * 2 ^ (k - cycleOdds x.val k)

@[simp] theorem mem_QuasiRebelSet {L k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ QuasiRebelSet L k ↔
      2 ^ k * 2 ^ (L - 1) ≤
        3 ^ cycleOdds x.val k * 2 ^ (L - 1) +
          (3 ^ cycleOdds x.val k - 2 ^ cycleOdds x.val k) *
            2 ^ (k - cycleOdds x.val k) := by
  simp [QuasiRebelSet]

/-- The original rebel predicate, kept separate from `QuasiRebelSet`. -/
def RebelSet (k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => 2 ^ k ≤ 3 ^ cycleOdds x.val k

@[simp] theorem mem_RebelSet {k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ RebelSet k ↔ 2 ^ k ≤ 3 ^ cycleOdds x.val k := by
  simp [RebelSet]

theorem size_bounds {n L : ℕ} (hsize : Nat.size n = L) (hL : 1 ≤ L) :
    2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by
  constructor
  · exact Nat.lt_size.mp (by omega)
  · simpa [hsize] using Nat.lt_size_self n

theorem size_lt_two_pow {n L k : ℕ} (hsize : Nat.size n = L) (hLk : L ≤ k) :
    n < 2 ^ k := by
  have hn : n < 2 ^ L := by simpa [hsize] using Nat.lt_size_self n
  exact hn.trans_le (Nat.pow_le_pow_right (by decide) hLk)

theorem residue_mem_FiniteSupportShell {n L k : ℕ} (hsize : Nat.size n = L)
    (hL : 1 ≤ L) (hLk : L ≤ k) :
    residue n k ∈ FiniteSupportShell L k := by
  have hk : n < 2 ^ k := size_lt_two_pow hsize hLk
  rw [mem_FiniteSupportShell, residue_val_of_lt hk]
  exact size_bounds hsize hL

/-- Quasi-rebel capture of the canonical residue of a non-dropping orbit endpoint. -/
theorem residue_mem_shell_inter_QuasiRebelSet {n L k : ℕ} (hsize : Nat.size n = L)
    (hL : 2 ≤ L) (hLk : L ≤ k) (hdrop : n ≤ acceleratedOrbit n k) :
    residue n k ∈ FiniteSupportShell L k ∩ QuasiRebelSet L k := by
  have hk : n < 2 ^ k := size_lt_two_pow hsize hLk
  rw [Finset.mem_inter]
  refine ⟨residue_mem_FiniteSupportShell hsize (by omega) hLk, ?_⟩
  rw [mem_QuasiRebelSet, residue_val_of_lt hk]
  exact quasiRebel_inequality_of_size hsize hL hdrop

/-- Under the additional numerical rebel inequality, the same residue is rebel. -/
theorem residue_mem_shell_inter_RebelSet {n L k : ℕ} (hsize : Nat.size n = L)
    (hL : 1 ≤ L) (hLk : L ≤ k) (hrebel : 2 ^ k ≤ 3 ^ cycleOdds n k) :
    residue n k ∈ FiniteSupportShell L k ∩ RebelSet k := by
  have hk : n < 2 ^ k := size_lt_two_pow hsize hLk
  rw [Finset.mem_inter]
  refine ⟨residue_mem_FiniteSupportShell hsize hL hLk, ?_⟩
  rw [mem_RebelSet, residue_val_of_lt hk]
  exact hrebel

/-- Level 19-compatible name for the exact affine identity. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k = 3 ^ cycleOdds n k * n + cycleCorrection n k :=
  affine_identity n k

/-- Level 19-compatible name for the sharp correction bound. -/
theorem cycleCorrection_bound (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ (k - cycleOdds n k) :=
  cycleCorrection_le n k

/-- A small explicit check that quasi-rebel membership does not imply rebel membership. -/
theorem quasiRebel_not_rebel_example :
    (⟨1, by decide⟩ : Fin (2 ^ 2)) ∈ QuasiRebelSet 1 2 ∧
      (⟨1, by decide⟩ : Fin (2 ^ 2)) ∉ RebelSet 2 := by
  decide

/-- Shared orbit semantics, copied without duplicating the canonical core. -/
theorem acceleratedOrbit_succ_apply (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  exact acceleratedOrbit_succ n 0

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

theorem acceleratedStep_of_even {n : ℕ} (h : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
  simp [acceleratedStep, hn]

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [acceleratedStep_of_even h]
    obtain ⟨q, hq⟩ := h
    rw [hq]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [acceleratedStep_of_odd ho]
    exact Nat.div_pos (by omega) (by norm_num)

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  simp [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedOrbit_zero_start (k : ℕ) : acceleratedOrbit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ih, acceleratedStep_zero]

@[simp] theorem acceleratedOrbit_two_one : acceleratedOrbit 2 1 = 1 := by
  simp

/-- Reaching one means that some accelerated iterate is exactly one.
In particular, merely dropping below the initial value is not enough. -/
def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Nonreaching is the negation of the existence of an iterate equal to one. -/
def NeverReachesOne (n : ℕ) : Prop := ¬ ReachesOne n

theorem reachesOne_iff_exists (n : ℕ) :
    ReachesOne n ↔ ∃ k : ℕ, acceleratedOrbit n k = 1 := Iff.rfl

theorem neverReachesOne_iff_forall_orbit_ne_one (n : ℕ) :
    NeverReachesOne n ↔ ∀ k : ℕ, acceleratedOrbit n k ≠ 1 := by
  constructor
  · intro h k hk
    exact h ⟨k, hk⟩
  · intro h hr
    obtain ⟨k, hk⟩ := hr
    exact h k hk

theorem neverReachesOne_zero : NeverReachesOne 0 := by
  rw [neverReachesOne_iff_forall_orbit_ne_one]
  intro k
  rw [acceleratedOrbit_zero_start]
  norm_num

theorem reachesOne_of_orbit_eq_one {n k : ℕ}
    (h : acceleratedOrbit n k = 1) : ReachesOne n := ⟨k, h⟩

/-- If a tail reaches one, then so does the original orbit. -/
theorem reachesOne_of_tail {n k : ℕ}
    (h : ReachesOne (acceleratedOrbit n k)) : ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  exact ⟨k + j, (acceleratedOrbit_add n k j).trans hj⟩

/-- A tail of a nonreaching orbit is nonreaching. -/
theorem neverReachesOne_tail {n : ℕ} (h : NeverReachesOne n) (k : ℕ) :
    NeverReachesOne (acceleratedOrbit n k) := by
  intro htail
  exact h (reachesOne_of_tail htail)

theorem neverReachesOne_of_orbit_eq {n k m : ℕ}
    (h : NeverReachesOne n) (hm : acceleratedOrbit n k = m) :
    NeverReachesOne m := by
  subst m
  exact neverReachesOne_tail h k

theorem reachesOne_one : ReachesOne 1 := ⟨0, acceleratedOrbit_zero 1⟩

theorem reachesOne_two : ReachesOne 2 := ⟨1, acceleratedOrbit_two_one⟩

/-- Reaching one is preserved by one forward accelerated step.  The time-zero
case uses the genuine cycle `1 ↦ 2 ↦ 1`. -/
theorem reachesOne_step {n : ℕ} (h : ReachesOne n) :
    ReachesOne (acceleratedStep n) := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero =>
      have hn : n = 1 := by simpa using hj
      subst n
      simpa only [acceleratedStep_one] using reachesOne_two
  | succ j =>
      refine ⟨j, ?_⟩
      rw [← acceleratedOrbit_succ_apply]
      exact hj

/-- Reaching one is preserved by every forward tail. -/
theorem reachesOne_orbit {n : ℕ} (h : ReachesOne n) (k : ℕ) :
    ReachesOne (acceleratedOrbit n k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact reachesOne_step ih

/-- Reaching one is invariant under taking any finite tail. -/
theorem reachesOne_tail_iff (n k : ℕ) :
    ReachesOne (acceleratedOrbit n k) ↔ ReachesOne n := by
  constructor
  · exact reachesOne_of_tail
  · intro h
    exact reachesOne_orbit h k

/-- Nonreaching is invariant under taking any finite tail. -/
theorem neverReachesOne_tail_iff (n k : ℕ) :
    NeverReachesOne (acceleratedOrbit n k) ↔ NeverReachesOne n := by
  unfold NeverReachesOne
  exact not_congr (reachesOne_tail_iff n k)

theorem reachesOne_of_orbit_eq_two {n k : ℕ}
    (h : acceleratedOrbit n k = 2) : ReachesOne n := by
  refine ⟨k + 1, ?_⟩
  rw [acceleratedOrbit_succ, h, acceleratedStep_two]

theorem reachesOne_of_orbit_eq_one_or_two {n k : ℕ}
    (h : acceleratedOrbit n k = 1 ∨ acceleratedOrbit n k = 2) : ReachesOne n := by
  cases h with
  | inl h1 => exact reachesOne_of_orbit_eq_one h1
  | inr h2 => exact reachesOne_of_orbit_eq_two h2

/-- A positive orbit value below three is one or two, and hence reaches one. -/
theorem reachesOne_of_orbit_lt_three {n k : ℕ} (hn : 0 < n)
    (h : acceleratedOrbit n k < 3) : ReachesOne n := by
  have hkpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
  have hk12 : acceleratedOrbit n k = 1 ∨ acceleratedOrbit n k = 2 := by omega
  exact reachesOne_of_orbit_eq_one_or_two hk12

/-- For an initial value at least three, reaching one supplies a drop at a
strictly positive time. -/
theorem exists_pos_orbit_lt_of_reachesOne {n : ℕ} (hn : 3 ≤ n)
    (h : ReachesOne n) : ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n := by
  obtain ⟨k, hk⟩ := h
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, by omega⟩

/-- Positive-time non-drop rules out reaching one for an initial value at least
three.  The converse is not asserted: a nonreaching orbit may enter another
nontrivial cycle after dropping below its initial value. -/
theorem neverReachesOne_of_forall_le_orbit {n : ℕ} (hn : 3 ≤ n)
    (hnd : ∀ k : ℕ, 1 ≤ k → n ≤ acceleratedOrbit n k) : NeverReachesOne n := by
  intro hr
  obtain ⟨k, hk, hdrop⟩ := exists_pos_orbit_lt_of_reachesOne hn hr
  have hle := hnd k hk
  omega

/- D-only integration layer.  Prerequisites from the shared orbit semantics:
`ReachesOne`, `NeverReachesOne`, `neverReachesOne_tail`,
`reachesOne_of_orbit_lt_three`, and `exists_pos_orbit_lt_of_reachesOne`.
No import or namespace opener is needed in the integrated file. -/

/-- The predicate minimized to obtain the conditional least nonreaching witness. -/
def NonreachingFromThree (n : ℕ) : Prop := 3 ≤ n ∧ NeverReachesOne n

/-- Least nonreaching integer at least three, under the explicit existence hypothesis. -/
noncomputable def minimalNonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) : ℕ :=
  @Nat.find NonreachingFromThree (Classical.decPred _) h

theorem minimalNonreaching_spec
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    NonreachingFromThree (minimalNonreaching h) := by
  exact @Nat.find_spec NonreachingFromThree (Classical.decPred _) h

theorem minimalNonreaching_three_le
    (h : ∃ n : ℕ, NonreachingFromThree n) : 3 ≤ minimalNonreaching h :=
  (minimalNonreaching_spec h).1

theorem minimalNonreaching_neverReachesOne
    (h : ∃ n : ℕ, NonreachingFromThree n) : NeverReachesOne (minimalNonreaching h) :=
  (minimalNonreaching_spec h).2

theorem not_nonreachingFromThree_of_lt_minimal
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : m < minimalNonreaching h) : ¬ NonreachingFromThree m := by
  exact @Nat.find_min NonreachingFromThree (Classical.decPred _) h m hm

theorem minimalNonreaching_le_of_nonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : NonreachingFromThree m) : minimalNonreaching h ≤ m := by
  exact @Nat.find_min' NonreachingFromThree (Classical.decPred _) h m hm

/-- The conditional least nonreaching witness has no drop at any time. -/
theorem minimalNonreaching_le_orbit
    (h : ∃ n : ℕ, NonreachingFromThree n) (k : ℕ) :
    minimalNonreaching h ≤ acceleratedOrbit (minimalNonreaching h) k := by
  apply Nat.le_of_not_gt
  intro hdrop
  by_cases hm : 3 ≤ acceleratedOrbit (minimalNonreaching h) k
  · exact (not_nonreachingFromThree_of_lt_minimal h hdrop)
      ⟨hm, neverReachesOne_tail (minimalNonreaching_neverReachesOne h) k⟩
  · have hlt : acceleratedOrbit (minimalNonreaching h) k < 3 := by omega
    have hreach : ReachesOne (minimalNonreaching h) :=
      reachesOne_of_orbit_lt_three (k := k)
        (by have hthree := minimalNonreaching_three_le h; omega) hlt
    exact (minimalNonreaching_neverReachesOne h) hreach

/-- Every smaller integer at least three reaches one. -/
theorem reachesOne_of_lt_minimalNonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : 3 ≤ m) (hmlt : m < minimalNonreaching h) : ReachesOne m := by
  classical
  by_contra hnreach
  exact (not_nonreachingFromThree_of_lt_minimal h hmlt) ⟨hm, hnreach⟩

/-- The exact conditional minimality notion requested for this module. -/
def IsMinimalCounterexample (n : ℕ) : Prop :=
  3 ≤ n ∧
    (∀ k : ℕ, 1 ≤ k → n ≤ acceleratedOrbit n k) ∧
    (∀ m : ℕ, 3 ≤ m → m < n → ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit m k < m)

theorem minimalNonreaching_isMinimalCounterexample
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    IsMinimalCounterexample (minimalNonreaching h) := by
  refine ⟨minimalNonreaching_three_le h, ?_, ?_⟩
  · intro k _hk
    exact minimalNonreaching_le_orbit h k
  · intro m hm hmlt
    exact exists_pos_orbit_lt_of_reachesOne hm
      (reachesOne_of_lt_minimalNonreaching h hm hmlt)

/-- Conditional existence only: this theorem does not assert a nonreaching Collatz orbit. -/
theorem exists_minimalCounterexample_of_nonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    ∃ n : ℕ, IsMinimalCounterexample n ∧ NeverReachesOne n :=
  ⟨minimalNonreaching h, minimalNonreaching_isMinimalCounterexample h,
    minimalNonreaching_neverReachesOne h⟩

/-- Binary size at least two follows from the lower bound three. -/
theorem two_le_size_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.size n := by
  have hmono := Nat.size_le_size (show 2 ≤ n by omega)
  have hsize : Nat.size 2 = 2 := by decide
  omega

theorem two_le_size_minimalNonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) : 2 ≤ Nat.size (minimalNonreaching h) :=
  two_le_size_of_three_le (minimalNonreaching_three_le h)

/- Append after the shared orbit semantics, `QuasiRebel.lean`, and the
`Nat.find` core.  No import or namespace opener is needed in the integrated file. -/

/-- The conditional least nonreaching witness lies in its size shell and in the
explicit quasi-rebel set at every horizon that can represent its binary size. -/
theorem minimalNonreaching_mem_shell_inter_QuasiRebelSet
    (h : ∃ n : ℕ, NonreachingFromThree n) {k : ℕ}
    (hk : Nat.size (minimalNonreaching h) ≤ k) :
    residue (minimalNonreaching h) k ∈
      FiniteSupportShell (Nat.size (minimalNonreaching h)) k ∩
        QuasiRebelSet (Nat.size (minimalNonreaching h)) k := by
  exact residue_mem_shell_inter_QuasiRebelSet rfl
    (two_le_size_minimalNonreaching h) hk (minimalNonreaching_le_orbit h k)

/-- With the additional numerical growth inequality for the same `n*` and `k`,
the canonical residue also lies in the original rebel set. -/
theorem minimalNonreaching_mem_shell_inter_RebelSet
    (h : ∃ n : ℕ, NonreachingFromThree n) {k : ℕ}
    (hk : Nat.size (minimalNonreaching h) ≤ k)
    (hrebel : 2 ^ k ≤ 3 ^ cycleOdds (minimalNonreaching h) k) :
    residue (minimalNonreaching h) k ∈
      FiniteSupportShell (Nat.size (minimalNonreaching h)) k ∩ RebelSet k := by
  have hL : 1 ≤ Nat.size (minimalNonreaching h) := by
    have htwo := two_le_size_minimalNonreaching h
    omega
  exact residue_mem_shell_inter_RebelSet rfl hL hk hrebel

end CollatzFiniteSupportTruncation


namespace CollatzFiniteSupportTruncation
/-- Residues whose binary support is contained in the first `L` positions. -/
def FiniteSupportSet (L k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => x.val < 2 ^ L

/-- Canonical projection of a natural number to its dyadic residue. -/
def canonicalProjection (k n : ℕ) : Fin (2 ^ k) :=
  ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

@[simp] theorem mem_finiteSupportSet {L k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ FiniteSupportSet L k ↔ x.val < 2 ^ L := by
  simp only [FiniteSupportSet, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_finiteSupportShell {L k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ FiniteSupportShell L k ↔ 2 ^ (L - 1) ≤ x.val ∧ x.val < 2 ^ L := by
  simp only [FiniteSupportShell, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem canonicalProjection_val (k n : ℕ) :
    (canonicalProjection k n).val = n % 2 ^ k :=
  rfl

theorem finiteSupportSet_mono {L M k : ℕ} (hLM : L ≤ M) :
    FiniteSupportSet L k ⊆ FiniteSupportSet M k := by
  intro x hx
  rw [mem_finiteSupportSet] at hx ⊢
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.zero_lt_two hLM)

/-- The exact support cardinality; no finiteness or exponential upper bound on
`k` is needed for this theorem. -/
theorem card_finiteSupportSet {L k : ℕ} (hLk : L ≤ k) :
    (FiniteSupportSet L k).card = 2 ^ L := by
  have hpow : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hLk
  change (Finset.univ.filter fun x : Fin (2 ^ k) => x.val < 2 ^ L).card = 2 ^ L
  rw [Fin.card_filter_val_lt, min_eq_right hpow]

/-- Vanishing bits at and above `L` characterize finite support. -/
theorem mem_finiteSupportSet_iff_testBit {L k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ FiniteSupportSet L k ↔ ∀ i, L ≤ i → x.val.testBit i = false := by
  rw [mem_finiteSupportSet]
  constructor
  · intro hx i hi
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.zero_lt_two hi)
  · intro h
    exact Nat.lt_pow_two_of_testBit x.val h

/-- The same bit characterization restricted to the `k` represented bits. -/
theorem mem_finiteSupportSet_iff_testBit_lt {L k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ FiniteSupportSet L k ↔
      ∀ i, L ≤ i → i < k → x.val.testBit i = false := by
  constructor
  · intro hx i hLi _hik
    exact (mem_finiteSupportSet_iff_testBit.mp hx) i hLi
  · intro h
    apply mem_finiteSupportSet_iff_testBit.mpr
    intro i hLi
    by_cases hik : i < k
    · exact h i hLi hik
    · have hki : k ≤ i := by omega
      apply Nat.testBit_eq_false_of_lt
      exact lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right Nat.zero_lt_two hki)

/-- A shell is the difference of two consecutive finite-support sets.  This
identity also holds at `L = 0`. -/
theorem finiteSupportShell_eq_sdiff (L k : ℕ) :
    FiniteSupportShell L k = FiniteSupportSet L k \ FiniteSupportSet (L - 1) k := by
  ext x
  simp only [mem_finiteSupportShell, Finset.mem_sdiff, mem_finiteSupportSet]
  omega

theorem finiteSupportShell_subset_support (L k : ℕ) :
    FiniteSupportShell L k ⊆ FiniteSupportSet L k := by
  intro x hx
  exact mem_finiteSupportSet.mpr (mem_finiteSupportShell.mp hx).2

/-- For positive `L`, consecutive support cardinalities give the shell
cardinality. -/
theorem card_finiteSupportShell {L k : ℕ} (hL : 1 ≤ L) (hLk : L ≤ k) :
    (FiniteSupportShell L k).card = 2 ^ (L - 1) := by
  cases L with
  | zero => omega
  | succ L =>
      have hsub : FiniteSupportSet L k ⊆ FiniteSupportSet (L + 1) k :=
        finiteSupportSet_mono (Nat.le_succ L)
      have hLk' : L ≤ k := by omega
      rw [finiteSupportShell_eq_sdiff]
      simp only [Nat.add_sub_cancel_right]
      rw [Finset.card_sdiff_of_subset hsub,
        card_finiteSupportSet (L := L + 1) hLk,
        card_finiteSupportSet (L := L) hLk']
      simp only [pow_succ]
      omega

/-- At `L = 0` the shell is empty, rather than having the naively substituted
cardinality `2 ^ (0 - 1) = 1`. -/
theorem finiteSupportShell_zero (k : ℕ) : FiniteSupportShell 0 k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := mem_finiteSupportShell.mp hx
  simp only [Nat.zero_sub, pow_zero] at h
  omega

@[simp] theorem card_finiteSupportShell_zero (k : ℕ) :
    (FiniteSupportShell 0 k).card = 0 := by
  rw [finiteSupportShell_zero, Finset.card_empty]

/-- A positive shell consists of numbers whose top set bit is at `L - 1` and
whose higher bits all vanish. -/
theorem mem_finiteSupportShell_iff_testBit {L k : ℕ} {x : Fin (2 ^ k)}
    (hL : 1 ≤ L) :
    x ∈ FiniteSupportShell L k ↔
      x.val.testBit (L - 1) = true ∧ ∀ i, L ≤ i → x.val.testBit i = false := by
  rw [mem_finiteSupportShell]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlo
      simpa only [Nat.sub_add_cancel hL] using hhi
    · intro i hi
      apply Nat.testBit_eq_false_of_lt
      exact lt_of_lt_of_le hhi (Nat.pow_le_pow_right Nat.zero_lt_two hi)
  · rintro ⟨hbit, hhigh⟩
    exact ⟨Nat.ge_two_pow_of_testBit hbit, Nat.lt_pow_two_of_testBit x.val hhigh⟩

theorem size_eq_lower_bound {n L : ℕ} (hL : 1 ≤ L) (hsize : Nat.size n = L) :
    2 ^ (L - 1) ≤ n := by
  apply Nat.lt_size.mp
  omega

theorem size_eq_upper_bound {n L : ℕ} (hsize : Nat.size n = L) : n < 2 ^ L := by
  rw [← hsize]
  exact Nat.lt_size_self n

/-- The two exact binary-size bounds, with the positive-`L` hypothesis needed
only for the lower bound. -/
theorem size_eq_bounds {n L : ℕ} (hL : 1 ≤ L) (hsize : Nat.size n = L) :
    2 ^ (L - 1) ≤ n ∧ n < 2 ^ L :=
  ⟨size_eq_lower_bound hL hsize, size_eq_upper_bound hsize⟩

theorem canonicalProjection_val_of_size_eq {n L k : ℕ}
    (hsize : Nat.size n = L) (hLk : L ≤ k) :
    (canonicalProjection k n).val = n := by
  change n % 2 ^ k = n
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (size_eq_upper_bound hsize)
    (Nat.pow_le_pow_right Nat.zero_lt_two hLk)

/-- Canonical projection membership in finite support. -/
theorem canonicalProjection_mem_finiteSupportSet {n L k : ℕ}
    (hsize : Nat.size n = L) (hLk : L ≤ k) :
    canonicalProjection k n ∈ FiniteSupportSet L k := by
  rw [mem_finiteSupportSet, canonicalProjection_val_of_size_eq hsize hLk]
  exact size_eq_upper_bound hsize

/-- Canonical projection membership in the shell indexed by binary size. -/
theorem canonicalProjection_mem_finiteSupportShell {n L k : ℕ}
    (hL : 1 ≤ L) (hsize : Nat.size n = L) (hLk : L ≤ k) :
    canonicalProjection k n ∈ FiniteSupportShell L k := by
  rw [mem_finiteSupportShell, canonicalProjection_val_of_size_eq hsize hLk]
  exact size_eq_bounds hL hsize

/-- On positive shells, membership is exactly the binary-size equation. -/
theorem mem_finiteSupportShell_iff_size_eq {L k : ℕ} {x : Fin (2 ^ k)}
    (hL : 1 ≤ L) :
    x ∈ FiniteSupportShell L k ↔ Nat.size x.val = L := by
  constructor
  · intro hx
    have h := mem_finiteSupportShell.mp hx
    have hle : Nat.size x.val ≤ L := Nat.size_le.mpr h.2
    have hlt : L - 1 < Nat.size x.val := Nat.lt_size.mpr h.1
    omega
  · intro hsize
    exact mem_finiteSupportShell.mpr (size_eq_bounds hL hsize)

theorem mem_finiteSupportShell_size {k : ℕ} {x : Fin (2 ^ k)} (hx : x.val ≠ 0) :
    x ∈ FiniteSupportShell (Nat.size x.val) k := by
  have hL : 1 ≤ Nat.size x.val := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx)
  exact (mem_finiteSupportShell_iff_size_eq hL).mpr rfl

theorem notMem_finiteSupportShell_of_val_eq_zero {L k : ℕ} {x : Fin (2 ^ k)}
    (hL : 1 ≤ L) (hx : x.val = 0) : x ∉ FiniteSupportShell L k := by
  intro hmem
  have hsize := (mem_finiteSupportShell_iff_size_eq hL).mp hmem
  rw [hx, Nat.size_zero] at hsize
  omega

/-- Every nonzero residue lies in exactly one positive shell, and its index is
at most `k`. -/
theorem exists_unique_finiteSupportShell {k : ℕ} {x : Fin (2 ^ k)}
    (hx : x.val ≠ 0) :
    ∃! L, 1 ≤ L ∧ L ≤ k ∧ x ∈ FiniteSupportShell L k := by
  have hpos : 1 ≤ Nat.size x.val := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx)
  have hle : Nat.size x.val ≤ k := Nat.size_le.mpr x.isLt
  refine ⟨Nat.size x.val, ⟨hpos, hle, mem_finiteSupportShell_size hx⟩, ?_⟩
  intro L hL
  exact ((mem_finiteSupportShell_iff_size_eq hL.1).mp hL.2.2).symm

theorem finiteSupportShell_disjoint {L M k : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hne : L ≠ M) :
    Disjoint (FiniteSupportShell L k) (FiniteSupportShell M k) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hxL hxM
  have hsizeL := (mem_finiteSupportShell_iff_size_eq hL).mp hxL
  have hsizeM := (mem_finiteSupportShell_iff_size_eq hM).mp hxM
  exact hne (hsizeL.symm.trans hsizeM)

/-- Pairwise disjointness in the exact form needed for count assembly. -/
theorem finiteSupportShells_pairwiseDisjoint (k : ℕ) :
    ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun L => FiniteSupportShell L k) := by
  intro L hL M hM hne
  exact finiteSupportShell_disjoint
    (Finset.mem_Icc.mp (Finset.mem_coe.mp hL)).1
    (Finset.mem_Icc.mp (Finset.mem_coe.mp hM)).1 hne

/-- The positive shells cover precisely the nonzero residues.  Stating the
result for an arbitrary `z` with value zero keeps it independent of the name
chosen for the canonical residue function in the final module. -/
theorem biUnion_finiteSupportShell_eq_erase_of_val_eq_zero (k : ℕ)
    {z : Fin (2 ^ k)} (hz : z.val = 0) :
    (Finset.Icc 1 k).biUnion (fun L => FiniteSupportShell L k) =
      Finset.univ.erase z := by
  ext x
  constructor
  · intro hx
    obtain ⟨L, hL, hxshell⟩ := Finset.mem_biUnion.mp hx
    have hLpos : 1 ≤ L := (Finset.mem_Icc.mp hL).1
    have hsize := (mem_finiteSupportShell_iff_size_eq hLpos).mp hxshell
    have hxval : x.val ≠ 0 := by
      intro hx0
      rw [hx0, Nat.size_zero] at hsize
      omega
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ x⟩
    intro hxz
    apply hxval
    rw [hxz]
    exact hz
  · intro hx
    have hxz : x ≠ z := (Finset.mem_erase.mp hx).1
    have hxval : x.val ≠ 0 := by
      intro hx0
      apply hxz
      apply Fin.ext
      simpa only [hz] using hx0
    have hpos : 1 ≤ Nat.size x.val := Nat.size_pos.mpr (Nat.pos_of_ne_zero hxval)
    have hle : Nat.size x.val ≤ k := Nat.size_le.mpr x.isLt
    apply Finset.mem_biUnion.mpr
    exact ⟨Nat.size x.val, Finset.mem_Icc.mpr ⟨hpos, hle⟩,
      mem_finiteSupportShell_size hxval⟩

@[simp] theorem finiteSupportSet_self (k : ℕ) :
    FiniteSupportSet k k = Finset.univ := by
  ext x
  simp only [mem_finiteSupportSet, Finset.mem_univ, iff_true]
  exact x.isLt

/-- The zero-plus-shells cardinality decomposition.  Residue zero belongs to
every support set, including the singleton support at `L = 0`. -/
theorem card_finiteSupportSet_eq_one_add_sum_shell {L k : ℕ} (hLk : L ≤ k) :
    (FiniteSupportSet L k).card =
      1 + ∑ l ∈ Finset.Icc 1 L, (FiniteSupportShell l k).card := by
  induction L with
  | zero =>
      rw [card_finiteSupportSet (L := 0) (k := k) (Nat.zero_le k)]
      simp
  | succ L ih =>
      have hLk' : L ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1),
        card_finiteSupportShell (L := L + 1) (k := k) (by omega) hLk,
        card_finiteSupportSet (L := L + 1) (k := k) hLk]
      have hprev := ih hLk'
      rw [card_finiteSupportSet (L := L) (k := k) hLk'] at hprev
      simp only [Nat.add_sub_cancel_right, pow_succ] at *
      omega

/-- The `L = k` specialization partitions all `2 ^ k` residue values into the
zero residue and the shells indexed by `Finset.Icc 1 k`. -/
theorem two_pow_eq_one_add_sum_shell_card (k : ℕ) :
    2 ^ k = 1 + ∑ L ∈ Finset.Icc 1 k, (FiniteSupportShell L k).card := by
  have h := card_finiteSupportSet_eq_one_add_sum_shell (L := k) (k := k) le_rfl
  rw [card_finiteSupportSet (L := k) (k := k) le_rfl] at h
  exact h

/-- Filtering a disjoint finite union preserves its cardinality decomposition. -/
theorem card_filter_biUnion {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (hdisj : (s : Set ι).PairwiseDisjoint t) :
    ((s.biUnion t).filter p).card = ∑ i ∈ s, ((t i).filter p).card := by
  classical
  rw [Finset.filter_biUnion]
  exact Finset.card_biUnion (Finset.pairwiseDisjoint_filter hdisj p)

/-- Split a filtered universal finset into one distinguished point and its complement. -/
theorem card_filter_univ_eq_ite_add_card_filter_erase {α : Type*}
    [Fintype α] [DecidableEq α] (z : α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p z then 1 else 0) + ((Finset.univ.erase z).filter p).card := by
  classical
  have hz : z ∈ (Finset.univ : Finset α) := Finset.mem_univ z
  calc
    (Finset.univ.filter p).card =
        ((insert z (Finset.univ.erase z)).filter p).card := by
          rw [Finset.insert_erase hz]
    _ = (if p z then 1 else 0) + ((Finset.univ.erase z).filter p).card := by
      rw [Finset.filter_insert]
      by_cases hp : p z
      · simp only [if_pos hp]
        have hz' : z ∉ (Finset.univ.erase z).filter p := by simp
        rw [Finset.card_insert_of_notMem hz']
        omega
      · simp [hp]

/-- Generic count assembly from any supplied disjoint finite cover of the non-`z` part. -/
theorem card_filter_univ_eq_ite_add_sum_card_filter {α ι : Type*}
    [Fintype α] [DecidableEq α] (z : α) (s : Finset ι) (t : ι → Finset α)
    (p : α → Prop) [DecidablePred p]
    (hdisj : (s : Set ι).PairwiseDisjoint t)
    (hcover : s.biUnion t = Finset.univ.erase z) :
    (Finset.univ.filter p).card =
      (if p z then 1 else 0) + ∑ i ∈ s, ((t i).filter p).card := by
  classical
  calc
    (Finset.univ.filter p).card =
        (if p z then 1 else 0) + ((Finset.univ.erase z).filter p).card :=
      card_filter_univ_eq_ite_add_card_filter_erase z p
    _ = (if p z then 1 else 0) + ∑ i ∈ s, ((t i).filter p).card := by
      rw [← hcover, card_filter_biUnion s t p hdisj]

/-- The zero input is fixed by every accelerated iterate. -/
theorem acceleratedOrbit_zero_input_count (k : ℕ) : acceleratedOrbit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ih]
      simp [acceleratedStep]

/-- In particular, the zero input has no odd inputs in any finite prefix. -/
theorem cycleOdds_zero_input_count (k : ℕ) : cycleOdds 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [cycleOdds, ih]

/-- The zero residue is rebel precisely in the exceptional case `2 ^ k ≤ 1`. -/
theorem zero_residue_mem_RebelSet_iff (k : ℕ) :
    residue 0 k ∈ RebelSet k ↔ 2 ^ k ≤ 1 := by
  rw [mem_RebelSet]
  have hval : (residue 0 k).val = 0 := by simp [residue]
  rw [hval, cycleOdds_zero_input_count]
  simp

/-- For positive `k`, the zero residue is not rebel. -/
theorem zero_residue_not_mem_RebelSet {k : ℕ} (hk : 1 ≤ k) :
    residue 0 k ∉ RebelSet k := by
  rw [zero_residue_mem_RebelSet_iff]
  have hpow : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
  omega

/-- The singleton correction in the count decomposition, before splitting on `k`. -/
theorem zero_rebel_ite (k : ℕ) :
    (if 2 ^ k ≤ 3 ^ cycleOdds (residue 0 k).val k then 1 else 0) =
      if 2 ^ k ≤ 1 then 1 else 0 := by
  have hval : (residue 0 k).val = 0 := by simp [residue]
  rw [hval, cycleOdds_zero_input_count]
  simp

/-- Number of rebel residues. -/
def RebelCount (k : ℕ) : ℕ := (RebelSet k).card

/-- At `k = 0` there is one residue and its empty odd count makes it rebel. -/
@[simp] theorem RebelCount_zero : RebelCount 0 = 1 := by
  have h : (Finset.univ.filter fun n : Fin (2 ^ 0) =>
      2 ^ 0 ≤ 3 ^ cycleOdds n.val 0) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro n _hn
    exact Nat.one_le_pow _ _ (by norm_num)
  unfold RebelCount RebelSet
  rw [h]
  simp

/-- Intersecting a shell with `RebelSet` is the same as filtering that shell. -/
theorem finiteSupportShell_inter_RebelSet_eq_filter (L k : ℕ) :
    FiniteSupportShell L k ∩ RebelSet k =
      (FiniteSupportShell L k).filter
        (fun x => 2 ^ k ≤ 3 ^ cycleOdds x.val k) := by
  ext x
  simp [RebelSet]

/-- Exact rebel-count assembly.  The two hypotheses are precisely the shell-partition
API; no numerical table or `L = 0` shell is used. -/
theorem rebelCount_decomposition_of_shell_partition (k : ℕ)
    (hdisj : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun L => FiniteSupportShell L k))
    (hcover : (Finset.Icc 1 k).biUnion (fun L => FiniteSupportShell L k) =
      Finset.univ.erase (residue 0 k)) :
    RebelCount k = (if 2 ^ k ≤ 1 then 1 else 0) +
      ∑ L ∈ Finset.Icc 1 k, (FiniteSupportShell L k ∩ RebelSet k).card := by
  classical
  have hdecomp := card_filter_univ_eq_ite_add_sum_card_filter
    (z := residue 0 k) (s := Finset.Icc 1 k)
    (t := fun L => FiniteSupportShell L k)
    (p := fun x : Fin (2 ^ k) => 2 ^ k ≤ 3 ^ cycleOdds x.val k)
    hdisj hcover
  have hzero : (2 ^ k ≤ 3 ^ cycleOdds (residue 0 k).val k) ↔ 2 ^ k ≤ 1 := by
    simpa only [mem_RebelSet] using zero_residue_mem_RebelSet_iff k
  change (Finset.univ.filter
      (fun x : Fin (2 ^ k) => 2 ^ k ≤ 3 ^ cycleOdds x.val k)).card =
    (if 2 ^ k ≤ 1 then 1 else 0) +
      ∑ L ∈ Finset.Icc 1 k, (FiniteSupportShell L k ∩ RebelSet k).card
  simpa only [hzero, finiteSupportShell_inter_RebelSet_eq_filter] using hdecomp

/-- The positive-`k` form has no zero correction. -/
theorem rebelCount_decomposition_of_shell_partition_of_pos {k : ℕ} (hk : 1 ≤ k)
    (hdisj : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun L => FiniteSupportShell L k))
    (hcover : (Finset.Icc 1 k).biUnion (fun L => FiniteSupportShell L k) =
      Finset.univ.erase (residue 0 k)) :
    RebelCount k = ∑ L ∈ Finset.Icc 1 k,
      (FiniteSupportShell L k ∩ RebelSet k).card := by
  rw [rebelCount_decomposition_of_shell_partition k hdisj hcover]
  have hpow : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
  simp [not_le_of_gt hpow]

/-- The `k = 0` instance is independent of the empty shell cover. -/
theorem rebelCount_decomposition_zero :
    RebelCount 0 = (if 2 ^ 0 ≤ 1 then 1 else 0) +
      ∑ L ∈ Finset.Icc 1 0, (FiniteSupportShell L 0 ∩ RebelSet 0).card := by
  simp [RebelCount_zero]

/-- Pairwise disjointness of the positive shells, in the exact form needed by `biUnion`. -/
theorem finiteSupportShell_pairwiseDisjoint_Icc (k : ℕ) :
    ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun L => FiniteSupportShell L k) := by
  intro L hL M hM hne
  simp only [Finset.mem_coe, Finset.mem_Icc] at hL hM
  exact finiteSupportShell_disjoint hL.1 hM.1 hne

/-- The positive shells cover precisely the nonzero dyadic residues. -/
theorem finiteSupportShell_biUnion_Icc (k : ℕ) :
    (Finset.Icc 1 k).biUnion (fun L => FiniteSupportShell L k) =
      Finset.univ.erase (residue 0 k) := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨L, ⟨hL, _hLk⟩, hxL⟩
    intro hxzero
    subst x
    have hzval : (residue 0 k).val = 0 := by simp [residue]
    exact (notMem_finiteSupportShell_of_val_eq_zero hL hzval) hxL
  · intro hx
    have hxval : x.val ≠ 0 := by
      intro hval
      apply hx
      apply Fin.ext
      simpa [residue] using hval
    obtain ⟨L, hL, _hunique⟩ := exists_unique_finiteSupportShell hxval
    exact ⟨L, ⟨hL.1, hL.2.1⟩, hL.2.2⟩

/-- Unconditional exact decomposition into the zero correction and all positive shells. -/
theorem rebelCount_decomposition (k : ℕ) :
    RebelCount k = (if 2 ^ k ≤ 1 then 1 else 0) +
      ∑ L ∈ Finset.Icc 1 k, (FiniteSupportShell L k ∩ RebelSet k).card :=
  rebelCount_decomposition_of_shell_partition k
    (finiteSupportShell_pairwiseDisjoint_Icc k)
    (finiteSupportShell_biUnion_Icc k)

/-- Positive-`k` unconditional form, with zero explicitly absent from `RebelSet`. -/
theorem rebelCount_decomposition_of_pos {k : ℕ} (hk : 1 ≤ k) :
    RebelCount k = ∑ L ∈ Finset.Icc 1 k,
      (FiniteSupportShell L k ∩ RebelSet k).card :=
  rebelCount_decomposition_of_shell_partition_of_pos hk
    (finiteSupportShell_pairwiseDisjoint_Icc k)
    (finiteSupportShell_biUnion_Icc k)

end CollatzFiniteSupportTruncation


namespace CollatzFiniteSupportTruncation

/-- Cardinality of one shell/Rebel intersection. -/
def ShellRebelCount (L k : ℕ) : ℕ :=
  (FiniteSupportShell L k ∩ RebelSet k).card

/-- Exact closed certificates at depth 1. -/
theorem shellRebelCount_1_1 : ShellRebelCount 1 1 = 1 := by decide

/-- Exact closed certificates at depth 2. -/
theorem shellRebelCount_1_2 : ShellRebelCount 1 2 = 0 := by decide
theorem shellRebelCount_2_2 : ShellRebelCount 2 2 = 1 := by decide

/-- Exact closed certificates at depth 3. -/
theorem shellRebelCount_1_3 : ShellRebelCount 1 3 = 1 := by decide
theorem shellRebelCount_2_3 : ShellRebelCount 2 3 = 1 := by decide
theorem shellRebelCount_3_3 : ShellRebelCount 3 3 = 2 := by decide

/-- Exact closed certificates at depth 4. -/
theorem shellRebelCount_1_4 : ShellRebelCount 1 4 = 0 := by decide
theorem shellRebelCount_2_4 : ShellRebelCount 2 4 = 0 := by decide
theorem shellRebelCount_3_4 : ShellRebelCount 3 4 = 1 := by decide
theorem shellRebelCount_4_4 : ShellRebelCount 4 4 = 4 := by decide

/-- Exact closed certificates at depth 5. -/
theorem shellRebelCount_1_5 : ShellRebelCount 1 5 = 0 := by decide
theorem shellRebelCount_2_5 : ShellRebelCount 2 5 = 0 := by decide
theorem shellRebelCount_3_5 : ShellRebelCount 3 5 = 1 := by decide
theorem shellRebelCount_4_5 : ShellRebelCount 4 5 = 2 := by decide
theorem shellRebelCount_5_5 : ShellRebelCount 5 5 = 3 := by decide

/-- Exact closed certificates at depth 6. -/
theorem shellRebelCount_1_6 : ShellRebelCount 1 6 = 0 := by decide
theorem shellRebelCount_2_6 : ShellRebelCount 2 6 = 0 := by decide
theorem shellRebelCount_3_6 : ShellRebelCount 3 6 = 1 := by decide
theorem shellRebelCount_4_6 : ShellRebelCount 4 6 = 3 := by decide
theorem shellRebelCount_5_6 : ShellRebelCount 5 6 = 5 := by decide
theorem shellRebelCount_6_6 : ShellRebelCount 6 6 = 13 := by decide

/-- Exact closed certificates at depth 7. -/
theorem shellRebelCount_1_7 : ShellRebelCount 1 7 = 0 := by decide
theorem shellRebelCount_2_7 : ShellRebelCount 2 7 = 0 := by decide
theorem shellRebelCount_3_7 : ShellRebelCount 3 7 = 0 := by decide
theorem shellRebelCount_4_7 : ShellRebelCount 4 7 = 1 := by decide
theorem shellRebelCount_5_7 : ShellRebelCount 5 7 = 2 := by decide
theorem shellRebelCount_6_7 : ShellRebelCount 6 7 = 7 := by decide
theorem shellRebelCount_7_7 : ShellRebelCount 7 7 = 19 := by decide

/-- Exact closed certificates at depth 8. -/
theorem shellRebelCount_1_8 : ShellRebelCount 1 8 = 0 := by decide
theorem shellRebelCount_2_8 : ShellRebelCount 2 8 = 0 := by decide
theorem shellRebelCount_3_8 : ShellRebelCount 3 8 = 0 := by decide
theorem shellRebelCount_4_8 : ShellRebelCount 4 8 = 0 := by decide
theorem shellRebelCount_5_8 : ShellRebelCount 5 8 = 2 := by decide
theorem shellRebelCount_6_8 : ShellRebelCount 6 8 = 6 := by decide
theorem shellRebelCount_7_8 : ShellRebelCount 7 8 = 9 := by decide
theorem shellRebelCount_8_8 : ShellRebelCount 8 8 = 20 := by decide

/-- Exact closed certificates at depth 9. -/
theorem shellRebelCount_1_9 : ShellRebelCount 1 9 = 0 := by decide
theorem shellRebelCount_2_9 : ShellRebelCount 2 9 = 0 := by decide
theorem shellRebelCount_3_9 : ShellRebelCount 3 9 = 0 := by decide
theorem shellRebelCount_4_9 : ShellRebelCount 4 9 = 0 := by decide
theorem shellRebelCount_5_9 : ShellRebelCount 5 9 = 2 := by decide
theorem shellRebelCount_6_9 : ShellRebelCount 6 9 = 6 := by decide
theorem shellRebelCount_7_9 : ShellRebelCount 7 9 = 19 := by decide
theorem shellRebelCount_8_9 : ShellRebelCount 8 9 = 34 := by decide
theorem shellRebelCount_9_9 : ShellRebelCount 9 9 = 69 := by decide

/-- Exact closed certificates at depth 10. -/
theorem shellRebelCount_1_10 : ShellRebelCount 1 10 = 0 := by decide
theorem shellRebelCount_2_10 : ShellRebelCount 2 10 = 0 := by decide
theorem shellRebelCount_3_10 : ShellRebelCount 3 10 = 0 := by decide
theorem shellRebelCount_4_10 : ShellRebelCount 4 10 = 0 := by decide
theorem shellRebelCount_5_10 : ShellRebelCount 5 10 = 2 := by decide
theorem shellRebelCount_6_10 : ShellRebelCount 6 10 = 6 := by decide
theorem shellRebelCount_7_10 : ShellRebelCount 7 10 = 15 := by decide
theorem shellRebelCount_8_10 : ShellRebelCount 8 10 = 22 := by decide
theorem shellRebelCount_9_10 : ShellRebelCount 9 10 = 45 := by decide
theorem shellRebelCount_10_10 : ShellRebelCount 10 10 = 86 := by decide

/-- Exact closed certificates at depth 11. -/
theorem shellRebelCount_1_11 : ShellRebelCount 1 11 = 0 := by decide
theorem shellRebelCount_2_11 : ShellRebelCount 2 11 = 0 := by decide
theorem shellRebelCount_3_11 : ShellRebelCount 3 11 = 0 := by decide
theorem shellRebelCount_4_11 : ShellRebelCount 4 11 = 0 := by decide
theorem shellRebelCount_5_11 : ShellRebelCount 5 11 = 2 := by decide
theorem shellRebelCount_6_11 : ShellRebelCount 6 11 = 7 := by decide
theorem shellRebelCount_7_11 : ShellRebelCount 7 11 = 20 := by decide
theorem shellRebelCount_8_11 : ShellRebelCount 8 11 = 46 := by decide
theorem shellRebelCount_9_11 : ShellRebelCount 9 11 = 71 := by decide
theorem shellRebelCount_10_11 : ShellRebelCount 10 11 = 139 := by decide
theorem shellRebelCount_11_11 : ShellRebelCount 11 11 = 277 := by decide

/-- Exact closed certificates at depth 12. -/
theorem shellRebelCount_1_12 : ShellRebelCount 1 12 = 0 := by decide
theorem shellRebelCount_2_12 : ShellRebelCount 2 12 = 0 := by decide
theorem shellRebelCount_3_12 : ShellRebelCount 3 12 = 0 := by decide
theorem shellRebelCount_4_12 : ShellRebelCount 4 12 = 0 := by decide
theorem shellRebelCount_5_12 : ShellRebelCount 5 12 = 2 := by decide
theorem shellRebelCount_6_12 : ShellRebelCount 6 12 = 6 := by decide
theorem shellRebelCount_7_12 : ShellRebelCount 7 12 = 19 := by decide
theorem shellRebelCount_8_12 : ShellRebelCount 8 12 = 32 := by decide
theorem shellRebelCount_9_12 : ShellRebelCount 9 12 = 51 := by decide
theorem shellRebelCount_10_12 : ShellRebelCount 10 12 = 98 := by decide
theorem shellRebelCount_11_12 : ShellRebelCount 11 12 = 199 := by decide
theorem shellRebelCount_12_12 : ShellRebelCount 12 12 = 387 := by decide

end CollatzFiniteSupportTruncation
