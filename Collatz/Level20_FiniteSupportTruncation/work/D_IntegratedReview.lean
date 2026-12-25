import Mathlib

set_option warningAsError true
set_option autoImplicit false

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
