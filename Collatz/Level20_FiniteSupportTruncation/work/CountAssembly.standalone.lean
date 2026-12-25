import Mathlib

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators

namespace CollatzFiniteSupportTruncation

/-- One accelerated Terras step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- The number of odd inputs among the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

/-- Canonical residue representative modulo `2 ^ k`. -/
def residue (n k : ℕ) : Fin (2 ^ k) :=
  ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- The shell of residues whose binary size is `L`; for `L = 0` it is empty. -/
def FiniteSupportShell (L k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => 2 ^ (L - 1) ≤ x.val ∧ x.val < 2 ^ L

@[simp] theorem mem_FiniteSupportShell {L k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ FiniteSupportShell L k ↔ 2 ^ (L - 1) ≤ x.val ∧ x.val < 2 ^ L := by
  simp [FiniteSupportShell]

/-- Residues whose odd count reaches the growth threshold. -/
def RebelSet (k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => 2 ^ k ≤ 3 ^ cycleOdds x.val k

@[simp] theorem mem_RebelSet {k : ℕ} {x : Fin (2 ^ k)} :
    x ∈ RebelSet k ↔ 2 ^ k ≤ 3 ^ cycleOdds x.val k := by
  simp [RebelSet]

/-- Lower binary-size bound, copied from the support component for standalone checking. -/
theorem size_eq_lower_bound {n L : ℕ} (hL : 1 ≤ L) (hsize : Nat.size n = L) :
    2 ^ (L - 1) ≤ n := by
  apply Nat.lt_size.mp
  omega

theorem size_eq_upper_bound {n L : ℕ} (hsize : Nat.size n = L) : n < 2 ^ L := by
  rw [← hsize]
  exact Nat.lt_size_self n

theorem size_eq_bounds {n L : ℕ} (hL : 1 ≤ L) (hsize : Nat.size n = L) :
    2 ^ (L - 1) ≤ n ∧ n < 2 ^ L :=
  ⟨size_eq_lower_bound hL hsize, size_eq_upper_bound hsize⟩

/-- On positive shells, membership is exactly the binary-size equation. -/
theorem mem_finiteSupportShell_iff_size_eq {L k : ℕ} {x : Fin (2 ^ k)}
    (hL : 1 ≤ L) :
    x ∈ FiniteSupportShell L k ↔ Nat.size x.val = L := by
  constructor
  · intro hx
    have h := mem_FiniteSupportShell.mp hx
    have hle : Nat.size x.val ≤ L := Nat.size_le.mpr h.2
    have hlt : L - 1 < Nat.size x.val := Nat.lt_size.mpr h.1
    omega
  · intro hsize
    exact mem_FiniteSupportShell.mpr (size_eq_bounds hL hsize)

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

/-- Every nonzero residue lies in exactly one positive shell, with index at most `k`. -/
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
      simp [cycleOdds, ih, acceleratedOrbit_zero_input_count]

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
