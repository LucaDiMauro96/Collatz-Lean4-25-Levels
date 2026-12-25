import Mathlib

set_option warningAsError true
set_option autoImplicit false

namespace CollatzFiniteSupportTruncation

/-- Residues whose binary support is contained in the first `L` positions. -/
def FiniteSupportSet (L k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => x.val < 2 ^ L

/-- Residues of binary size exactly `L`.  The definition is meaningful for
`L = 0` as well: in that case both bounds are `1`, so the shell is empty. -/
def FiniteSupportShell (L k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => 2 ^ (L - 1) ≤ x.val ∧ x.val < 2 ^ L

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

end CollatzFiniteSupportTruncation
