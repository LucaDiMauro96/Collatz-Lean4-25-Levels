/-! Constructive island/zero bounds and internal-double-zero pigeonhole.
Integrated from m3's successfully compiled direction-A component. -/

namespace CollatzIslandCompensation

namespace Nat

lemma popCount_le_size (n : ℕ) : Nat.popCount n ≤ Nat.size n := by
  unfold Nat.popCount
  rw [← Nat.size_eq_bits_len]
  exact List.count_le_length

lemma popCount_bit (b : Bool) (n : ℕ) :
    Nat.popCount (Nat.bit b n) = Nat.popCount n + b.toNat := by
  cases b with
  | false =>
      by_cases hn : n = 0
      · subst n
        rfl
      · simp [Nat.popCount, Nat.bit0_bits n hn]
  | true =>
      simp [Nat.popCount, Nat.bit1_bits]

end Nat

lemma zeroBits_bit {b : Bool} {n : ℕ} (h : Nat.bit b n ≠ 0) :
    zeroBits (Nat.bit b n) = zeroBits n + (!b).toNat := by
  have hle := Nat.popCount_le_size n
  rw [zeroBits, Nat.size_bit h, Nat.popCount_bit]
  cases b
  · simp [zeroBits] at *
    omega
  · simp [zeroBits]

lemma bitIslands_bit_add_right (b : Bool) (n : ℕ) :
    bitIslands (Nat.bit b n) = bitIslands n + (b != n.bodd).toNat := by
  unfold bitIslands
  rw [Nat.bit_shiftRight_one]
  calc
    Nat.popCount (Nat.bit b n ^^^ n) =
        Nat.popCount (Nat.bit b n ^^^ Nat.bit (n.testBit 0) (n >>> 1)) := by
          rw [Nat.bit_testBit_zero_shiftRight_one]
    _ = Nat.popCount (Nat.bit (b != n.testBit 0) (n ^^^ (n >>> 1))) := by
          rw [Nat.xor_bit]
    _ = Nat.popCount (n ^^^ (n >>> 1)) + (b != n.bodd).toNat :=
          Nat.popCount_bit _ _

/-- Pointwise transition semantics in terms of adjacent `testBit` values. -/
theorem testBit_transition (n p : ℕ) :
    (n ^^^ (n >>> 1)).testBit p = (n.testBit p ^^ n.testBit (p + 1)) := by
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm]

/-- The transition count has exactly the parity of the least significant bit. -/
theorem bitIslands_mod_two (n : ℕ) : bitIslands n % 2 = n % 2 := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitIslands, Nat.popCount]
  | bit b n _ ih =>
      rw [bitIslands_bit_add_right, Nat.bit_mod_two]
      have ih' : bitIslands n % 2 = n.bodd.toNat := by
        simpa only [Nat.mod_two_of_bodd] using ih
      cases b <;> cases hb : n.bodd <;> simp [hb] at ih' ⊢ <;> omega

/-- Sharp one-count form: an odd number saves one transition from `2 * popCount`. -/
theorem bitIslands_add_bodd_le_two_popCount (n : ℕ) :
    bitIslands n + n.bodd.toNat ≤ 2 * Nat.popCount n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitIslands, Nat.popCount]
  | bit b n _ ih =>
      rw [bitIslands_bit_add_right, Nat.popCount_bit, Nat.bodd_bit]
      cases b <;> cases hb : n.bodd <;> simp [hb] at ih ⊢ <;> omega

/-- The requested one-count bound, in the stronger form's immediate corollary. -/
theorem bitIslands_le_two_popCount (n : ℕ) :
    bitIslands n ≤ 2 * Nat.popCount n := by
  have h := bitIslands_add_bodd_le_two_popCount n
  omega

/-- Sharp zero-count/parity form, valid also at zero. -/
theorem bitIslands_le_two_zeroBits_add_bodd (n : ℕ) :
    bitIslands n ≤ 2 * zeroBits n + n.bodd.toNat := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitIslands, zeroBits, Nat.popCount]
  | bit b n h ih =>
      have hne : Nat.bit b n ≠ 0 := Nat.bit_ne_zero_iff.mpr h
      rw [bitIslands_bit_add_right, zeroBits_bit hne, Nat.bodd_bit]
      cases b <;> cases hb : n.bodd <;> simp [hb] at ih ⊢ <;> omega

/-- A uniform strengthening of the requested `+2` bound. -/
theorem bitIslands_le_two_zeroBits_add_one (n : ℕ) :
    bitIslands n ≤ 2 * zeroBits n + 1 := by
  have h := bitIslands_le_two_zeroBits_add_bodd n
  have hb := Bool.toNat_le n.bodd
  omega

/-- The requested zero-count bound (with a weaker `+2` constant). -/
theorem bitIslands_le_two_zeroBits_add_two {n : ℕ} (_hn : 1 ≤ n) :
    bitIslands n ≤ 2 * zeroBits n + 2 := by
  have h := bitIslands_le_two_zeroBits_add_one n
  omega

/--
Internal double-zero pigeonhole, with a hypothesis stronger than requested:
`zeroBits ≥ bitIslands` already suffices.  The upper bound `p < size n` excludes
the implicit leading zeroes; in particular `p = size n` is not allowed.
-/
theorem exists_internal_double_zero_of_zeroBits_ge_bitIslands :
    ∀ n : ℕ, n ≠ 0 → zeroBits n ≥ bitIslands n →
      ∃ p < Nat.size n, (n / 2 ^ p) % 4 = 0 := by
  intro n
  induction n using Nat.binaryRec' with
  | zero => intro hn; exact (hn rfl).elim
  | bit b n hbit ih =>
      intro _hne h
      have hbit_ne : Nat.bit b n ≠ 0 := Nat.bit_ne_zero_iff.mpr hbit
      by_cases hn : n = 0
      · subst n
        have hb : b = true := hbit rfl
        subst b
        have hfalse : ¬ zeroBits (Nat.bit true 0) ≥ bitIslands (Nat.bit true 0) := by
          decide
        exact (hfalse h).elim
      by_cases h00 : b = false ∧ n.bodd = false
      · refine ⟨0, Nat.size_pos.mpr (Nat.pos_of_ne_zero hbit_ne), ?_⟩
        rcases h00 with ⟨rfl, hlow⟩
        have hmod : n % 2 = 0 := by
          rw [Nat.mod_two_of_bodd, hlow]
          rfl
        simp only [pow_zero, Nat.div_one, Nat.bit_false_apply]
        omega
      · have hrec : zeroBits n ≥ bitIslands n := by
          rw [zeroBits_bit hbit_ne, bitIslands_bit_add_right] at h
          cases b <;> cases hb : n.bodd <;> simp [hb] at h00 h ⊢ <;> omega
        obtain ⟨p, hp, hres⟩ := ih hn hrec
        refine ⟨p + 1, ?_, ?_⟩
        · rw [Nat.size_bit hbit_ne]
          omega
        · rw [pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, Nat.bit_div_two]
          exact hres

/-- The coordinator's internal-pigeonhole statement, as a corollary. -/
theorem exists_internal_double_zero {n : ℕ} (hn : 1 ≤ n)
    (h : zeroBits n ≥ bitIslands n + 1) :
    ∃ p < Nat.size n, (n / 2 ^ p) % 4 = 0 := by
  apply exists_internal_double_zero_of_zeroBits_ge_bitIslands n (by omega)
  omega

/-- At the first implicit leading-zero position the residue is vacuously zero. -/
theorem double_zero_at_size (n : ℕ) : (n / 2 ^ Nat.size n) % 4 = 0 := by
  rw [Nat.div_eq_of_lt (Nat.lt_size_self n)]

/-- Nonzeroness in the stronger pigeonhole theorem is necessary. -/
theorem internal_pigeonhole_requires_nonzero :
    ¬ ∀ n : ℕ, zeroBits n ≥ bitIslands n →
      ∃ p < Nat.size n, (n / 2 ^ p) % 4 = 0 := by
  intro h
  obtain ⟨p, hp, _⟩ := h 0 (by decide)
  simp at hp

/-- Replacing `zeroBits ≥ bitIslands` by `zeroBits + 1 ≥ bitIslands` is too weak. -/
theorem internal_pigeonhole_hypothesis_sharp :
    zeroBits 1 + 1 ≥ bitIslands 1 ∧
      ¬ ∃ p < Nat.size 1, (1 / 2 ^ p) % 4 = 0 := by
  constructor
  · decide
  · rintro ⟨p, hp, hres⟩
    have hp' : p < 1 := by simpa using hp
    have : p = 0 := by omega
    subst p
    norm_num at hres

/-- Both parity-sharp bounds are attained by alternating bit strings. -/
theorem alternating_sharpness_examples :
    bitIslands 21 + (21 : ℕ).bodd.toNat = 2 * Nat.popCount 21 ∧
    bitIslands 21 = 2 * zeroBits 21 + (21 : ℕ).bodd.toNat ∧
    bitIslands 42 + (42 : ℕ).bodd.toNat = 2 * Nat.popCount 42 ∧
    bitIslands 42 = 2 * zeroBits 42 + (42 : ℕ).bodd.toNat := by
  decide

/-- Exact low-bit semantics of the double-zero residue condition. -/
theorem double_zero_iff_testBit (n p : ℕ) :
    (n / 2 ^ p) % 4 = 0 ↔
      n.testBit p = false ∧ n.testBit (p + 1) = false := by
  have hfour : (n / 2 ^ p) % 4 = 0 ↔
      (n / 2 ^ p) % 2 = 0 ∧ ((n / 2 ^ p) / 2) % 2 = 0 := by omega
  rw [hfour]
  simp only [Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_div_two,
    Nat.testBit_div_two_pow, Nat.zero_add, Nat.add_zero, Nat.add_comm]

#print axioms CollatzIslandCompensation.testBit_transition
#print axioms CollatzIslandCompensation.bitIslands_mod_two


end CollatzIslandCompensation
