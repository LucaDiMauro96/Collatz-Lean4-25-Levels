-- Integration fragment for the autonomous Level25 file.
-- Append after the sealed Level24 Gauss API; this reopens its namespace.
-- The surrounding file owns its library header and options.

namespace CollatzGaussClosure

def periodicBlockRepeat (u : List Bool) : ℕ → List Bool
  | 0 => []
  | t + 1 => periodicBlockRepeat u t ++ u

def periodicPrefix (u : List Bool) (k : ℕ) : List Bool :=
  periodicBlockRepeat u (k / u.length) ++ u.take (k % u.length)

theorem foldl_wordNext_snd_periodic (v : List Bool) (tc : ℕ × ℕ) :
    (v.foldl wordNext tc).2 =
      3 ^ (List.count true v) * tc.2 + 2 ^ tc.1 * wordCorrection v := by
  induction v generalizing tc with
  | nil => simp [wordCorrection, wordData]
  | cons b v ih =>
      change (v.foldl wordNext (wordNext tc b)).2 =
        3 ^ (List.count true (b :: v)) * tc.2 +
          2 ^ tc.1 * (v.foldl wordNext (wordNext (0, 0) b)).2
      rw [ih (wordNext tc b), ih (wordNext (0, 0) b)]
      cases b <;> simp [wordNext, pow_succ] <;> ring

theorem wordCorrection_append_periodic (w v : List Bool) :
    wordCorrection (w ++ v) =
      3 ^ (List.count true v) * wordCorrection w +
        2 ^ w.length * wordCorrection v := by
  simp only [wordCorrection, wordData, List.foldl_append]
  rw [foldl_wordNext_snd_periodic, foldl_wordNext_fst]
  simp
  rfl

@[simp] theorem periodicBlockRepeat_nil (u : List Bool) :
    periodicBlockRepeat u 0 = [] := rfl

theorem periodicBlockRepeat_succ (u : List Bool) (t : ℕ) :
    periodicBlockRepeat u (t + 1) = periodicBlockRepeat u t ++ u := rfl

theorem periodicBlockRepeat_length (u : List Bool) :
    ∀ t : ℕ, (periodicBlockRepeat u t).length = t * u.length := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih => simp [periodicBlockRepeat, ih, Nat.succ_mul]

theorem periodicBlockRepeat_count (u : List Bool) :
    ∀ t : ℕ, List.count true (periodicBlockRepeat u t) =
      t * List.count true u := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih => simp [periodicBlockRepeat, ih, List.count_append, Nat.succ_mul]

theorem periodicBlockRepeat_correction_add (u : List Bool) (d : ℕ)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9) :
    ∀ t : ℕ, wordCorrection (periodicBlockRepeat u t) +
      d * 2 ^ (t * u.length) = d * 9 ^ t := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih =>
      calc
        wordCorrection (periodicBlockRepeat u (t + 1)) +
            d * 2 ^ ((t + 1) * u.length) =
          9 * wordCorrection (periodicBlockRepeat u t) +
            2 ^ (t * u.length) * (wordCorrection u + d * 2 ^ u.length) := by
              rw [periodicBlockRepeat, wordCorrection_append_periodic,
                periodicBlockRepeat_length, huCount]
              rw [Nat.succ_mul, pow_add]
              ring
        _ = 9 * wordCorrection (periodicBlockRepeat u t) +
            2 ^ (t * u.length) * (d * 9) := by rw [huCorr]
        _ = 9 * (wordCorrection (periodicBlockRepeat u t) +
            d * 2 ^ (t * u.length)) := by ring
        _ = 9 * (d * 9 ^ t) := by rw [ih]
        _ = d * 9 ^ (t + 1) := by rw [pow_succ]; ring

theorem periodicBlockRepeat_append_residue_dvd
    (u v : List Bool) (d e t : ℕ)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hv : 3 ^ (List.count true v) * d =
      wordCorrection v + 2 ^ v.length * e) :
    2 ^ (t * u.length + v.length) ∣
      gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d := by
  have hlen : (periodicBlockRepeat u t ++ v).length =
      t * u.length + v.length := by
    rw [List.length_append, periodicBlockRepeat_length]
  have hcount : List.count true (periodicBlockRepeat u t ++ v) =
      2 * t + List.count true v := by
    rw [List.count_append, periodicBlockRepeat_count, huCount]
    omega
  have hCw : wordCorrection (periodicBlockRepeat u t ++ v) =
      3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
        2 ^ (t * u.length) * wordCorrection v := by
    rw [wordCorrection_append_periodic, periodicBlockRepeat_length]
  have hCblock := periodicBlockRepeat_correction_add u d huCount huCorr t
  have hGauss := gaussCanonicalResidue_modEq (periodicBlockRepeat u t ++ v)
  rw [hlen, hcount, hCw] at hGauss
  have hH : 2 ^ (t * u.length + v.length) ∣
      3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v) :=
    Nat.modEq_zero_iff_dvd.mp hGauss
  have hthree : 3 ^ (2 * t) = 9 ^ t := by
    rw [pow_mul]
    norm_num
  have hkey :
      (3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v)) +
          2 ^ (t * u.length + v.length) * e =
        3 ^ (2 * t + List.count true v) *
          (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
    calc
      (3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v)) +
          2 ^ (t * u.length + v.length) * e =
        3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) *
            (wordCorrection v + 2 ^ v.length * e) := by
              rw [pow_add]
              ring
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * (3 ^ (List.count true v) * d) := by rw [← hv]
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) *
            (wordCorrection (periodicBlockRepeat u t) +
              d * 2 ^ (t * u.length)) := by ring
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * (d * 9 ^ t) := by rw [hCblock]
      _ = 3 ^ (2 * t + List.count true v) *
          (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
            rw [← hthree, pow_add]
            ring
  have hX : 2 ^ (t * u.length + v.length) ∣
      3 ^ (2 * t + List.count true v) *
        (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
    rw [← hkey]
    exact dvd_add hH (dvd_mul_right _ _)
  have hcop : Nat.gcd (2 ^ (t * u.length + v.length))
      (3 ^ (2 * t + List.count true v)) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow _ _
  have hmod : 3 ^ (2 * t + List.count true v) *
        (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) ≡
      3 ^ (2 * t + List.count true v) * 0
        [MOD 2 ^ (t * u.length + v.length)] := by
    simpa using Nat.modEq_zero_iff_dvd.mpr hX
  have hdmod : gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d ≡
      0 [MOD 2 ^ (t * u.length + v.length)] := by
    have hcancel := Nat.ModEq.cancel_left_of_coprime hcop hmod
    simpa using hcancel
  exact Nat.modEq_zero_iff_dvd.mp hdmod

theorem periodicPrefix_length (u : List Bool) (hp : 0 < u.length) (k : ℕ) :
    (periodicPrefix u k).length = k := by
  have hr : k % u.length < u.length := Nat.mod_lt _ hp
  rw [periodicPrefix, List.length_append, periodicBlockRepeat_length,
    List.length_take, Nat.min_eq_left hr.le]
  exact Nat.div_add_mod' k u.length

theorem periodicPrefix_residue_dvd (u : List Bool) (d : ℕ)
    (hp : 0 < u.length)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix u k) + d := by
  have hr : k % u.length < u.length := Nat.mod_lt _ hp
  obtain ⟨e, he⟩ := hprefix (k % u.length) hr
  have hv : 3 ^ (List.count true (u.take (k % u.length))) * d =
      wordCorrection (u.take (k % u.length)) +
        2 ^ (u.take (k % u.length)).length * e := by
    rw [List.length_take, Nat.min_eq_left hr.le]
    exact he
  have h := periodicBlockRepeat_append_residue_dvd
    u (u.take (k % u.length)) d e (k / u.length) huCount huCorr hv
  rw [List.length_take, Nat.min_eq_left hr.le, Nat.div_add_mod'] at h
  exact h

theorem periodicPrefix_residue_eq_bound (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {N k : ℕ} (hN : gaussCanonicalResidue (periodicPrefix u k) = N) :
    2 ^ k ≤ N + d := by
  rw [← hN]
  exact Nat.le_of_dvd (by omega)
    (periodicPrefix_residue_dvd u d hp huCount huCorr hprefix k)

theorem periodicPrefix_residue_add_eq (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hdk : d ≤ 2 ^ k) :
    gaussCanonicalResidue (periodicPrefix u k) + d = 2 ^ k := by
  have hlt := gaussCanonicalResidue_lt (periodicPrefix u k)
  rw [periodicPrefix_length u hp k] at hlt
  apply Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (periodicPrefix_residue_dvd u d hp huCount huCorr hprefix k)
  calc
    gaussCanonicalResidue (periodicPrefix u k) + d < 2 ^ k + d :=
      Nat.add_lt_add_right hlt d
    _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hdk _
    _ = 2 * 2 ^ k := by ring

theorem periodicPrefix_residue_eq_inj (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {N j k : ℕ} (hdj : d ≤ 2 ^ j) (hdk : d ≤ 2 ^ k)
    (hj : gaussCanonicalResidue (periodicPrefix u j) = N)
    (hk : gaussCanonicalResidue (periodicPrefix u k) = N) : j = k := by
  have hj' := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdj
  have hk' := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  rw [hj] at hj'
  rw [hk] at hk'
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  exact hj'.symm.trans hk'

theorem periodicPrefix_shell_escape (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {L k : ℕ} (hcut : 2 ^ L + d ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix u k) := by
  have hdk : d ≤ 2 ^ k := by
    have hL : 0 < 2 ^ L := by positivity
    omega
  have h := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  omega

theorem periodicPrefix_mem_own_shell (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hk : 1 ≤ k) (hdd : 2 * d ≤ 2 ^ k) :
    2 ^ (k - 1) ≤ gaussCanonicalResidue (periodicPrefix u k) ∧
      gaussCanonicalResidue (periodicPrefix u k) < 2 ^ k := by
  have hdk : d ≤ 2 ^ k := by omega
  have h := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  have hlt := gaussCanonicalResidue_lt (periodicPrefix u k)
  rw [periodicPrefix_length u hp k] at hlt
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 2 ^ (k - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (k - 1) := by ring
  constructor <;> omega

theorem periodicPrefix_size (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hk : 1 ≤ k) (hdd : 2 * d ≤ 2 ^ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix u k)) = k := by
  have h := periodicPrefix_mem_own_shell u d hp hd huCount huCorr hprefix hk hdd
  have hupper : Nat.size (gaussCanonicalResidue (periodicPrefix u k)) ≤ k :=
    Nat.size_le.mpr h.2
  have hlower : k - 1 < Nat.size (gaussCanonicalResidue (periodicPrefix u k)) :=
    Nat.lt_size.mpr h.1
  omega

theorem periodicBlockRepeat_isRebel (u : List Bool)
    (huCount : List.count true u = 2) (huPow : 2 ^ u.length ≤ 9) (t : ℕ) :
    IsRebelWord (periodicBlockRepeat u t) := by
  unfold IsRebelWord
  rw [periodicBlockRepeat_length, periodicBlockRepeat_count, huCount]
  calc
    2 ^ (t * u.length) = (2 ^ u.length) ^ t := by rw [Nat.mul_comm, pow_mul]
    _ ≤ 9 ^ t := Nat.pow_le_pow_left huPow t
    _ = 3 ^ (t * 2) := by rw [Nat.mul_comm, pow_mul]; norm_num

-- Finite prefix witnesses for the four requested blocks.
theorem periodicPrefixData_TT :
    ∀ r : ℕ, r < [true, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, true].take r)) * 1 =
        wordCorrection ([true, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 := by simp at hr; omega
  rcases hr' with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

theorem periodicPrefixData_TTF :
    ∀ r : ℕ, r < [true, true, false].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, true, false].take r)) * 5 =
        wordCorrection ([true, true, false].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨10, by decide⟩

theorem periodicPrefixData_TFT :
    ∀ r : ℕ, r < [true, false, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, false, true].take r)) * 7 =
        wordCorrection ([true, false, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨7, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨5, by decide⟩

theorem periodicPrefixData_FTT :
    ∀ r : ℕ, r < [false, true, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([false, true, true].take r)) * 10 =
        wordCorrection ([false, true, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨10, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩

theorem periodicPrefix_TT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, true] k) + 1 :=
  periodicPrefix_residue_dvd [true, true] 1 (by decide) (by decide) (by decide)
    periodicPrefixData_TT k

theorem periodicPrefix_TTF_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, true, false] k) + 5 :=
  periodicPrefix_residue_dvd [true, true, false] 5 (by decide) (by decide) (by decide)
    periodicPrefixData_TTF k

theorem periodicPrefix_TFT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, false, true] k) + 7 :=
  periodicPrefix_residue_dvd [true, false, true] 7 (by decide) (by decide) (by decide)
    periodicPrefixData_TFT k

theorem periodicPrefix_FTT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [false, true, true] k) + 10 :=
  periodicPrefix_residue_dvd [false, true, true] 10 (by decide) (by decide) (by decide)
    periodicPrefixData_FTT k

theorem periodicPrefix_TT_add_one (k : ℕ) :
    gaussCanonicalResidue (periodicPrefix [true, true] k) + 1 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT
  have h : 0 < 2 ^ k := by positivity
  omega

theorem periodicPrefix_TTF_add_five {k : ℕ} (hk : 3 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [true, true, false] k) + 5 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF
  exact (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TFT_add_seven {k : ℕ} (hk : 3 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [true, false, true] k) + 7 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT
  exact (by decide : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_FTT_add_ten {k : ℕ} (hk : 4 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [false, true, true] k) + 10 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT
  exact (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 1 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, true] k) :=
  periodicPrefix_shell_escape [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT hcut

theorem periodicPrefix_TTF_shell_escape {L k : ℕ} (hcut : 2 ^ L + 5 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, true, false] k) :=
  periodicPrefix_shell_escape [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF hcut

theorem periodicPrefix_TFT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 7 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, false, true] k) :=
  periodicPrefix_shell_escape [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT hcut

theorem periodicPrefix_FTT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 10 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [false, true, true] k) :=
  periodicPrefix_shell_escape [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT hcut

theorem periodicPrefix_TT_size {k : ℕ} (hk : 1 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true] k)) = k := by
  apply periodicPrefix_size [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT hk
  exact (by decide : 2 * 1 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TTF_size {k : ℕ} (hk : 4 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true, false] k)) = k := by
  apply periodicPrefix_size [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF (by omega)
  exact (by decide : 2 * 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TFT_size {k : ℕ} (hk : 4 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, false, true] k)) = k := by
  apply periodicPrefix_size [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT (by omega)
  exact (by decide : 2 * 7 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_FTT_size {k : ℕ} (hk : 5 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [false, true, true] k)) = k := by
  apply periodicPrefix_size [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT (by omega)
  exact (by decide : 2 * 10 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicBlockRepeat_TT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_TTF_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, true, false] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_TFT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, false, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_FTT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [false, true, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

-- Separate small-horizon certificates; these are not used above.
theorem periodic_residue_eq_of_add_eq {R N d M : ℕ}
    (hR : R + d = M) (hN : N + d = M) : R = N := by
  omega

theorem audit_periodic_TTF_k0 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_TTF_k1 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 1) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 1) (n := 1)
  · decide
  · decide

theorem audit_periodic_TTF_k2 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 2) = 3 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 2) (n := 3)
  · decide
  · decide

theorem audit_periodic_TFT_k0 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_TFT_k1 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 1) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 1) (n := 1)
  · decide
  · decide

theorem audit_periodic_TFT_k2 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 2) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 2) (n := 1)
  · decide
  · decide

theorem audit_periodic_FTT_k0 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_FTT_k1 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 1) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 1) (n := 0)
  · decide
  · decide

theorem audit_periodic_FTT_k2 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 2) = 2 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 2) (n := 2)
  · decide
  · decide

theorem audit_periodic_FTT_k3 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 3) = 6 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 3) (n := 6)
  · decide
  · decide

theorem audit_periodic_TT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, true] k)) =
      [0, 1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, true] 0) = 0 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 0) (by decide)
  have h1 : gaussCanonicalResidue (periodicPrefix [true, true] 1) = 1 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 1) (by decide)
  have h2 : gaussCanonicalResidue (periodicPrefix [true, true] 2) = 3 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 2) (by decide)
  have h3 : gaussCanonicalResidue (periodicPrefix [true, true] 3) = 7 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 3) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, true] 4) = 15 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 4) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, true] 5) = 31 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 5) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, true] 6) = 63 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 6) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, true] 7) = 127 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 7) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, true] 8) = 255 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 8) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, true] 9) = 511 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 9) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, true] 10) = 1023 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 10) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, true] 11) = 2047 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 11) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, true] 12) = 4095 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 12) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TTF_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, true, false] k)) =
      [0, 1, 3, 3, 11, 27, 59, 123, 251, 507, 1019, 2043, 4091] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, true, false] 0) = 0 := by
    exact audit_periodic_TTF_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [true, true, false] 1) = 1 := by
    exact audit_periodic_TTF_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [true, true, false] 2) = 3 := by
    exact audit_periodic_TTF_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [true, true, false] 3) = 3 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 3) (by decide)) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, true, false] 4) = 11 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, true, false] 5) = 27 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, true, false] 6) = 59 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, true, false] 7) = 123 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, true, false] 8) = 251 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, true, false] 9) = 507 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, true, false] 10) = 1019 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, true, false] 11) = 2043 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, true, false] 12) = 4091 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TFT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, false, true] k)) =
      [0, 1, 1, 1, 9, 25, 57, 121, 249, 505, 1017, 2041, 4089] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, false, true] 0) = 0 := by
    exact audit_periodic_TFT_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [true, false, true] 1) = 1 := by
    exact audit_periodic_TFT_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [true, false, true] 2) = 1 := by
    exact audit_periodic_TFT_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [true, false, true] 3) = 1 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 3) (by decide)) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, false, true] 4) = 9 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, false, true] 5) = 25 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, false, true] 6) = 57 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, false, true] 7) = 121 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, false, true] 8) = 249 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, false, true] 9) = 505 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, false, true] 10) = 1017 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, false, true] 11) = 2041 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, false, true] 12) = 4089 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_FTT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [false, true, true] k)) =
      [0, 0, 2, 6, 6, 22, 54, 118, 246, 502, 1014, 2038, 4086] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [false, true, true] 0) = 0 := by
    exact audit_periodic_FTT_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [false, true, true] 1) = 0 := by
    exact audit_periodic_FTT_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [false, true, true] 2) = 2 := by
    exact audit_periodic_FTT_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [false, true, true] 3) = 6 := by
    exact audit_periodic_FTT_k3
  have h4 : gaussCanonicalResidue (periodicPrefix [false, true, true] 4) = 6 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [false, true, true] 5) = 22 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [false, true, true] 6) = 54 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [false, true, true] 7) = 118 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [false, true, true] 8) = 246 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [false, true, true] 9) = 502 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [false, true, true] 10) = 1014 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [false, true, true] 11) = 2038 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [false, true, true] 12) = 4086 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TTF_exact_formula_k2_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [true, true, false] 2) + 5 = 2 ^ 2) := by
  rw [audit_periodic_TTF_k2]
  decide

theorem audit_periodic_TFT_exact_formula_k2_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [true, false, true] 2) + 7 = 2 ^ 2) := by
  rw [audit_periodic_TFT_k2]
  decide

theorem audit_periodic_FTT_exact_formula_k3_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [false, true, true] 3) + 10 = 2 ^ 3) := by
  rw [audit_periodic_FTT_k3]
  decide

theorem audit_periodic_TTF_size_k3_is_two :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true, false] 3)) = 2 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, true, false] 3) = 3 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 3) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TFT_size_k3_is_one :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, false, true] 3)) = 1 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, false, true] 3) = 1 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 3) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_FTT_size_k4_is_three :
    Nat.size (gaussCanonicalResidue (periodicPrefix [false, true, true] 4)) = 3 := by
  have hR : gaussCanonicalResidue (periodicPrefix [false, true, true] 4) = 6 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 4) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TT_shell_at_length_eq_L :
    2 ^ (2 - 1) ≤ gaussCanonicalResidue (periodicPrefix [true, true] 2) ∧
      gaussCanonicalResidue (periodicPrefix [true, true] 2) < 2 ^ 2 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, true] 2) = 3 :=
    periodic_residue_eq_of_add_eq (periodicPrefix_TT_add_one 2) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TFT_prefix_k2_not_rebel :
    ¬ IsRebelWord (periodicPrefix [true, false, true] 2) := by decide

theorem audit_periodic_FTT_prefix_k1_not_rebel :
    ¬ IsRebelWord (periodicPrefix [false, true, true] 1) := by decide

theorem audit_periodic_FTT_prefix_k2_not_rebel :
    ¬ IsRebelWord (periodicPrefix [false, true, true] 2) := by decide

end CollatzGaussClosure
