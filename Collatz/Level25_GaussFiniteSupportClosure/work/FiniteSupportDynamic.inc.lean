
namespace CollatzGaussClosure

-- Append after the renamed, autonomous Level24 base, inside its namespace.
-- No declaration below asserts either asymptotic frontier.

theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show j + (k + 1) = (j + k) + 1 by omega, cycleOdds, ih,
        cycleOdds, acceleratedOrbit_add]
      omega

theorem acceleratedOrbit_one_two_mul (q : ℕ) : acceleratedOrbit 1 (2 * q) = 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
        acceleratedOrbit_succ, acceleratedOrbit_succ, ih]
      simp

theorem acceleratedOrbit_one_two_mul_add_one (q : ℕ) :
    acceleratedOrbit 1 (2 * q + 1) = 2 := by
  rw [acceleratedOrbit_succ, acceleratedOrbit_one_two_mul, acceleratedStep_one]

theorem cycleOdds_one_two_mul (q : ℕ) : cycleOdds 1 (2 * q) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      simp only [cycleOdds]
      rw [acceleratedOrbit_one_two_mul_add_one, acceleratedOrbit_one_two_mul, ih]
      norm_num [Nat.even_iff]

theorem cycleOdds_one_two_mul_add_one (q : ℕ) : cycleOdds 1 (2 * q + 1) = q + 1 := by
  rw [cycleOdds, acceleratedOrbit_one_two_mul, cycleOdds_one_two_mul]
  norm_num [Nat.even_iff]

theorem cycleOdds_one_le_div_add_one (s : ℕ) : cycleOdds 1 s ≤ s / 2 + 1 := by
  have hdiv := Nat.div_add_mod s 2
  rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
  · have heq : s = 2 * (s / 2) := by omega
    calc
      cycleOdds 1 s = cycleOdds 1 (2 * (s / 2)) := congrArg (cycleOdds 1) heq
      _ = s / 2 := cycleOdds_one_two_mul (s / 2)
      _ ≤ s / 2 + 1 := by omega
  · have heq : s = 2 * (s / 2) + 1 := by omega
    calc
      cycleOdds 1 s = cycleOdds 1 (2 * (s / 2) + 1) := congrArg (cycleOdds 1) heq
      _ ≤ s / 2 + 1 := Nat.le_of_eq (cycleOdds_one_two_mul_add_one (s / 2))

/-- The extra one in the exponent absorbs an odd tail step.  At `q = 755 + r`,
this is `729^151 * 3^r < 1024^151 * 4^r`. -/
theorem three_pow_151_add_lt_two_pow_two_mul {q : ℕ} (hq : 755 ≤ q) :
    3 ^ (151 + q) < 2 ^ (2 * q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hbase : (729 : ℕ) ^ 151 < 1024 ^ 151 :=
    Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  have hfactor : (3 : ℕ) ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have hmul : (729 : ℕ) ^ 151 * 3 ^ r < 1024 ^ 151 * 4 ^ r :=
    Nat.mul_lt_mul_of_lt_of_le hbase hfactor (by positivity)
  calc
    3 ^ (151 + (755 + r)) = 3 ^ (906 + r) := by congr 1 ; omega
    _ = 3 ^ 906 * 3 ^ r := by rw [pow_add]
    _ = (3 ^ 6) ^ 151 * 3 ^ r := by rw [show 906 = 6 * 151 by norm_num, pow_mul]
    _ = 729 ^ 151 * 3 ^ r := by norm_num
    _ < 1024 ^ 151 * 4 ^ r := hmul
    _ = (2 ^ 10) ^ 151 * (2 ^ 2) ^ r := by norm_num
    _ = 2 ^ (10 * 151 + 2 * r) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ = 2 ^ (2 * (755 + r)) := by congr 1 ; omega

/-- Once a hitting time of at most 150 is known, time 1660 is a uniform
non-rebel cutoff.  The proof uses no finite computation beyond the sealed hit. -/
theorem nonrebel_growth_of_reachesOneWithin_150 {n k : ℕ}
    (hn : ReachesOneWithin24 n 150) (hk : 1660 ≤ k) :
    3 ^ cycleOdds n k < 2 ^ k := by
  obtain ⟨k0, hk0, hhit⟩ := hn
  have hk0k : k0 ≤ k := by omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk0k
  have hq : 755 ≤ s / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 (by omega)
  have hcount : cycleOdds n (k0 + s) ≤ 151 + s / 2 := by
    rw [cycleOdds_add, hhit]
    have h0 := cycleOdds_le n k0
    have h1 := cycleOdds_one_le_div_add_one s
    omega
  have hpow : 3 ^ cycleOdds n (k0 + s) ≤ 3 ^ (151 + s / 2) :=
    Nat.pow_le_pow_right (by norm_num) hcount
  have hstrong := three_pow_151_add_lt_two_pow_two_mul hq
  have hdiv := Nat.div_add_mod s 2
  have hden : 2 ^ (2 * (s / 2)) ≤ 2 ^ (k0 + s) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hpow.trans_lt (hstrong.trans_le hden)

/-- A strict growth inequality for the canonical residue contradicts rebellion
of the original word; no size or reconstruction hypothesis is needed. -/
theorem rebel_growth_contradiction {n k : ℕ} {ω : List Bool}
    (hword : parityWord n k = ω) (hgrowth : 3 ^ cycleOdds n k < 2 ^ k) :
    ¬ IsRebelWord ω := by
  intro hrebel
  have hcount : cycleOdds n k = List.count true ω := by
    rw [cycleOdds_eq_count_true, hword]
  have hlength : ω.length = k := by rw [← hword, parityWord_length]
  change 2 ^ ω.length ≤ 3 ^ (List.count true ω) at hrebel
  rw [hlength, ← hcount] at hrebel
  exact (Nat.not_le_of_lt hgrowth) hrebel

/-- The exact dynamic shell-tail form proposed for Level25.  This remains an
explicit open premise of the final conditional theorems. -/
abbrev FiniteSupportNonTrappingDynamic : Prop :=
  ∀ L : ℕ, 13 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
    ∀ n : ℕ, 2 ^ (L - 1) ≤ n → n < 2 ^ L →
      ∀ k : ℕ, K1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k

/-- Sealed FSNT implies the dynamic form, with the same cutoff at every shell. -/
theorem finiteSupportNonTrappingDynamic_of_nonTrapping
    (hnontrapping : FiniteSupportNonTrapping) : FiniteSupportNonTrappingDynamic := by
  intro L hL
  obtain ⟨K1, hLK1, hout⟩ := hnontrapping L (by omega)
  refine ⟨K1, hLK1, ?_⟩
  intro n hlo hhi k hk
  by_contra hnot
  have hrebel : IsRebelWord (parityWord n k) := by
    change 2 ^ (parityWord n k).length ≤ 3 ^ ((parityWord n k).count true)
    rw [parityWord_length, ← cycleOdds_eq_count_true]
    omega
  have hsizeL : Nat.size n ≤ L := Nat.size_le.mpr hhi
  have hsizek : Nat.size n ≤ k := hsizeL.trans (hLK1.trans hk)
  have hR : gaussCanonicalResidue (parityWord n k) = n :=
    gaussCanonicalResidue_parityWord hsizek
  exact (hout k hk (parityWord n k) (parityWord_length n k) hrebel)
    (by rw [hR]; exact ⟨hlo, hhi⟩)

/-- Conversely, high shells are immediate and the eleven low shells use the
sealed reachability certificate through 4096 with the uniform cutoff 1660. -/
theorem finiteSupportNonTrapping_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic) : FiniteSupportNonTrapping := by
  intro L hL
  by_cases h13 : 13 ≤ L
  · obtain ⟨K1, hLK1, hout⟩ := hdynamic L h13
    refine ⟨K1, hLK1, ?_⟩
    intro k hk ω hlength hrebel hshell
    have hword : parityWord (gaussCanonicalResidue ω) k = ω := by
      rw [← hlength]
      exact parityWord_gaussCanonicalResidue ω
    exact (rebel_growth_contradiction hword
      (hout (gaussCanonicalResidue ω) hshell.1 hshell.2 k hk)) hrebel
  · refine ⟨1660, by omega, ?_⟩
    intro k hk ω hlength hrebel hshell
    have hnpos : 1 ≤ gaussCanonicalResidue ω := by
      have hpow : 2 ^ 1 ≤ 2 ^ (L - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hpow
      omega
    have hnmax : gaussCanonicalResidue ω ≤ 4096 := by
      have hpow : 2 ^ L ≤ 2 ^ 12 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hpow
      omega
    have hreach := reachesOneWithin24_150_of_pos_of_le_4096 hnpos hnmax
    have hgrowth := nonrebel_growth_of_reachesOneWithin_150 hreach hk
    have hword : parityWord (gaussCanonicalResidue ω) k = ω := by
      rw [← hlength]
      exact parityWord_gaussCanonicalResidue ω
    exact (rebel_growth_contradiction hword hgrowth) hrebel

/-- Literal equivalence of the sealed frontier and its dynamic shell-tail form. -/
theorem finiteSupportNonTrapping_iff_dynamic :
    FiniteSupportNonTrapping ↔ FiniteSupportNonTrappingDynamic := by
  exact ⟨finiteSupportNonTrappingDynamic_of_nonTrapping,
    finiteSupportNonTrapping_of_dynamic⟩

/-- Dynamic-premise form of the conditional Level25 master theorem.  The
canonical `collatz_master_theorem_25` alias can retain the original FSNT premise;
this suffix avoids a duplicate declaration during fragment integration. -/
theorem collatz_master_theorem_25_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_master_theorem_24
    (finiteSupportNonTrapping_of_dynamic hdynamic) hwindow

/-- Dynamic-premise minimal-counterexample closure under the same assumptions. -/
theorem no_minimalCounterexample_25_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n := by
  exact no_minimalCounterexample_24
    (finiteSupportNonTrapping_of_dynamic hdynamic) hwindow

end CollatzGaussClosure
