import Mathlib

/-! Exact finite data for the accelerated 16-step residue tree. -/

set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace CollatzSurvivorTree16.Kernel

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Numerical data obtained by following one concrete parity word. -/
structure ResidueProfile where
  odds : ℕ
  correction : ℕ
  terminal : ℕ
  deriving DecidableEq

/-- Reverse structural recursion for concrete affine/parity data. -/
def residueProfile (n : ℕ) : ℕ → ResidueProfile
  | 0 => ⟨0, 0, n⟩
  | k + 1 =>
      let d := residueProfile (acceleratedStep n) k
      if Even n then
        ⟨d.odds, 2 * d.correction, d.terminal⟩
      else
        ⟨d.odds + 1, 2 * d.correction + 3 ^ d.odds, d.terminal⟩

/-- Odds-only structural recursion, suitable for small ordinary-kernel certificates. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let d := cycleOdds (acceleratedStep n) k
      if Even n then d else d + 1

/-- The executable recursion is exactly the odd-count projection of the Level-9 profile. -/
theorem cycleOdds_eq_profile (n : ℕ) (k : ℕ) :
    cycleOdds n k = (residueProfile n k).odds := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [cycleOdds, residueProfile]
      rw [ih]
      split <;> rfl

/-- The canonical forward odd-count recursion, included as an integration adapter. -/
def forwardCycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => forwardCycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0

/-- The reverse orbit recurrence used by the block-addition proof. -/
theorem acceleratedOrbit_succ_reverse (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Odd counts add over consecutive blocks for the executable recursion. -/
theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  induction j generalizing n with
  | zero => simp [cycleOdds, acceleratedOrbit]
  | succ j ih =>
      rw [show j + 1 + k = (j + k) + 1 by omega]
      simp only [cycleOdds]
      rw [ih, acceleratedOrbit_succ_reverse]
      by_cases h : Even n
      · simp [h]
      · simp [h, Nat.add_assoc]
        omega

/-- The executable odd count is exactly the canonical forward odd count. -/
theorem cycleOdds_eq_forward (n : ℕ) (k : ℕ) :
    cycleOdds n k = forwardCycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cycleOdds_add]
      simp only [forwardCycleOdds, ← ih]
      congr 1
      by_cases h : Odd (acceleratedOrbit n k)
      · have hn : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr h
        simp [cycleOdds, h, hn]
      · have he : Even (acceleratedOrbit n k) := Nat.not_odd_iff_even.mp h
        simp [cycleOdds, h, he]

/-- Affine correction in the corresponding exact affine identity. -/
def affineCorrection (n : ℕ) (k : ℕ) : ℕ := (residueProfile n k).correction

/-- The Level-9 eight-step parent predicate. -/
def Survives8 (r : ℕ) : Prop := 6 ≤ cycleOdds r 8

/-- The raw sixteen-step predicate stated in the original brief. -/
def Survives16 (x : ℕ) : Prop := 11 ≤ cycleOdds x 16

instance survives8Decidable (r : ℕ) : Decidable (Survives8 r) :=
  inferInstanceAs (Decidable (6 ≤ cycleOdds r 8))

instance survives16Decidable (x : ℕ) : Decidable (Survives16 x) :=
  inferInstanceAs (Decidable (11 ≤ cycleOdds x 16))

/-- Boolean form of the raw sixteen-step classifier. -/
def survives16b (x : ℕ) : Bool := decide (Survives16 x)

/-- A counterexample to the claimed raw 16-to-8 hierarchy. -/
theorem counterexample_73 :
    Survives16 73 ∧ ¬ Survives8 (73 % 256) := by decide

/-- The claimed hierarchy is therefore false as a universal statement. -/
theorem not_survives16_implies_survives8 :
    ¬ ∀ x : ℕ, Survives16 x → Survives8 (x % 256) := by
  intro h
  exact counterexample_73.2 (h 73 counterexample_73.1)

/-- Corrected tree predicate: retain only children of the 37 surviving parents. -/
def TreeSurvives16 (x : ℕ) : Prop := Survives8 (x % 256) ∧ Survives16 x

instance treeSurvives16Decidable (x : ℕ) : Decidable (TreeSurvives16 x) :=
  inferInstanceAs (Decidable (Survives8 (x % 256) ∧ Survives16 x))

/-- The corrected predicate has the requested parent-hierarchy projection. -/
theorem treeSurvives16_implies_survives8 {x : ℕ} (h : TreeSurvives16 x) :
    Survives8 (x % 256) := h.1

/-- The corrected predicate implies the raw predicate. -/
theorem treeSurvives16_implies_survives16 {x : ℕ} (h : TreeSurvives16 x) :
    Survives16 x := h.2

/-- Count a generic predicate in consecutive blocks, without deciding one large goal. -/
def countBlocks (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) : ℕ :=
  ((List.range a).map (fun r => Nat.count (fun q => p (b * r + q)) b)).sum

/-- Exact block decomposition of `Nat.count`. -/
theorem countBlocks_eq (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) :
    Nat.count p (a * b) = countBlocks p a b := by
  induction a with
  | zero => simp [countBlocks]
  | succ a ih =>
      rw [Nat.succ_mul, Nat.count_add, ih]
      simp only [countBlocks, List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
      congr 1
      simp [Nat.mul_comm]

/-- One raw chunk of 256 consecutive residues. -/
def rawChunkCount (r : ℕ) : ℕ :=
  Nat.count (fun q => Survives16 (256 * r + q)) 256

/-- The raw count over all residues is the sum of 256 independently checked chunks. -/
theorem raw_count_eq_chunks :
    Nat.count Survives16 65536 = ((List.range 256).map rawChunkCount).sum := by
  rw [show 65536 = 256 * 256 by decide, countBlocks_eq]
  rfl

/-- Explicit list of the 37 surviving parents modulo 256. -/
def parentResidues : List ℕ :=
  [27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111, 121, 126, 127,
   137, 155, 159, 167, 169, 191, 206, 207, 222, 223, 225, 231, 233, 235, 239,
   251, 252, 253, 254, 255]

/-- The explicit parent list is exactly the kernel-computed eight-step filtration. -/
theorem parent_filter_eq :
    (List.range 256).filter (fun r => decide (Survives8 r)) = parentResidues := by
  decide

/-- There are exactly 37 surviving parents. -/
theorem parent_count : parentResidues.length = 37 := by decide

-- BEGIN GENERATED CERTIFICATES
/-- Ordinary-kernel certificate for raw consecutive chunk 0. -/
theorem rawChunkCount_0 : rawChunkCount 0 = 41 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 1. -/
theorem rawChunkCount_1 : rawChunkCount 1 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 2. -/
theorem rawChunkCount_2 : rawChunkCount 2 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 3. -/
theorem rawChunkCount_3 : rawChunkCount 3 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 4. -/
theorem rawChunkCount_4 : rawChunkCount 4 = 19 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 5. -/
theorem rawChunkCount_5 : rawChunkCount 5 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 6. -/
theorem rawChunkCount_6 : rawChunkCount 6 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 7. -/
theorem rawChunkCount_7 : rawChunkCount 7 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 8. -/
theorem rawChunkCount_8 : rawChunkCount 8 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 9. -/
theorem rawChunkCount_9 : rawChunkCount 9 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 10. -/
theorem rawChunkCount_10 : rawChunkCount 10 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 11. -/
theorem rawChunkCount_11 : rawChunkCount 11 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 12. -/
theorem rawChunkCount_12 : rawChunkCount 12 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 13. -/
theorem rawChunkCount_13 : rawChunkCount 13 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 14. -/
theorem rawChunkCount_14 : rawChunkCount 14 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 15. -/
theorem rawChunkCount_15 : rawChunkCount 15 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 16. -/
theorem rawChunkCount_16 : rawChunkCount 16 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 17. -/
theorem rawChunkCount_17 : rawChunkCount 17 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 18. -/
theorem rawChunkCount_18 : rawChunkCount 18 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 19. -/
theorem rawChunkCount_19 : rawChunkCount 19 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 20. -/
theorem rawChunkCount_20 : rawChunkCount 20 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 21. -/
theorem rawChunkCount_21 : rawChunkCount 21 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 22. -/
theorem rawChunkCount_22 : rawChunkCount 22 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 23. -/
theorem rawChunkCount_23 : rawChunkCount 23 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 24. -/
theorem rawChunkCount_24 : rawChunkCount 24 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 25. -/
theorem rawChunkCount_25 : rawChunkCount 25 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 26. -/
theorem rawChunkCount_26 : rawChunkCount 26 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 27. -/
theorem rawChunkCount_27 : rawChunkCount 27 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 28. -/
theorem rawChunkCount_28 : rawChunkCount 28 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 29. -/
theorem rawChunkCount_29 : rawChunkCount 29 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 30. -/
theorem rawChunkCount_30 : rawChunkCount 30 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 31. -/
theorem rawChunkCount_31 : rawChunkCount 31 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 32. -/
theorem rawChunkCount_32 : rawChunkCount 32 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 33. -/
theorem rawChunkCount_33 : rawChunkCount 33 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 34. -/
theorem rawChunkCount_34 : rawChunkCount 34 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 35. -/
theorem rawChunkCount_35 : rawChunkCount 35 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 36. -/
theorem rawChunkCount_36 : rawChunkCount 36 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 37. -/
theorem rawChunkCount_37 : rawChunkCount 37 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 38. -/
theorem rawChunkCount_38 : rawChunkCount 38 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 39. -/
theorem rawChunkCount_39 : rawChunkCount 39 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 40. -/
theorem rawChunkCount_40 : rawChunkCount 40 = 36 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 41. -/
theorem rawChunkCount_41 : rawChunkCount 41 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 42. -/
theorem rawChunkCount_42 : rawChunkCount 42 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 43. -/
theorem rawChunkCount_43 : rawChunkCount 43 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 44. -/
theorem rawChunkCount_44 : rawChunkCount 44 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 45. -/
theorem rawChunkCount_45 : rawChunkCount 45 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 46. -/
theorem rawChunkCount_46 : rawChunkCount 46 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 47. -/
theorem rawChunkCount_47 : rawChunkCount 47 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 48. -/
theorem rawChunkCount_48 : rawChunkCount 48 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 49. -/
theorem rawChunkCount_49 : rawChunkCount 49 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 50. -/
theorem rawChunkCount_50 : rawChunkCount 50 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 51. -/
theorem rawChunkCount_51 : rawChunkCount 51 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 52. -/
theorem rawChunkCount_52 : rawChunkCount 52 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 53. -/
theorem rawChunkCount_53 : rawChunkCount 53 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 54. -/
theorem rawChunkCount_54 : rawChunkCount 54 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 55. -/
theorem rawChunkCount_55 : rawChunkCount 55 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 56. -/
theorem rawChunkCount_56 : rawChunkCount 56 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 57. -/
theorem rawChunkCount_57 : rawChunkCount 57 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 58. -/
theorem rawChunkCount_58 : rawChunkCount 58 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 59. -/
theorem rawChunkCount_59 : rawChunkCount 59 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 60. -/
theorem rawChunkCount_60 : rawChunkCount 60 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 61. -/
theorem rawChunkCount_61 : rawChunkCount 61 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 62. -/
theorem rawChunkCount_62 : rawChunkCount 62 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 63. -/
theorem rawChunkCount_63 : rawChunkCount 63 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 64. -/
theorem rawChunkCount_64 : rawChunkCount 64 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 65. -/
theorem rawChunkCount_65 : rawChunkCount 65 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 66. -/
theorem rawChunkCount_66 : rawChunkCount 66 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 67. -/
theorem rawChunkCount_67 : rawChunkCount 67 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 68. -/
theorem rawChunkCount_68 : rawChunkCount 68 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 69. -/
theorem rawChunkCount_69 : rawChunkCount 69 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 70. -/
theorem rawChunkCount_70 : rawChunkCount 70 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 71. -/
theorem rawChunkCount_71 : rawChunkCount 71 = 37 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 72. -/
theorem rawChunkCount_72 : rawChunkCount 72 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 73. -/
theorem rawChunkCount_73 : rawChunkCount 73 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 74. -/
theorem rawChunkCount_74 : rawChunkCount 74 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 75. -/
theorem rawChunkCount_75 : rawChunkCount 75 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 76. -/
theorem rawChunkCount_76 : rawChunkCount 76 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 77. -/
theorem rawChunkCount_77 : rawChunkCount 77 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 78. -/
theorem rawChunkCount_78 : rawChunkCount 78 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 79. -/
theorem rawChunkCount_79 : rawChunkCount 79 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 80. -/
theorem rawChunkCount_80 : rawChunkCount 80 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 81. -/
theorem rawChunkCount_81 : rawChunkCount 81 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 82. -/
theorem rawChunkCount_82 : rawChunkCount 82 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 83. -/
theorem rawChunkCount_83 : rawChunkCount 83 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 84. -/
theorem rawChunkCount_84 : rawChunkCount 84 = 17 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 85. -/
theorem rawChunkCount_85 : rawChunkCount 85 = 42 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 86. -/
theorem rawChunkCount_86 : rawChunkCount 86 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 87. -/
theorem rawChunkCount_87 : rawChunkCount 87 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 88. -/
theorem rawChunkCount_88 : rawChunkCount 88 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 89. -/
theorem rawChunkCount_89 : rawChunkCount 89 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 90. -/
theorem rawChunkCount_90 : rawChunkCount 90 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 91. -/
theorem rawChunkCount_91 : rawChunkCount 91 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 92. -/
theorem rawChunkCount_92 : rawChunkCount 92 = 17 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 93. -/
theorem rawChunkCount_93 : rawChunkCount 93 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 94. -/
theorem rawChunkCount_94 : rawChunkCount 94 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 95. -/
theorem rawChunkCount_95 : rawChunkCount 95 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 96. -/
theorem rawChunkCount_96 : rawChunkCount 96 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 97. -/
theorem rawChunkCount_97 : rawChunkCount 97 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 98. -/
theorem rawChunkCount_98 : rawChunkCount 98 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 99. -/
theorem rawChunkCount_99 : rawChunkCount 99 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 100. -/
theorem rawChunkCount_100 : rawChunkCount 100 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 101. -/
theorem rawChunkCount_101 : rawChunkCount 101 = 36 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 102. -/
theorem rawChunkCount_102 : rawChunkCount 102 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 103. -/
theorem rawChunkCount_103 : rawChunkCount 103 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 104. -/
theorem rawChunkCount_104 : rawChunkCount 104 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 105. -/
theorem rawChunkCount_105 : rawChunkCount 105 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 106. -/
theorem rawChunkCount_106 : rawChunkCount 106 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 107. -/
theorem rawChunkCount_107 : rawChunkCount 107 = 38 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 108. -/
theorem rawChunkCount_108 : rawChunkCount 108 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 109. -/
theorem rawChunkCount_109 : rawChunkCount 109 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 110. -/
theorem rawChunkCount_110 : rawChunkCount 110 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 111. -/
theorem rawChunkCount_111 : rawChunkCount 111 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 112. -/
theorem rawChunkCount_112 : rawChunkCount 112 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 113. -/
theorem rawChunkCount_113 : rawChunkCount 113 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 114. -/
theorem rawChunkCount_114 : rawChunkCount 114 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 115. -/
theorem rawChunkCount_115 : rawChunkCount 115 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 116. -/
theorem rawChunkCount_116 : rawChunkCount 116 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 117. -/
theorem rawChunkCount_117 : rawChunkCount 117 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 118. -/
theorem rawChunkCount_118 : rawChunkCount 118 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 119. -/
theorem rawChunkCount_119 : rawChunkCount 119 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 120. -/
theorem rawChunkCount_120 : rawChunkCount 120 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 121. -/
theorem rawChunkCount_121 : rawChunkCount 121 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 122. -/
theorem rawChunkCount_122 : rawChunkCount 122 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 123. -/
theorem rawChunkCount_123 : rawChunkCount 123 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 124. -/
theorem rawChunkCount_124 : rawChunkCount 124 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 125. -/
theorem rawChunkCount_125 : rawChunkCount 125 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 126. -/
theorem rawChunkCount_126 : rawChunkCount 126 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 127. -/
theorem rawChunkCount_127 : rawChunkCount 127 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 128. -/
theorem rawChunkCount_128 : rawChunkCount 128 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 129. -/
theorem rawChunkCount_129 : rawChunkCount 129 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 130. -/
theorem rawChunkCount_130 : rawChunkCount 130 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 131. -/
theorem rawChunkCount_131 : rawChunkCount 131 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 132. -/
theorem rawChunkCount_132 : rawChunkCount 132 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 133. -/
theorem rawChunkCount_133 : rawChunkCount 133 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 134. -/
theorem rawChunkCount_134 : rawChunkCount 134 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 135. -/
theorem rawChunkCount_135 : rawChunkCount 135 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 136. -/
theorem rawChunkCount_136 : rawChunkCount 136 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 137. -/
theorem rawChunkCount_137 : rawChunkCount 137 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 138. -/
theorem rawChunkCount_138 : rawChunkCount 138 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 139. -/
theorem rawChunkCount_139 : rawChunkCount 139 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 140. -/
theorem rawChunkCount_140 : rawChunkCount 140 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 141. -/
theorem rawChunkCount_141 : rawChunkCount 141 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 142. -/
theorem rawChunkCount_142 : rawChunkCount 142 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 143. -/
theorem rawChunkCount_143 : rawChunkCount 143 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 144. -/
theorem rawChunkCount_144 : rawChunkCount 144 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 145. -/
theorem rawChunkCount_145 : rawChunkCount 145 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 146. -/
theorem rawChunkCount_146 : rawChunkCount 146 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 147. -/
theorem rawChunkCount_147 : rawChunkCount 147 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 148. -/
theorem rawChunkCount_148 : rawChunkCount 148 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 149. -/
theorem rawChunkCount_149 : rawChunkCount 149 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 150. -/
theorem rawChunkCount_150 : rawChunkCount 150 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 151. -/
theorem rawChunkCount_151 : rawChunkCount 151 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 152. -/
theorem rawChunkCount_152 : rawChunkCount 152 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 153. -/
theorem rawChunkCount_153 : rawChunkCount 153 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 154. -/
theorem rawChunkCount_154 : rawChunkCount 154 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 155. -/
theorem rawChunkCount_155 : rawChunkCount 155 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 156. -/
theorem rawChunkCount_156 : rawChunkCount 156 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 157. -/
theorem rawChunkCount_157 : rawChunkCount 157 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 158. -/
theorem rawChunkCount_158 : rawChunkCount 158 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 159. -/
theorem rawChunkCount_159 : rawChunkCount 159 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 160. -/
theorem rawChunkCount_160 : rawChunkCount 160 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 161. -/
theorem rawChunkCount_161 : rawChunkCount 161 = 38 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 162. -/
theorem rawChunkCount_162 : rawChunkCount 162 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 163. -/
theorem rawChunkCount_163 : rawChunkCount 163 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 164. -/
theorem rawChunkCount_164 : rawChunkCount 164 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 165. -/
theorem rawChunkCount_165 : rawChunkCount 165 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 166. -/
theorem rawChunkCount_166 : rawChunkCount 166 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 167. -/
theorem rawChunkCount_167 : rawChunkCount 167 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 168. -/
theorem rawChunkCount_168 : rawChunkCount 168 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 169. -/
theorem rawChunkCount_169 : rawChunkCount 169 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 170. -/
theorem rawChunkCount_170 : rawChunkCount 170 = 37 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 171. -/
theorem rawChunkCount_171 : rawChunkCount 171 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 172. -/
theorem rawChunkCount_172 : rawChunkCount 172 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 173. -/
theorem rawChunkCount_173 : rawChunkCount 173 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 174. -/
theorem rawChunkCount_174 : rawChunkCount 174 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 175. -/
theorem rawChunkCount_175 : rawChunkCount 175 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 176. -/
theorem rawChunkCount_176 : rawChunkCount 176 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 177. -/
theorem rawChunkCount_177 : rawChunkCount 177 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 178. -/
theorem rawChunkCount_178 : rawChunkCount 178 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 179. -/
theorem rawChunkCount_179 : rawChunkCount 179 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 180. -/
theorem rawChunkCount_180 : rawChunkCount 180 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 181. -/
theorem rawChunkCount_181 : rawChunkCount 181 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 182. -/
theorem rawChunkCount_182 : rawChunkCount 182 = 19 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 183. -/
theorem rawChunkCount_183 : rawChunkCount 183 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 184. -/
theorem rawChunkCount_184 : rawChunkCount 184 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 185. -/
theorem rawChunkCount_185 : rawChunkCount 185 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 186. -/
theorem rawChunkCount_186 : rawChunkCount 186 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 187. -/
theorem rawChunkCount_187 : rawChunkCount 187 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 188. -/
theorem rawChunkCount_188 : rawChunkCount 188 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 189. -/
theorem rawChunkCount_189 : rawChunkCount 189 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 190. -/
theorem rawChunkCount_190 : rawChunkCount 190 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 191. -/
theorem rawChunkCount_191 : rawChunkCount 191 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 192. -/
theorem rawChunkCount_192 : rawChunkCount 192 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 193. -/
theorem rawChunkCount_193 : rawChunkCount 193 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 194. -/
theorem rawChunkCount_194 : rawChunkCount 194 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 195. -/
theorem rawChunkCount_195 : rawChunkCount 195 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 196. -/
theorem rawChunkCount_196 : rawChunkCount 196 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 197. -/
theorem rawChunkCount_197 : rawChunkCount 197 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 198. -/
theorem rawChunkCount_198 : rawChunkCount 198 = 19 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 199. -/
theorem rawChunkCount_199 : rawChunkCount 199 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 200. -/
theorem rawChunkCount_200 : rawChunkCount 200 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 201. -/
theorem rawChunkCount_201 : rawChunkCount 201 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 202. -/
theorem rawChunkCount_202 : rawChunkCount 202 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 203. -/
theorem rawChunkCount_203 : rawChunkCount 203 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 204. -/
theorem rawChunkCount_204 : rawChunkCount 204 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 205. -/
theorem rawChunkCount_205 : rawChunkCount 205 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 206. -/
theorem rawChunkCount_206 : rawChunkCount 206 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 207. -/
theorem rawChunkCount_207 : rawChunkCount 207 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 208. -/
theorem rawChunkCount_208 : rawChunkCount 208 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 209. -/
theorem rawChunkCount_209 : rawChunkCount 209 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 210. -/
theorem rawChunkCount_210 : rawChunkCount 210 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 211. -/
theorem rawChunkCount_211 : rawChunkCount 211 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 212. -/
theorem rawChunkCount_212 : rawChunkCount 212 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 213. -/
theorem rawChunkCount_213 : rawChunkCount 213 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 214. -/
theorem rawChunkCount_214 : rawChunkCount 214 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 215. -/
theorem rawChunkCount_215 : rawChunkCount 215 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 216. -/
theorem rawChunkCount_216 : rawChunkCount 216 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 217. -/
theorem rawChunkCount_217 : rawChunkCount 217 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 218. -/
theorem rawChunkCount_218 : rawChunkCount 218 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 219. -/
theorem rawChunkCount_219 : rawChunkCount 219 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 220. -/
theorem rawChunkCount_220 : rawChunkCount 220 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 221. -/
theorem rawChunkCount_221 : rawChunkCount 221 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 222. -/
theorem rawChunkCount_222 : rawChunkCount 222 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 223. -/
theorem rawChunkCount_223 : rawChunkCount 223 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 224. -/
theorem rawChunkCount_224 : rawChunkCount 224 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 225. -/
theorem rawChunkCount_225 : rawChunkCount 225 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 226. -/
theorem rawChunkCount_226 : rawChunkCount 226 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 227. -/
theorem rawChunkCount_227 : rawChunkCount 227 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 228. -/
theorem rawChunkCount_228 : rawChunkCount 228 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 229. -/
theorem rawChunkCount_229 : rawChunkCount 229 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 230. -/
theorem rawChunkCount_230 : rawChunkCount 230 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 231. -/
theorem rawChunkCount_231 : rawChunkCount 231 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 232. -/
theorem rawChunkCount_232 : rawChunkCount 232 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 233. -/
theorem rawChunkCount_233 : rawChunkCount 233 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 234. -/
theorem rawChunkCount_234 : rawChunkCount 234 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 235. -/
theorem rawChunkCount_235 : rawChunkCount 235 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 236. -/
theorem rawChunkCount_236 : rawChunkCount 236 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 237. -/
theorem rawChunkCount_237 : rawChunkCount 237 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 238. -/
theorem rawChunkCount_238 : rawChunkCount 238 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 239. -/
theorem rawChunkCount_239 : rawChunkCount 239 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 240. -/
theorem rawChunkCount_240 : rawChunkCount 240 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 241. -/
theorem rawChunkCount_241 : rawChunkCount 241 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 242. -/
theorem rawChunkCount_242 : rawChunkCount 242 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 243. -/
theorem rawChunkCount_243 : rawChunkCount 243 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 244. -/
theorem rawChunkCount_244 : rawChunkCount 244 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 245. -/
theorem rawChunkCount_245 : rawChunkCount 245 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 246. -/
theorem rawChunkCount_246 : rawChunkCount 246 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 247. -/
theorem rawChunkCount_247 : rawChunkCount 247 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 248. -/
theorem rawChunkCount_248 : rawChunkCount 248 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 249. -/
theorem rawChunkCount_249 : rawChunkCount 249 = 38 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 250. -/
theorem rawChunkCount_250 : rawChunkCount 250 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 251. -/
theorem rawChunkCount_251 : rawChunkCount 251 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 252. -/
theorem rawChunkCount_252 : rawChunkCount 252 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 253. -/
theorem rawChunkCount_253 : rawChunkCount 253 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 254. -/
theorem rawChunkCount_254 : rawChunkCount 254 = 17 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 255. -/
theorem rawChunkCount_255 : rawChunkCount 255 = 28 := by decide

/-- The raw count is exactly 6885; this is the sum of the 256 small certificates. -/
theorem raw_count_exact : Nat.count Survives16 65536 = 6885 := by
  rw [raw_count_eq_chunks]
  change ([rawChunkCount 0, rawChunkCount 1, rawChunkCount 2, rawChunkCount 3, rawChunkCount 4, rawChunkCount 5, rawChunkCount 6, rawChunkCount 7, rawChunkCount 8, rawChunkCount 9, rawChunkCount 10, rawChunkCount 11, rawChunkCount 12, rawChunkCount 13, rawChunkCount 14, rawChunkCount 15, rawChunkCount 16, rawChunkCount 17, rawChunkCount 18, rawChunkCount 19, rawChunkCount 20, rawChunkCount 21, rawChunkCount 22, rawChunkCount 23, rawChunkCount 24, rawChunkCount 25, rawChunkCount 26, rawChunkCount 27, rawChunkCount 28, rawChunkCount 29, rawChunkCount 30, rawChunkCount 31, rawChunkCount 32, rawChunkCount 33, rawChunkCount 34, rawChunkCount 35, rawChunkCount 36, rawChunkCount 37, rawChunkCount 38, rawChunkCount 39, rawChunkCount 40, rawChunkCount 41, rawChunkCount 42, rawChunkCount 43, rawChunkCount 44, rawChunkCount 45, rawChunkCount 46, rawChunkCount 47, rawChunkCount 48, rawChunkCount 49, rawChunkCount 50, rawChunkCount 51, rawChunkCount 52, rawChunkCount 53, rawChunkCount 54, rawChunkCount 55, rawChunkCount 56, rawChunkCount 57, rawChunkCount 58, rawChunkCount 59, rawChunkCount 60, rawChunkCount 61, rawChunkCount 62, rawChunkCount 63, rawChunkCount 64, rawChunkCount 65, rawChunkCount 66, rawChunkCount 67, rawChunkCount 68, rawChunkCount 69, rawChunkCount 70, rawChunkCount 71, rawChunkCount 72, rawChunkCount 73, rawChunkCount 74, rawChunkCount 75, rawChunkCount 76, rawChunkCount 77, rawChunkCount 78, rawChunkCount 79, rawChunkCount 80, rawChunkCount 81, rawChunkCount 82, rawChunkCount 83, rawChunkCount 84, rawChunkCount 85, rawChunkCount 86, rawChunkCount 87, rawChunkCount 88, rawChunkCount 89, rawChunkCount 90, rawChunkCount 91, rawChunkCount 92, rawChunkCount 93, rawChunkCount 94, rawChunkCount 95, rawChunkCount 96, rawChunkCount 97, rawChunkCount 98, rawChunkCount 99, rawChunkCount 100, rawChunkCount 101, rawChunkCount 102, rawChunkCount 103, rawChunkCount 104, rawChunkCount 105, rawChunkCount 106, rawChunkCount 107, rawChunkCount 108, rawChunkCount 109, rawChunkCount 110, rawChunkCount 111, rawChunkCount 112, rawChunkCount 113, rawChunkCount 114, rawChunkCount 115, rawChunkCount 116, rawChunkCount 117, rawChunkCount 118, rawChunkCount 119, rawChunkCount 120, rawChunkCount 121, rawChunkCount 122, rawChunkCount 123, rawChunkCount 124, rawChunkCount 125, rawChunkCount 126, rawChunkCount 127, rawChunkCount 128, rawChunkCount 129, rawChunkCount 130, rawChunkCount 131, rawChunkCount 132, rawChunkCount 133, rawChunkCount 134, rawChunkCount 135, rawChunkCount 136, rawChunkCount 137, rawChunkCount 138, rawChunkCount 139, rawChunkCount 140, rawChunkCount 141, rawChunkCount 142, rawChunkCount 143, rawChunkCount 144, rawChunkCount 145, rawChunkCount 146, rawChunkCount 147, rawChunkCount 148, rawChunkCount 149, rawChunkCount 150, rawChunkCount 151, rawChunkCount 152, rawChunkCount 153, rawChunkCount 154, rawChunkCount 155, rawChunkCount 156, rawChunkCount 157, rawChunkCount 158, rawChunkCount 159, rawChunkCount 160, rawChunkCount 161, rawChunkCount 162, rawChunkCount 163, rawChunkCount 164, rawChunkCount 165, rawChunkCount 166, rawChunkCount 167, rawChunkCount 168, rawChunkCount 169, rawChunkCount 170, rawChunkCount 171, rawChunkCount 172, rawChunkCount 173, rawChunkCount 174, rawChunkCount 175, rawChunkCount 176, rawChunkCount 177, rawChunkCount 178, rawChunkCount 179, rawChunkCount 180, rawChunkCount 181, rawChunkCount 182, rawChunkCount 183, rawChunkCount 184, rawChunkCount 185, rawChunkCount 186, rawChunkCount 187, rawChunkCount 188, rawChunkCount 189, rawChunkCount 190, rawChunkCount 191, rawChunkCount 192, rawChunkCount 193, rawChunkCount 194, rawChunkCount 195, rawChunkCount 196, rawChunkCount 197, rawChunkCount 198, rawChunkCount 199, rawChunkCount 200, rawChunkCount 201, rawChunkCount 202, rawChunkCount 203, rawChunkCount 204, rawChunkCount 205, rawChunkCount 206, rawChunkCount 207, rawChunkCount 208, rawChunkCount 209, rawChunkCount 210, rawChunkCount 211, rawChunkCount 212, rawChunkCount 213, rawChunkCount 214, rawChunkCount 215, rawChunkCount 216, rawChunkCount 217, rawChunkCount 218, rawChunkCount 219, rawChunkCount 220, rawChunkCount 221, rawChunkCount 222, rawChunkCount 223, rawChunkCount 224, rawChunkCount 225, rawChunkCount 226, rawChunkCount 227, rawChunkCount 228, rawChunkCount 229, rawChunkCount 230, rawChunkCount 231, rawChunkCount 232, rawChunkCount 233, rawChunkCount 234, rawChunkCount 235, rawChunkCount 236, rawChunkCount 237, rawChunkCount 238, rawChunkCount 239, rawChunkCount 240, rawChunkCount 241, rawChunkCount 242, rawChunkCount 243, rawChunkCount 244, rawChunkCount 245, rawChunkCount 246, rawChunkCount 247, rawChunkCount 248, rawChunkCount 249, rawChunkCount 250, rawChunkCount 251, rawChunkCount 252, rawChunkCount 253, rawChunkCount 254, rawChunkCount 255]).sum = 6885
  rw [rawChunkCount_0, rawChunkCount_1, rawChunkCount_2, rawChunkCount_3, rawChunkCount_4, rawChunkCount_5, rawChunkCount_6, rawChunkCount_7, rawChunkCount_8, rawChunkCount_9, rawChunkCount_10, rawChunkCount_11, rawChunkCount_12, rawChunkCount_13, rawChunkCount_14, rawChunkCount_15, rawChunkCount_16, rawChunkCount_17, rawChunkCount_18, rawChunkCount_19, rawChunkCount_20, rawChunkCount_21, rawChunkCount_22, rawChunkCount_23, rawChunkCount_24, rawChunkCount_25, rawChunkCount_26, rawChunkCount_27, rawChunkCount_28, rawChunkCount_29, rawChunkCount_30, rawChunkCount_31, rawChunkCount_32, rawChunkCount_33, rawChunkCount_34, rawChunkCount_35, rawChunkCount_36, rawChunkCount_37, rawChunkCount_38, rawChunkCount_39, rawChunkCount_40, rawChunkCount_41, rawChunkCount_42, rawChunkCount_43, rawChunkCount_44, rawChunkCount_45, rawChunkCount_46, rawChunkCount_47, rawChunkCount_48, rawChunkCount_49, rawChunkCount_50, rawChunkCount_51, rawChunkCount_52, rawChunkCount_53, rawChunkCount_54, rawChunkCount_55, rawChunkCount_56, rawChunkCount_57, rawChunkCount_58, rawChunkCount_59, rawChunkCount_60, rawChunkCount_61, rawChunkCount_62, rawChunkCount_63, rawChunkCount_64, rawChunkCount_65, rawChunkCount_66, rawChunkCount_67, rawChunkCount_68, rawChunkCount_69, rawChunkCount_70, rawChunkCount_71, rawChunkCount_72, rawChunkCount_73, rawChunkCount_74, rawChunkCount_75, rawChunkCount_76, rawChunkCount_77, rawChunkCount_78, rawChunkCount_79, rawChunkCount_80, rawChunkCount_81, rawChunkCount_82, rawChunkCount_83, rawChunkCount_84, rawChunkCount_85, rawChunkCount_86, rawChunkCount_87, rawChunkCount_88, rawChunkCount_89, rawChunkCount_90, rawChunkCount_91, rawChunkCount_92, rawChunkCount_93, rawChunkCount_94, rawChunkCount_95, rawChunkCount_96, rawChunkCount_97, rawChunkCount_98, rawChunkCount_99, rawChunkCount_100, rawChunkCount_101, rawChunkCount_102, rawChunkCount_103, rawChunkCount_104, rawChunkCount_105, rawChunkCount_106, rawChunkCount_107, rawChunkCount_108, rawChunkCount_109, rawChunkCount_110, rawChunkCount_111, rawChunkCount_112, rawChunkCount_113, rawChunkCount_114, rawChunkCount_115, rawChunkCount_116, rawChunkCount_117, rawChunkCount_118, rawChunkCount_119, rawChunkCount_120, rawChunkCount_121, rawChunkCount_122, rawChunkCount_123, rawChunkCount_124, rawChunkCount_125, rawChunkCount_126, rawChunkCount_127, rawChunkCount_128, rawChunkCount_129, rawChunkCount_130, rawChunkCount_131, rawChunkCount_132, rawChunkCount_133, rawChunkCount_134, rawChunkCount_135, rawChunkCount_136, rawChunkCount_137, rawChunkCount_138, rawChunkCount_139, rawChunkCount_140, rawChunkCount_141, rawChunkCount_142, rawChunkCount_143, rawChunkCount_144, rawChunkCount_145, rawChunkCount_146, rawChunkCount_147, rawChunkCount_148, rawChunkCount_149, rawChunkCount_150, rawChunkCount_151, rawChunkCount_152, rawChunkCount_153, rawChunkCount_154, rawChunkCount_155, rawChunkCount_156, rawChunkCount_157, rawChunkCount_158, rawChunkCount_159, rawChunkCount_160, rawChunkCount_161, rawChunkCount_162, rawChunkCount_163, rawChunkCount_164, rawChunkCount_165, rawChunkCount_166, rawChunkCount_167, rawChunkCount_168, rawChunkCount_169, rawChunkCount_170, rawChunkCount_171, rawChunkCount_172, rawChunkCount_173, rawChunkCount_174, rawChunkCount_175, rawChunkCount_176, rawChunkCount_177, rawChunkCount_178, rawChunkCount_179, rawChunkCount_180, rawChunkCount_181, rawChunkCount_182, rawChunkCount_183, rawChunkCount_184, rawChunkCount_185, rawChunkCount_186, rawChunkCount_187, rawChunkCount_188, rawChunkCount_189, rawChunkCount_190, rawChunkCount_191, rawChunkCount_192, rawChunkCount_193, rawChunkCount_194, rawChunkCount_195, rawChunkCount_196, rawChunkCount_197, rawChunkCount_198, rawChunkCount_199, rawChunkCount_200, rawChunkCount_201, rawChunkCount_202, rawChunkCount_203, rawChunkCount_204, rawChunkCount_205, rawChunkCount_206, rawChunkCount_207, rawChunkCount_208, rawChunkCount_209, rawChunkCount_210, rawChunkCount_211, rawChunkCount_212, rawChunkCount_213, rawChunkCount_214, rawChunkCount_215, rawChunkCount_216, rawChunkCount_217, rawChunkCount_218, rawChunkCount_219, rawChunkCount_220, rawChunkCount_221, rawChunkCount_222, rawChunkCount_223, rawChunkCount_224, rawChunkCount_225, rawChunkCount_226, rawChunkCount_227, rawChunkCount_228, rawChunkCount_229, rawChunkCount_230, rawChunkCount_231, rawChunkCount_232, rawChunkCount_233, rawChunkCount_234, rawChunkCount_235, rawChunkCount_236, rawChunkCount_237, rawChunkCount_238, rawChunkCount_239, rawChunkCount_240, rawChunkCount_241, rawChunkCount_242, rawChunkCount_243, rawChunkCount_244, rawChunkCount_245, rawChunkCount_246, rawChunkCount_247, rawChunkCount_248, rawChunkCount_249, rawChunkCount_250, rawChunkCount_251, rawChunkCount_252, rawChunkCount_253, rawChunkCount_254, rawChunkCount_255]
  decide

/-- The same count as the cardinality of the filtered finite residue set. -/
theorem N16_card :
    {x ∈ Finset.range 65536 | Survives16 x}.card = 6885 := by
  rw [← Nat.count_eq_card_filter_range, raw_count_exact]

/-- The requested raw 9% inequality is false, by an integer cross-multiplication. -/
theorem raw_not_below_nine_percent :
    ¬ 100 * Nat.count Survives16 65536 < 9 * 65536 := by
  rw [raw_count_exact]
  decide

/-- Explicit numerical form of the raw density counterexample. -/
theorem raw_density_counterexample :
    100 * 6885 = 688500 ∧ 9 * 65536 = 589824 ∧ 589824 < 688500 := by decide

/-- Exact count in one of the 37 surviving parent fibers. -/
def parentFiberCount (r : ℕ) : ℕ :=
  Nat.count (fun q => Survives16 (256 * q + r)) 256

/-- Number represented by the 37-fiber survivor-tree computation. -/
def TreeN16 : ℕ := (parentResidues.map parentFiberCount).sum
/-- Parent fiber 27: exact count over q < 256. -/
theorem parentFiberCount_27 : parentFiberCount 27 = 163 := by decide
/-- Parent fiber 31: exact count over q < 256. -/
theorem parentFiberCount_31 : parentFiberCount 31 = 93 := by decide
/-- Parent fiber 41: exact count over q < 256. -/
theorem parentFiberCount_41 : parentFiberCount 41 = 93 := by decide
/-- Parent fiber 47: exact count over q < 256. -/
theorem parentFiberCount_47 : parentFiberCount 47 = 93 := by decide
/-- Parent fiber 54: exact count over q < 256. -/
theorem parentFiberCount_54 : parentFiberCount 54 = 93 := by decide
/-- Parent fiber 55: exact count over q < 256. -/
theorem parentFiberCount_55 : parentFiberCount 55 = 93 := by decide
/-- Parent fiber 62: exact count over q < 256. -/
theorem parentFiberCount_62 : parentFiberCount 62 = 93 := by decide
/-- Parent fiber 63: exact count over q < 256. -/
theorem parentFiberCount_63 : parentFiberCount 63 = 93 := by decide
/-- Parent fiber 71: exact count over q < 256. -/
theorem parentFiberCount_71 : parentFiberCount 71 = 93 := by decide
/-- Parent fiber 82: exact count over q < 256. -/
theorem parentFiberCount_82 : parentFiberCount 82 = 93 := by decide
/-- Parent fiber 83: exact count over q < 256. -/
theorem parentFiberCount_83 : parentFiberCount 83 = 93 := by decide
/-- Parent fiber 91: exact count over q < 256. -/
theorem parentFiberCount_91 : parentFiberCount 91 = 93 := by decide
/-- Parent fiber 103: exact count over q < 256. -/
theorem parentFiberCount_103 : parentFiberCount 103 = 163 := by decide
/-- Parent fiber 111: exact count over q < 256. -/
theorem parentFiberCount_111 : parentFiberCount 111 = 93 := by decide
/-- Parent fiber 121: exact count over q < 256. -/
theorem parentFiberCount_121 : parentFiberCount 121 = 93 := by decide
/-- Parent fiber 126: exact count over q < 256. -/
theorem parentFiberCount_126 : parentFiberCount 126 = 93 := by decide
/-- Parent fiber 127: exact count over q < 256. -/
theorem parentFiberCount_127 : parentFiberCount 127 = 163 := by decide
/-- Parent fiber 137: exact count over q < 256. -/
theorem parentFiberCount_137 : parentFiberCount 137 = 93 := by decide
/-- Parent fiber 155: exact count over q < 256. -/
theorem parentFiberCount_155 : parentFiberCount 155 = 93 := by decide
/-- Parent fiber 159: exact count over q < 256. -/
theorem parentFiberCount_159 : parentFiberCount 159 = 163 := by decide
/-- Parent fiber 167: exact count over q < 256. -/
theorem parentFiberCount_167 : parentFiberCount 167 = 93 := by decide
/-- Parent fiber 169: exact count over q < 256. -/
theorem parentFiberCount_169 : parentFiberCount 169 = 163 := by decide
/-- Parent fiber 191: exact count over q < 256. -/
theorem parentFiberCount_191 : parentFiberCount 191 = 163 := by decide
/-- Parent fiber 206: exact count over q < 256. -/
theorem parentFiberCount_206 : parentFiberCount 206 = 93 := by decide
/-- Parent fiber 207: exact count over q < 256. -/
theorem parentFiberCount_207 : parentFiberCount 207 = 93 := by decide
/-- Parent fiber 222: exact count over q < 256. -/
theorem parentFiberCount_222 : parentFiberCount 222 = 93 := by decide
/-- Parent fiber 223: exact count over q < 256. -/
theorem parentFiberCount_223 : parentFiberCount 223 = 93 := by decide
/-- Parent fiber 225: exact count over q < 256. -/
theorem parentFiberCount_225 : parentFiberCount 225 = 93 := by decide
/-- Parent fiber 231: exact count over q < 256. -/
theorem parentFiberCount_231 : parentFiberCount 231 = 93 := by decide
/-- Parent fiber 233: exact count over q < 256. -/
theorem parentFiberCount_233 : parentFiberCount 233 = 93 := by decide
/-- Parent fiber 235: exact count over q < 256. -/
theorem parentFiberCount_235 : parentFiberCount 235 = 93 := by decide
/-- Parent fiber 239: exact count over q < 256. -/
theorem parentFiberCount_239 : parentFiberCount 239 = 163 := by decide
/-- Parent fiber 251: exact count over q < 256. -/
theorem parentFiberCount_251 : parentFiberCount 251 = 93 := by decide
/-- Parent fiber 252: exact count over q < 256. -/
theorem parentFiberCount_252 : parentFiberCount 252 = 93 := by decide
/-- Parent fiber 253: exact count over q < 256. -/
theorem parentFiberCount_253 : parentFiberCount 253 = 93 := by decide
/-- Parent fiber 254: exact count over q < 256. -/
theorem parentFiberCount_254 : parentFiberCount 254 = 163 := by decide
/-- Parent fiber 255: exact count over q < 256. -/
theorem parentFiberCount_255 : parentFiberCount 255 = 219 := by decide

/-- The corrected 37-fiber tree has exactly 4127 classes. -/
theorem treeN16_exact : TreeN16 = 4127 := by
  unfold TreeN16
  rw [show parentResidues = [27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111, 121, 126, 127, 137, 155, 159, 167, 169, 191, 206, 207, 222, 223, 225, 231, 233, 235, 239, 251, 252, 253, 254, 255] by rfl]
  change ([parentFiberCount 27, parentFiberCount 31, parentFiberCount 41, parentFiberCount 47, parentFiberCount 54, parentFiberCount 55, parentFiberCount 62, parentFiberCount 63, parentFiberCount 71, parentFiberCount 82, parentFiberCount 83, parentFiberCount 91, parentFiberCount 103, parentFiberCount 111, parentFiberCount 121, parentFiberCount 126, parentFiberCount 127, parentFiberCount 137, parentFiberCount 155, parentFiberCount 159, parentFiberCount 167, parentFiberCount 169, parentFiberCount 191, parentFiberCount 206, parentFiberCount 207, parentFiberCount 222, parentFiberCount 223, parentFiberCount 225, parentFiberCount 231, parentFiberCount 233, parentFiberCount 235, parentFiberCount 239, parentFiberCount 251, parentFiberCount 252, parentFiberCount 253, parentFiberCount 254, parentFiberCount 255]).sum = 4127
  rw [parentFiberCount_27, parentFiberCount_31, parentFiberCount_41, parentFiberCount_47, parentFiberCount_54, parentFiberCount_55, parentFiberCount_62, parentFiberCount_63, parentFiberCount_71, parentFiberCount_82, parentFiberCount_83, parentFiberCount_91, parentFiberCount_103, parentFiberCount_111, parentFiberCount_121, parentFiberCount_126, parentFiberCount_127, parentFiberCount_137, parentFiberCount_155, parentFiberCount_159, parentFiberCount_167, parentFiberCount_169, parentFiberCount_191, parentFiberCount_206, parentFiberCount_207, parentFiberCount_222, parentFiberCount_223, parentFiberCount_225, parentFiberCount_231, parentFiberCount_233, parentFiberCount_235, parentFiberCount_239, parentFiberCount_251, parentFiberCount_252, parentFiberCount_253, parentFiberCount_254, parentFiberCount_255]
  decide

/-- Unlike the raw assertion, the corrected tree density is below 9%. -/
theorem treeN16_below_nine_percent : 100 * TreeN16 < 9 * 65536 := by
  rw [treeN16_exact]
  decide

/-- The 2758 raw survivors outside the tree explain the difference of counts. -/
theorem raw_tree_count_difference : 6885 - 4127 = 2758 := by decide
-- END GENERATED CERTIFICATES

theorem count_eq_sum_mod_fibers (p : ℕ → Prop) [DecidablePred p]
    (a b : ℕ) (hb : 0 < b) :
    Nat.count p (a * b) =
      ∑ r ∈ Finset.range b, Nat.count (fun q => p (b * q + r)) a := by
  rw [Nat.count_eq_card_filter_range]
  have hmaps : Set.MapsTo (fun x => x % b)
      (↑{x ∈ Finset.range (a * b) | p x} : Set ℕ) (↑(Finset.range b) : Set ℕ) := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
    exact Nat.mod_lt x hb
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.count_eq_card_filter_range]
  simp only [Finset.mem_range] at hr
  apply Finset.card_bij (fun x _ => x / b)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with ⟨⟨hxab, hpx⟩, hxr⟩
    have hxba : x < b * a := by simpa [Nat.mul_comm] using hxab
    refine ⟨Nat.div_lt_of_lt_mul hxba, ?_⟩
    rw [← hxr, Nat.div_add_mod]
    exact hpx
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have hmod : x % b = y % b := hx.2.trans hy.2.symm
    calc
      x = b * (x / b) + x % b := (Nat.div_add_mod x b).symm
      _ = b * (y / b) + y % b := by rw [hxy, hmod]
      _ = y := Nat.div_add_mod y b
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨hqa, hpq⟩
    have hqa' : q + 1 ≤ a := hqa
    have hmul := Nat.mul_le_mul_left b hqa'
    have hxbound : b * q + r < a * b := by
      calc
        b * q + r < b * q + b := Nat.add_lt_add_left hr _
        _ = b * (q + 1) := by ring
        _ ≤ b * a := hmul
        _ = a * b := Nat.mul_comm _ _
    refine ⟨b * q + r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨hxbound, hpq⟩, ?_⟩
      simp [Nat.mod_eq_of_lt hr]
    · simp [Nat.mul_add_div hb, Nat.div_eq_of_lt hr]

/-- The list-defined tree count is also a sum over the surviving-parent finite set. -/
theorem treeN16_eq_finset_parent : TreeN16 =
    ∑ r ∈ {r ∈ Finset.range 256 | Survives8 r}, parentFiberCount r := by
  unfold TreeN16
  rw [← List.sum_toFinset parentFiberCount (show parentResidues.Nodup by decide)]
  rw [← parent_filter_eq, List.toFinset_filter, List.toFinset_range]
  simp only [decide_eq_true_eq]

/-- A corrected tree fiber outside the surviving parents is empty. -/
theorem treeFiber_eq_zero_of_not_parent {r : ℕ} (hr : r < 256)
    (hp : ¬ Survives8 r) :
    Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 = 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq ht
  apply hp
  have hparent := ht.1
  simpa [TreeSurvives16, Nat.mod_eq_of_lt hr] using hparent

/-- On a surviving parent, the raw and corrected fiber counts agree. -/
theorem treeFiber_eq_parentFiberCount {r : ℕ} (hr : r < 256)
    (hp : Survives8 r) :
    Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 = parentFiberCount r := by
  unfold parentFiberCount
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro q hq
  simp [TreeSurvives16, Nat.mod_eq_of_lt hr, hp]

/-- The corrected predicate over all 65536 residues is exactly the 37-fiber count. -/
theorem tree_count_eq_treeN16 : Nat.count TreeSurvives16 65536 = TreeN16 := by
  calc
    Nat.count TreeSurvives16 65536 =
        ∑ r ∈ Finset.range 256,
          Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 := by
      rw [show 65536 = 256 * 256 by decide]
      exact count_eq_sum_mod_fibers TreeSurvives16 256 256 (by decide)
    _ = ∑ r ∈ {r ∈ Finset.range 256 | Survives8 r},
          Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r hr hnot
      simp only [Finset.mem_filter] at hnot
      exact treeFiber_eq_zero_of_not_parent (Finset.mem_range.mp hr) (fun hp => hnot ⟨hr, hp⟩)
    _ = ∑ r ∈ {r ∈ Finset.range 256 | Survives8 r}, parentFiberCount r := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact treeFiber_eq_parentFiberCount hr.1 hr.2
    _ = TreeN16 := treeN16_eq_finset_parent.symm

/-- Exact finite-set cardinality for the corrected survivor tree. -/
theorem treeN16_card :
    {x ∈ Finset.range 65536 | TreeSurvives16 x}.card = 4127 := by
  rw [← Nat.count_eq_card_filter_range, tree_count_eq_treeN16, treeN16_exact]

/-- The raw and corrected finite counts differ by exactly 2758 classes. -/
theorem raw_count_sub_tree_count :
    Nat.count Survives16 65536 - Nat.count TreeSurvives16 65536 = 2758 := by
  rw [raw_count_exact, tree_count_eq_treeN16, treeN16_exact]

end CollatzSurvivorTree16.Kernel
