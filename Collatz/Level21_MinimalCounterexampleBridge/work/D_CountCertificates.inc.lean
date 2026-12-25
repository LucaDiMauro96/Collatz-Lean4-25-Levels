/-! Realized-word certificates, transferred from the natural computations. -/

namespace CollatzMinimalBridge

/-- Exact realized-word counts at depth 1. -/
theorem gaussRebelWordCount_1_1 :
    gaussRebelWordCount 1 1 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_1

/-- Exact realized-word counts at depth 2. -/
theorem gaussRebelWordCount_1_2 :
    gaussRebelWordCount 1 2 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_2
theorem gaussRebelWordCount_2_2 :
    gaussRebelWordCount 2 2 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_2

/-- Exact realized-word counts at depth 3. -/
theorem gaussRebelWordCount_1_3 :
    gaussRebelWordCount 1 3 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_3
theorem gaussRebelWordCount_2_3 :
    gaussRebelWordCount 2 3 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_3
theorem gaussRebelWordCount_3_3 :
    gaussRebelWordCount 3 3 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_3

/-- Exact realized-word counts at depth 4. -/
theorem gaussRebelWordCount_1_4 :
    gaussRebelWordCount 1 4 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_4
theorem gaussRebelWordCount_2_4 :
    gaussRebelWordCount 2 4 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_4
theorem gaussRebelWordCount_3_4 :
    gaussRebelWordCount 3 4 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_4
theorem gaussRebelWordCount_4_4 :
    gaussRebelWordCount 4 4 = 4 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_4

/-- Exact realized-word counts at depth 5. -/
theorem gaussRebelWordCount_1_5 :
    gaussRebelWordCount 1 5 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_5
theorem gaussRebelWordCount_2_5 :
    gaussRebelWordCount 2 5 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_5
theorem gaussRebelWordCount_3_5 :
    gaussRebelWordCount 3 5 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_5
theorem gaussRebelWordCount_4_5 :
    gaussRebelWordCount 4 5 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_5
theorem gaussRebelWordCount_5_5 :
    gaussRebelWordCount 5 5 = 3 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_5

/-- Exact realized-word counts at depth 6. -/
theorem gaussRebelWordCount_1_6 :
    gaussRebelWordCount 1 6 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_6
theorem gaussRebelWordCount_2_6 :
    gaussRebelWordCount 2 6 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_6
theorem gaussRebelWordCount_3_6 :
    gaussRebelWordCount 3 6 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_6
theorem gaussRebelWordCount_4_6 :
    gaussRebelWordCount 4 6 = 3 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_6
theorem gaussRebelWordCount_5_6 :
    gaussRebelWordCount 5 6 = 5 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_6
theorem gaussRebelWordCount_6_6 :
    gaussRebelWordCount 6 6 = 13 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_6

/-- Exact realized-word counts at depth 7. -/
theorem gaussRebelWordCount_1_7 :
    gaussRebelWordCount 1 7 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_7
theorem gaussRebelWordCount_2_7 :
    gaussRebelWordCount 2 7 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_7
theorem gaussRebelWordCount_3_7 :
    gaussRebelWordCount 3 7 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_7
theorem gaussRebelWordCount_4_7 :
    gaussRebelWordCount 4 7 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_7
theorem gaussRebelWordCount_5_7 :
    gaussRebelWordCount 5 7 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_7
theorem gaussRebelWordCount_6_7 :
    gaussRebelWordCount 6 7 = 7 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_7
theorem gaussRebelWordCount_7_7 :
    gaussRebelWordCount 7 7 = 19 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_7

/-- Exact realized-word counts at depth 8. -/
theorem gaussRebelWordCount_1_8 :
    gaussRebelWordCount 1 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_8
theorem gaussRebelWordCount_2_8 :
    gaussRebelWordCount 2 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_8
theorem gaussRebelWordCount_3_8 :
    gaussRebelWordCount 3 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_8
theorem gaussRebelWordCount_4_8 :
    gaussRebelWordCount 4 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_8
theorem gaussRebelWordCount_5_8 :
    gaussRebelWordCount 5 8 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_8
theorem gaussRebelWordCount_6_8 :
    gaussRebelWordCount 6 8 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_8
theorem gaussRebelWordCount_7_8 :
    gaussRebelWordCount 7 8 = 9 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_8
theorem gaussRebelWordCount_8_8 :
    gaussRebelWordCount 8 8 = 20 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_8

/-- Exact realized-word counts at depth 9. -/
theorem gaussRebelWordCount_1_9 :
    gaussRebelWordCount 1 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_9
theorem gaussRebelWordCount_2_9 :
    gaussRebelWordCount 2 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_9
theorem gaussRebelWordCount_3_9 :
    gaussRebelWordCount 3 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_9
theorem gaussRebelWordCount_4_9 :
    gaussRebelWordCount 4 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_9
theorem gaussRebelWordCount_5_9 :
    gaussRebelWordCount 5 9 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_9
theorem gaussRebelWordCount_6_9 :
    gaussRebelWordCount 6 9 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_9
theorem gaussRebelWordCount_7_9 :
    gaussRebelWordCount 7 9 = 19 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_9
theorem gaussRebelWordCount_8_9 :
    gaussRebelWordCount 8 9 = 34 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_9
theorem gaussRebelWordCount_9_9 :
    gaussRebelWordCount 9 9 = 69 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_9

/-- Exact realized-word counts at depth 10. -/
theorem gaussRebelWordCount_1_10 :
    gaussRebelWordCount 1 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_10
theorem gaussRebelWordCount_2_10 :
    gaussRebelWordCount 2 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_10
theorem gaussRebelWordCount_3_10 :
    gaussRebelWordCount 3 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_10
theorem gaussRebelWordCount_4_10 :
    gaussRebelWordCount 4 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_10
theorem gaussRebelWordCount_5_10 :
    gaussRebelWordCount 5 10 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_10
theorem gaussRebelWordCount_6_10 :
    gaussRebelWordCount 6 10 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_10
theorem gaussRebelWordCount_7_10 :
    gaussRebelWordCount 7 10 = 15 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_10
theorem gaussRebelWordCount_8_10 :
    gaussRebelWordCount 8 10 = 22 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_10
theorem gaussRebelWordCount_9_10 :
    gaussRebelWordCount 9 10 = 45 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_10
theorem gaussRebelWordCount_10_10 :
    gaussRebelWordCount 10 10 = 86 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_10_10

/-- Exact realized-word counts at depth 11. -/
theorem gaussRebelWordCount_1_11 :
    gaussRebelWordCount 1 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_11
theorem gaussRebelWordCount_2_11 :
    gaussRebelWordCount 2 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_11
theorem gaussRebelWordCount_3_11 :
    gaussRebelWordCount 3 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_11
theorem gaussRebelWordCount_4_11 :
    gaussRebelWordCount 4 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_11
theorem gaussRebelWordCount_5_11 :
    gaussRebelWordCount 5 11 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_11
theorem gaussRebelWordCount_6_11 :
    gaussRebelWordCount 6 11 = 7 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_11
theorem gaussRebelWordCount_7_11 :
    gaussRebelWordCount 7 11 = 20 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_11
theorem gaussRebelWordCount_8_11 :
    gaussRebelWordCount 8 11 = 46 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_11
theorem gaussRebelWordCount_9_11 :
    gaussRebelWordCount 9 11 = 71 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_11
theorem gaussRebelWordCount_10_11 :
    gaussRebelWordCount 10 11 = 139 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_10_11
theorem gaussRebelWordCount_11_11 :
    gaussRebelWordCount 11 11 = 277 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_11_11

/-- Exact realized-word counts at depth 12. -/
theorem gaussRebelWordCount_1_12 :
    gaussRebelWordCount 1 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_12
theorem gaussRebelWordCount_2_12 :
    gaussRebelWordCount 2 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_12
theorem gaussRebelWordCount_3_12 :
    gaussRebelWordCount 3 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_12
theorem gaussRebelWordCount_4_12 :
    gaussRebelWordCount 4 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_12
theorem gaussRebelWordCount_5_12 :
    gaussRebelWordCount 5 12 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_12
theorem gaussRebelWordCount_6_12 :
    gaussRebelWordCount 6 12 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_12
theorem gaussRebelWordCount_7_12 :
    gaussRebelWordCount 7 12 = 19 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_12
theorem gaussRebelWordCount_8_12 :
    gaussRebelWordCount 8 12 = 32 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_12
theorem gaussRebelWordCount_9_12 :
    gaussRebelWordCount 9 12 = 51 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_12
theorem gaussRebelWordCount_10_12 :
    gaussRebelWordCount 10 12 = 98 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_10_12
theorem gaussRebelWordCount_11_12 :
    gaussRebelWordCount 11 12 = 199 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_11_12
theorem gaussRebelWordCount_12_12 :
    gaussRebelWordCount 12 12 = 387 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_12_12

/-- The zero shell is empty, including at depth zero. -/
theorem gaussRebelWordCount_edge_L0_k0 : gaussRebelWordCount 0 0 = 0 := by decide

/-- At depth zero the only word is empty and has Gauss residue zero. -/
theorem gaussRebelWordCount_edge_L1_k0 : gaussRebelWordCount 1 0 = 0 := by decide

end CollatzMinimalBridge
