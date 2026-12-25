/-! Ordinary-decide natural certificates; insert after D_GaussWordEquivalence. -/

namespace CollatzMinimalBridge

/-- Exact natural shell counts at depth 1. -/
theorem gaussRebelWordNatCount_1_1 :
    gaussRebelWordNatCount 1 1 = 1 := by decide

/-- Exact natural shell counts at depth 2. -/
theorem gaussRebelWordNatCount_1_2 :
    gaussRebelWordNatCount 1 2 = 0 := by decide
theorem gaussRebelWordNatCount_2_2 :
    gaussRebelWordNatCount 2 2 = 1 := by decide

/-- Exact natural shell counts at depth 3. -/
theorem gaussRebelWordNatCount_1_3 :
    gaussRebelWordNatCount 1 3 = 1 := by decide
theorem gaussRebelWordNatCount_2_3 :
    gaussRebelWordNatCount 2 3 = 1 := by decide
theorem gaussRebelWordNatCount_3_3 :
    gaussRebelWordNatCount 3 3 = 2 := by decide

/-- Exact natural shell counts at depth 4. -/
theorem gaussRebelWordNatCount_1_4 :
    gaussRebelWordNatCount 1 4 = 0 := by decide
theorem gaussRebelWordNatCount_2_4 :
    gaussRebelWordNatCount 2 4 = 0 := by decide
theorem gaussRebelWordNatCount_3_4 :
    gaussRebelWordNatCount 3 4 = 1 := by decide
theorem gaussRebelWordNatCount_4_4 :
    gaussRebelWordNatCount 4 4 = 4 := by decide

/-- Exact natural shell counts at depth 5. -/
theorem gaussRebelWordNatCount_1_5 :
    gaussRebelWordNatCount 1 5 = 0 := by decide
theorem gaussRebelWordNatCount_2_5 :
    gaussRebelWordNatCount 2 5 = 0 := by decide
theorem gaussRebelWordNatCount_3_5 :
    gaussRebelWordNatCount 3 5 = 1 := by decide
theorem gaussRebelWordNatCount_4_5 :
    gaussRebelWordNatCount 4 5 = 2 := by decide
theorem gaussRebelWordNatCount_5_5 :
    gaussRebelWordNatCount 5 5 = 3 := by decide

/-- Exact natural shell counts at depth 6. -/
theorem gaussRebelWordNatCount_1_6 :
    gaussRebelWordNatCount 1 6 = 0 := by decide
theorem gaussRebelWordNatCount_2_6 :
    gaussRebelWordNatCount 2 6 = 0 := by decide
theorem gaussRebelWordNatCount_3_6 :
    gaussRebelWordNatCount 3 6 = 1 := by decide
theorem gaussRebelWordNatCount_4_6 :
    gaussRebelWordNatCount 4 6 = 3 := by decide
theorem gaussRebelWordNatCount_5_6 :
    gaussRebelWordNatCount 5 6 = 5 := by decide
theorem gaussRebelWordNatCount_6_6 :
    gaussRebelWordNatCount 6 6 = 13 := by decide

/-- Exact natural shell counts at depth 7. -/
theorem gaussRebelWordNatCount_1_7 :
    gaussRebelWordNatCount 1 7 = 0 := by decide
theorem gaussRebelWordNatCount_2_7 :
    gaussRebelWordNatCount 2 7 = 0 := by decide
theorem gaussRebelWordNatCount_3_7 :
    gaussRebelWordNatCount 3 7 = 0 := by decide
theorem gaussRebelWordNatCount_4_7 :
    gaussRebelWordNatCount 4 7 = 1 := by decide
theorem gaussRebelWordNatCount_5_7 :
    gaussRebelWordNatCount 5 7 = 2 := by decide
theorem gaussRebelWordNatCount_6_7 :
    gaussRebelWordNatCount 6 7 = 7 := by decide
theorem gaussRebelWordNatCount_7_7 :
    gaussRebelWordNatCount 7 7 = 19 := by decide

/-- Exact natural shell counts at depth 8. -/
theorem gaussRebelWordNatCount_1_8 :
    gaussRebelWordNatCount 1 8 = 0 := by decide
theorem gaussRebelWordNatCount_2_8 :
    gaussRebelWordNatCount 2 8 = 0 := by decide
theorem gaussRebelWordNatCount_3_8 :
    gaussRebelWordNatCount 3 8 = 0 := by decide
theorem gaussRebelWordNatCount_4_8 :
    gaussRebelWordNatCount 4 8 = 0 := by decide
theorem gaussRebelWordNatCount_5_8 :
    gaussRebelWordNatCount 5 8 = 2 := by decide
theorem gaussRebelWordNatCount_6_8 :
    gaussRebelWordNatCount 6 8 = 6 := by decide
theorem gaussRebelWordNatCount_7_8 :
    gaussRebelWordNatCount 7 8 = 9 := by decide
theorem gaussRebelWordNatCount_8_8 :
    gaussRebelWordNatCount 8 8 = 20 := by decide

/-- Exact natural shell counts at depth 9. -/
theorem gaussRebelWordNatCount_1_9 :
    gaussRebelWordNatCount 1 9 = 0 := by decide
theorem gaussRebelWordNatCount_2_9 :
    gaussRebelWordNatCount 2 9 = 0 := by decide
theorem gaussRebelWordNatCount_3_9 :
    gaussRebelWordNatCount 3 9 = 0 := by decide
theorem gaussRebelWordNatCount_4_9 :
    gaussRebelWordNatCount 4 9 = 0 := by decide
theorem gaussRebelWordNatCount_5_9 :
    gaussRebelWordNatCount 5 9 = 2 := by decide
theorem gaussRebelWordNatCount_6_9 :
    gaussRebelWordNatCount 6 9 = 6 := by decide
theorem gaussRebelWordNatCount_7_9 :
    gaussRebelWordNatCount 7 9 = 19 := by decide
theorem gaussRebelWordNatCount_8_9 :
    gaussRebelWordNatCount 8 9 = 34 := by decide
theorem gaussRebelWordNatCount_9_9 :
    gaussRebelWordNatCount 9 9 = 69 := by decide

/-- Exact natural shell counts at depth 10. -/
theorem gaussRebelWordNatCount_1_10 :
    gaussRebelWordNatCount 1 10 = 0 := by decide
theorem gaussRebelWordNatCount_2_10 :
    gaussRebelWordNatCount 2 10 = 0 := by decide
theorem gaussRebelWordNatCount_3_10 :
    gaussRebelWordNatCount 3 10 = 0 := by decide
theorem gaussRebelWordNatCount_4_10 :
    gaussRebelWordNatCount 4 10 = 0 := by decide
theorem gaussRebelWordNatCount_5_10 :
    gaussRebelWordNatCount 5 10 = 2 := by decide
theorem gaussRebelWordNatCount_6_10 :
    gaussRebelWordNatCount 6 10 = 6 := by decide
theorem gaussRebelWordNatCount_7_10 :
    gaussRebelWordNatCount 7 10 = 15 := by decide
theorem gaussRebelWordNatCount_8_10 :
    gaussRebelWordNatCount 8 10 = 22 := by decide
theorem gaussRebelWordNatCount_9_10 :
    gaussRebelWordNatCount 9 10 = 45 := by decide
theorem gaussRebelWordNatCount_10_10 :
    gaussRebelWordNatCount 10 10 = 86 := by decide

/-- Exact natural shell counts at depth 11. -/
theorem gaussRebelWordNatCount_1_11 :
    gaussRebelWordNatCount 1 11 = 0 := by decide
theorem gaussRebelWordNatCount_2_11 :
    gaussRebelWordNatCount 2 11 = 0 := by decide
theorem gaussRebelWordNatCount_3_11 :
    gaussRebelWordNatCount 3 11 = 0 := by decide
theorem gaussRebelWordNatCount_4_11 :
    gaussRebelWordNatCount 4 11 = 0 := by decide
theorem gaussRebelWordNatCount_5_11 :
    gaussRebelWordNatCount 5 11 = 2 := by decide
theorem gaussRebelWordNatCount_6_11 :
    gaussRebelWordNatCount 6 11 = 7 := by decide
theorem gaussRebelWordNatCount_7_11 :
    gaussRebelWordNatCount 7 11 = 20 := by decide
theorem gaussRebelWordNatCount_8_11 :
    gaussRebelWordNatCount 8 11 = 46 := by decide
theorem gaussRebelWordNatCount_9_11 :
    gaussRebelWordNatCount 9 11 = 71 := by decide
theorem gaussRebelWordNatCount_10_11 :
    gaussRebelWordNatCount 10 11 = 139 := by decide
theorem gaussRebelWordNatCount_11_11 :
    gaussRebelWordNatCount 11 11 = 277 := by decide

/-- Exact natural shell counts at depth 12. -/
theorem gaussRebelWordNatCount_1_12 :
    gaussRebelWordNatCount 1 12 = 0 := by decide
theorem gaussRebelWordNatCount_2_12 :
    gaussRebelWordNatCount 2 12 = 0 := by decide
theorem gaussRebelWordNatCount_3_12 :
    gaussRebelWordNatCount 3 12 = 0 := by decide
theorem gaussRebelWordNatCount_4_12 :
    gaussRebelWordNatCount 4 12 = 0 := by decide
theorem gaussRebelWordNatCount_5_12 :
    gaussRebelWordNatCount 5 12 = 2 := by decide
theorem gaussRebelWordNatCount_6_12 :
    gaussRebelWordNatCount 6 12 = 6 := by decide
theorem gaussRebelWordNatCount_7_12 :
    gaussRebelWordNatCount 7 12 = 19 := by decide
theorem gaussRebelWordNatCount_8_12 :
    gaussRebelWordNatCount 8 12 = 32 := by decide
theorem gaussRebelWordNatCount_9_12 :
    gaussRebelWordNatCount 9 12 = 51 := by decide
theorem gaussRebelWordNatCount_10_12 :
    gaussRebelWordNatCount 10 12 = 98 := by decide
theorem gaussRebelWordNatCount_11_12 :
    gaussRebelWordNatCount 11 12 = 199 := by decide
theorem gaussRebelWordNatCount_12_12 :
    gaussRebelWordNatCount 12 12 = 387 := by decide

end CollatzMinimalBridge
