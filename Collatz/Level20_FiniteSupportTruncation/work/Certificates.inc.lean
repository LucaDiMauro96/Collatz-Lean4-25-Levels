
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
