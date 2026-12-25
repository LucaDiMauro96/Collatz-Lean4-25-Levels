-- Direction E joint certificates: one ordinary-decide proof per depth.

namespace CollatzEliminateOscillating

/-- Joint non-rebel maxima at depth 0, computed in one fold. -/
theorem maxWordMetrics_0 : maxWordMetrics 0 = (0, 0) := by decide

/-- Joint non-rebel maxima at depth 1, computed in one fold. -/
theorem maxWordMetrics_1 : maxWordMetrics 1 = (0, 1) := by decide

/-- Joint non-rebel maxima at depth 2, computed in one fold. -/
theorem maxWordMetrics_2 : maxWordMetrics 2 = (2, 3) := by decide

/-- Joint non-rebel maxima at depth 3, computed in one fold. -/
theorem maxWordMetrics_3 : maxWordMetrics 3 = (4, 1) := by decide

/-- Joint non-rebel maxima at depth 4, computed in one fold. -/
theorem maxWordMetrics_4 : maxWordMetrics 4 = (20, 3) := by decide

/-- Joint non-rebel maxima at depth 5, computed in one fold. -/
theorem maxWordMetrics_5 : maxWordMetrics 5 = (76, 16) := by decide

/-- Joint non-rebel maxima at depth 6, computed in one fold. -/
theorem maxWordMetrics_6 : maxWordMetrics 6 = (152, 5) := by decide

/-- Joint non-rebel maxima at depth 7, computed in one fold. -/
theorem maxWordMetrics_7 : maxWordMetrics 7 = (520, 12) := by decide

/-- Joint non-rebel maxima at depth 8, computed in one fold. -/
theorem maxWordMetrics_8 : maxWordMetrics 8 = (1688, 130) := by decide

/-- Joint non-rebel maxima at depth 9, computed in one fold. -/
theorem maxWordMetrics_9 : maxWordMetrics 9 = (3376, 13) := by decide

/-- Joint non-rebel maxima at depth 10, computed in one fold. -/
theorem maxWordMetrics_10 : maxWordMetrics 10 = (10640, 37) := by decide

/-- Joint non-rebel maxima at depth 11, computed in one fold. -/
theorem maxWordMetrics_11 : maxWordMetrics 11 = (21280, 17) := by decide

/-- Joint non-rebel maxima at depth 12, computed in one fold. -/
theorem maxWordMetrics_12 : maxWordMetrics 12 = (65888, 35) := by decide

end CollatzEliminateOscillating
