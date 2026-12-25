namespace CollatzNonDescentRigidity.Finite

/-- Fully evaluated affine data at the first descent of 27. -/
theorem trajectory_27_affine_numeric :
    cycleOdds 27 59 = 37 ∧ cycleCorrection 27 59 = 1100931843921811423 ∧
      2 ^ 59 * acceleratedOrbit 27 59 = 13258597302978740224 ∧
      3 ^ 37 * 27 + 1100931843921811423 = 13258597302978740224 := by
  decide

/-- Fully evaluated affine data at the first descent of 703. -/
theorem extremal_703_affine_numeric :
    cycleOdds 703 81 = 51 ∧ cycleCorrection 703 81 = 4363973393857133714501915 ∧
      2 ^ 81 * acceleratedOrbit 703 81 = 1518410829435974243430957056 ∧
      3 ^ 51 * 703 + 4363973393857133714501915 = 1518410829435974243430957056 := by
  decide

/-- Fully evaluated affine data at the first descent of 1407. -/
theorem extremal_1407_affine_numeric :
    cycleOdds 1407 81 = 51 ∧ cycleCorrection 1407 81 = 6574252824638709662693083 ∧
      2 ^ 81 * acceleratedOrbit 1407 81 = 3036821658871948486861914112 ∧
      3 ^ 51 * 1407 + 6574252824638709662693083 = 3036821658871948486861914112 := by
  decide

end CollatzNonDescentRigidity.Finite
