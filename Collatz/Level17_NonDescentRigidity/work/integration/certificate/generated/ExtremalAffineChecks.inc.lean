/- Optional integration checks.  These use direction A's generic theorems,
so they add no numerical kernel computation beyond the descent chunks. -/
namespace CollatzNonDescentRigidity.Finite

theorem trajectory_27_affine_at_first :
    2 ^ 59 * acceleratedOrbit 27 59 =
      3 ^ (cycleOdds 27 59) * 27 + cycleCorrection 27 59 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 27 59

theorem trajectory_27_correction_bound_at_first :
    cycleCorrection 27 59 ≤
      (3 ^ (cycleOdds 27 59) - 2 ^ (cycleOdds 27 59)) *
        2 ^ (59 - cycleOdds 27 59) :=
  cycleCorrection_bound 27 59

theorem extremal_703_affine_at_first :
    2 ^ 81 * acceleratedOrbit 703 81 =
      3 ^ (cycleOdds 703 81) * 703 + cycleCorrection 703 81 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 703 81

theorem extremal_703_correction_bound_at_first :
    cycleCorrection 703 81 ≤
      (3 ^ (cycleOdds 703 81) - 2 ^ (cycleOdds 703 81)) *
        2 ^ (81 - cycleOdds 703 81) :=
  cycleCorrection_bound 703 81

theorem extremal_1407_affine_at_first :
    2 ^ 81 * acceleratedOrbit 1407 81 =
      3 ^ (cycleOdds 1407 81) * 1407 + cycleCorrection 1407 81 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 1407 81

theorem extremal_1407_correction_bound_at_first :
    cycleCorrection 1407 81 ≤
      (3 ^ (cycleOdds 1407 81) - 2 ^ (cycleOdds 1407 81)) *
        2 ^ (81 - cycleOdds 1407 81) :=
  cycleCorrection_bound 1407 81

end CollatzNonDescentRigidity.Finite
