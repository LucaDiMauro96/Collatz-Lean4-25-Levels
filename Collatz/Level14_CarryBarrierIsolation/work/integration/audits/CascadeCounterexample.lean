import Mathlib

set_option warningAsError true

namespace CollatzCarryBarrierAudit

/-- The accelerated map, copied locally to keep this audit standalone. -/
def acceleratedStep (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The same double-zero cut and the same high quotient hold for 17 and 19.
Their low residues differ, but their first affine high quotients agree. -/
theorem seventeen_nineteen_one_affine_high_quotient :
    Odd 17 ∧ Odd 19 ∧
      (17 / 2 ^ 2) % 4 = 0 ∧ (19 / 2 ^ 2) % 4 = 0 ∧
      (17 / 2 ^ 2) / 4 = (19 / 2 ^ 2) / 4 ∧
      17 % 2 ^ 2 ≠ 19 % 2 ^ 2 ∧
      (3 * 17 + 1) / 2 ^ (2 + 2) = (3 * 19 + 1) / 2 ^ (2 + 2) := by
  decide

/-- No unrestricted accelerated-orbit cascade follows from that one-step fact:
at time two, bit five differs for the same pair and cut. -/
theorem seventeen_nineteen_not_an_orbit_cascade :
    (acceleratedOrbit 17 2).testBit (2 + 2 + 1) ≠
      (acceleratedOrbit 19 2).testBit (2 + 2 + 1) := by
  decide

/-- The preceding inequality is at bit five; the first two orbit values are
13 and 44 respectively, making the witness independently inspectable. -/
theorem seventeen_nineteen_orbit_values :
    acceleratedOrbit 17 1 = 26 ∧ acceleratedOrbit 19 1 = 29 ∧
      acceleratedOrbit 17 2 = 13 ∧ acceleratedOrbit 19 2 = 44 := by
  decide

end CollatzCarryBarrierAudit

#print axioms CollatzCarryBarrierAudit.seventeen_nineteen_one_affine_high_quotient
#print axioms CollatzCarryBarrierAudit.seventeen_nineteen_not_an_orbit_cascade
#print axioms CollatzCarryBarrierAudit.seventeen_nineteen_orbit_values
