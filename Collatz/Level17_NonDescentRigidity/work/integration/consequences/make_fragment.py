#!/usr/bin/env python3
"""Generate the namespace-balanced direction-C integration fragment."""

from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "NonDescentCore.lean"
OUTPUT = ROOT / "Consequences.inc.lean"
END = "end CollatzNonDescentRigidity\n"

WRAPPERS = r'''
/-- Non-descent throughout the positive-time prefix. -/
def NonDescentPrefix (n k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j

/-- Canonical accelerated-orbit form of the affine non-descent lower bound. -/
theorem nonDescent_two_pow_mul_le {n k : ℕ} (hnd : NonDescentPrefix n k) :
    2 ^ k * n ≤ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [NonDescentPrefix, acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact nonDescent_mul_le hnd' haff

/-- Requested positive-gap natural-subtraction consequence. -/
theorem nonDescent_gap_mul_le {n k : ℕ}
    (_hgap : 3 ^ (cycleOdds n k) < 2 ^ k) (hnd : NonDescentPrefix n k) :
    (2 ^ k - 3 ^ (cycleOdds n k)) * n ≤ cycleCorrection n k :=
  affine_tsub_mul_le (nonDescent_two_pow_mul_le hnd)

/-- Integer subtraction form of the canonical non-descent lower bound. -/
theorem nonDescent_gap_mul_le_int {n k : ℕ} (hnd : NonDescentPrefix n k) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ (cycleOdds n k)) * (n : ℤ) ≤
      (cycleCorrection n k : ℤ) := by
  have h := affine_sub_mul_le_int (nonDescent_two_pow_mul_le hnd)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact natural floor-division form of the canonical lower bound. -/
theorem nonDescent_le_correction_div {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) :
    2 ^ k ≤ 3 ^ (cycleOdds n k) + cycleCorrection n k / n :=
  (affine_le_add_div_iff hn).mpr (nonDescent_two_pow_mul_le hnd)

/-- Canonical sufficient descent criterion, with the endpoint as witness. -/
theorem exists_descent_of_two_mul_le_of_correction_lt {n k : ℕ}
    (hpow : 2 * 3 ^ (cycleOdds n k) ≤ 2 ^ k)
    (hc : cycleCorrection n k < 3 ^ (cycleOdds n k) * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  have h := exists_iterate_lt_of_two_mul_le_of_correction_lt
    (f := acceleratedStep) (n := n) (k := k) (S := cycleOdds n k)
    (c := cycleCorrection n k) haff hpow hc
  simpa only [acceleratedOrbit] using h

/-- Canonical non-strict rational correction-ratio bound. -/
theorem nonDescent_correction_ratio_le {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) :
    (2 : ℚ) ^ k ≤ (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [NonDescentPrefix, acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact nonDescent_ratio_le hn hnd' haff

/-- The strict rational claim is exactly strict endpoint growth. -/
theorem correction_ratio_lt_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) ↔
      n < acceleratedOrbit n k := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_lt_iff (f := acceleratedStep) (n := n) (k := k)
      (S := cycleOdds n k) (c := cycleCorrection n k) hn haff)

/-- A valid conditional strict theorem: strict endpoint growth is an explicit
hypothesis, not derived from non-descent alone. -/
theorem correction_ratio_lt_of_orbit_lt {n k : ℕ} (hn : 0 < n)
    (hgrowth : n < acceleratedOrbit n k) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) :=
  (correction_ratio_lt_iff hn).mpr hgrowth

/-- Under non-descent, non-return is precisely enough to upgrade the
non-strict rational comparison to strictness. -/
theorem correction_ratio_lt_of_nonDescent_ne {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) (hne : acceleratedOrbit n k ≠ n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) := by
  apply correction_ratio_lt_of_orbit_lt hn
  have hle : n ≤ acceleratedOrbit n k := by
    cases k with
    | zero => exact (hne (acceleratedOrbit_zero n)).elim
    | succ k => exact hnd (k + 1) (Nat.succ_pos _) (Nat.le_refl _)
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- Equality of the rational correction ratio is exactly a return to `n`. -/
theorem correction_ratio_eq_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) ↔
      acceleratedOrbit n k = n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_eq_iff (f := acceleratedStep) (n := n) (k := k)
      (S := cycleOdds n k) (c := cycleCorrection n k) hn haff)

/-- A return forces ratio equality and hence refutes strictness at that prefix. -/
theorem correction_ratio_eq_of_cycle {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) :=
  (correction_ratio_eq_iff hn).mpr hcycle

/-- A fixed accelerated-orbit endpoint is a periodic point. -/
theorem isPeriodicPt_acceleratedStep_of_cycle {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) :
    Function.IsPeriodicPt acceleratedStep k n := by
  apply isPeriodicPt_of_fixed
  simpa only [acceleratedOrbit] using hcycle

/-- Periodicity in shift form for the canonical accelerated orbit. -/
theorem acceleratedOrbit_add_of_cycle {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) (j : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit n j := by
  have hfixed : acceleratedStep^[k] n = n := by
    simpa only [acceleratedOrbit] using hcycle
  simpa only [acceleratedOrbit] using iterate_add_of_fixed hfixed j

'''


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    assert text.startswith("import Mathlib\n")
    text = text.replace("import Mathlib\n", "", 1)
    text = text.replace("set_option warningAsError true\n", "", 1)
    assert text.count(END) == 1
    text = text.replace(END, WRAPPERS + END)
    assert "import " not in text
    assert "set_option" not in text
    assert text.count("namespace CollatzNonDescentRigidity") == 1
    assert text.count(END) == 1
    OUTPUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUTPUT.name}: {len(text.splitlines())} lines, {len(text.encode())} bytes")


if __name__ == "__main__":
    main()
