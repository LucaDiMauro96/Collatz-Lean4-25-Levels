/-! Precise internal-00 prefixes and regularized-growth refutations.
Integrated from m2's successfully compiled direction-C component, reusing
m1's identical sixteen-entry GrowthWitness definition. -/

namespace CollatzIslandCompensation

/--
Return the bits strictly before the first adjacent `false, false` pair.
The recursive calls inspect the tail, so the returned occurrence is the first
one, not merely some occurrence.  Absence and an empty prefix are distinct.
-/
def bitsBeforeDoubleZero : List Bool → Option (List Bool)
  | [] => none
  | [_] => none
  | false :: false :: _ => some []
  | b :: bs => (bitsBeforeDoubleZero bs).map (fun p => b :: p)

/-- Bits strictly above the highest internal `00`, in most-significant-first
order.  The result is `none` exactly when the recursive scan finds no pair. -/
def internalDoubleZeroPrefix (n : ℕ) : Option (List Bool) :=
  bitsBeforeDoubleZero n.bits.reverse

/-- Length of the prefix above the highest internal `00`, if one exists. -/
def internalDoubleZeroPrefixLength (n : ℕ) : Option Nat :=
  (internalDoubleZeroPrefix n).map List.length

/-- Interpret a most-significant-first bit list as a natural number. -/
def bitsValueMSB (bits : List Bool) : Nat :=
  bits.foldl (fun value b => 2 * value + b.toNat) 0

/-- Numeric value of the prefix above the highest internal `00`. -/
def internalDoubleZeroPrefixValue (n : ℕ) : Option Nat :=
  (internalDoubleZeroPrefix n).map bitsValueMSB

/-- Strict shortening is meaningful only when both integers have an internal
`00`; disappearance or appearance of the pair is not silently called erosion. -/
def prefixShortens (n q : ℕ) : Prop :=
  match internalDoubleZeroPrefixLength n, internalDoubleZeroPrefixLength q with
  | some a, some b => b < a
  | _, _ => False

instance decidablePrefixShortens (n q : Nat) : Decidable (prefixShortens n q) := by
  unfold prefixShortens
  split <;> infer_instance

/-- Signed regularized change at the endpoint of an odd-run/even-run block. -/
def regularizedBlockChange (w r e m : Nat) : Int :=
  (regPotential w (acceleratedOrbit (2 ^ r * m - 1) (r + e)) : Int) -
    (regPotential w (2 ^ r * m - 1) : Int)

/-- The literal universal descent-or-prefix-shortening proposal. -/
def RequestedRegularizedDescentOrPrefixShortening (w : Nat) : Prop :=
  ∀ r e m : Nat, 1 ≤ r → Odd m → 1 ≤ e →
    2 ^ e ∣ (3 ^ r * m - 1) →
      regPotential w (acceleratedOrbit (2 ^ r * m - 1) (r + e)) <
          regPotential w (2 ^ r * m - 1) ∨
        prefixShortens (2 ^ r * m - 1)
          (acceleratedOrbit (2 ^ r * m - 1) (r + e))

/-- Exact `(initial, final)` values of `regPotential 3` on the sixteen rows. -/
def smallBlockGrowthRegValues : Nat → Nat → Nat × Nat
  | 1, 1 => (27, 29)
  | 1, 2 => (42, 40)
  | 1, 3 => (63, 59)
  | 1, 4 => (83, 76)
  | 2, 1 => (11, 13)
  | 2, 2 => (33, 33)
  | 2, 3 => (38, 36)
  | 2, 4 => (64, 61)
  | 3, 1 => (16, 21)
  | 3, 2 => (46, 44)
  | 3, 3 => (51, 50)
  | 3, 4 => (56, 52)
  | 4, 1 => (21, 26)
  | 4, 2 => (21, 23)
  | 4, 3 => (21, 20)
  | 4, 4 => (46, 42)
  | _, _ => (0, 0)

/-- Exact `(initial, final)` prefix lengths on the sixteen rows. -/
def smallBlockGrowthPrefixLengths : Nat → Nat → Option Nat × Option Nat
  | 1, 1 => (some 2, some 1)
  | 1, 2 => (some 3, none)
  | 1, 3 => (some 2, some 1)
  | 1, 4 => (some 3, none)
  | 2, 1 => (none, some 1)
  | 2, 2 => (some 1, some 1)
  | 2, 3 => (some 2, none)
  | 2, 4 => (some 1, none)
  | 3, 1 => (none, none)
  | 3, 2 => (none, some 6)
  | 3, 3 => (some 1, none)
  | 3, 4 => (some 2, some 3)
  | 4, 1 => (none, some 3)
  | 4, 2 => (none, some 3)
  | 4, 3 => (none, none)
  | 4, 4 => (some 1, some 3)
  | _, _ => (none, none)

/-- The five GrowthWitness coordinates where the requested disjunction fails. -/
def smallBlockGrowthDisjunctionFailures : List (Nat × Nat) :=
  [(2, 1), (2, 2), (3, 1), (4, 1), (4, 2)]

/-- The requested disjunction, specialized to the GrowthWitness table. -/
def RequestedGrowthWitnessDescentOrPrefixShortening : Prop :=
  ∀ r e : Nat, 1 ≤ r → r ≤ 4 → 1 ≤ e → e ≤ 4 →
    let m := smallBlockGrowthWitness r e
    regPotential 3 (acceleratedOrbit (2 ^ r * m - 1) (r + e)) <
        regPotential 3 (2 ^ r * m - 1) ∨
      prefixShortens (2 ^ r * m - 1)
        (acceleratedOrbit (2 ^ r * m - 1) (r + e))

/-- Edge cases distinguish no internal pair from the first pair below the
leading bit. -/
theorem prefix_edge_examples :
    internalDoubleZeroPrefix 0 = none ∧
      internalDoubleZeroPrefix 1 = none ∧
      internalDoubleZeroPrefix 2 = none ∧
      internalDoubleZeroPrefix 4 = some [true] ∧
      internalDoubleZeroPrefix 7 = none ∧
      internalDoubleZeroPrefix 8 = some [true] ∧
      internalDoubleZeroPrefix 12 = some [true, true] := by
  decide

/-- All sixteen exact regularized values, checked by ordinary reduction. -/
theorem smallBlockGrowth_regularized_values {r e : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    let m := smallBlockGrowthWitness r e
    (regPotential 3 (2 ^ r * m - 1),
      regPotential 3 (acceleratedOrbit (2 ^ r * m - 1) (r + e))) =
        smallBlockGrowthRegValues r e := by
  interval_cases r <;> interval_cases e <;> decide

/-- All sixteen exact prefix-length pairs, including every absence. -/
theorem smallBlockGrowth_prefix_lengths {r e : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    let m := smallBlockGrowthWitness r e
    (internalDoubleZeroPrefixLength (2 ^ r * m - 1),
      internalDoubleZeroPrefixLength
        (acceleratedOrbit (2 ^ r * m - 1) (r + e))) =
        smallBlockGrowthPrefixLengths r e := by
  interval_cases r <;> interval_cases e <;> decide

/-- Exact classification of the sixteen rows: precisely five fail the literal
regularized-descent-or-prefix-shortening disjunction. -/
theorem smallBlockGrowth_descent_or_prefixShortening_iff {r e : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    let m := smallBlockGrowthWitness r e
    (regPotential 3 (acceleratedOrbit (2 ^ r * m - 1) (r + e)) <
          regPotential 3 (2 ^ r * m - 1) ∨
        prefixShortens (2 ^ r * m - 1)
          (acceleratedOrbit (2 ^ r * m - 1) (r + e))) ↔
      (r, e) ∉ smallBlockGrowthDisjunctionFailures := by
  interval_cases r <;> interval_cases e <;> decide

/-- The GrowthWitness row `(2,2,33)` has equal potential and equal nonempty
prefixes, so neither disjunct holds. -/
theorem growthWitness_2_2_counterexample :
    acceleratedOrbit (2 ^ 2 * 33 - 1) (2 + 2) = 74 ∧
      regPotential 3 (2 ^ 2 * 33 - 1) = 33 ∧
      regPotential 3 74 = 33 ∧
      internalDoubleZeroPrefix (2 ^ 2 * 33 - 1) = some [true] ∧
      internalDoubleZeroPrefix 74 = some [true] ∧
      ¬ prefixShortens (2 ^ 2 * 33 - 1) 74 := by
  decide

/-- The literal assertion is false even when restricted to Level 15's sixteen
positive barrier-growth witnesses. -/
theorem requestedGrowthWitnessDescentOrPrefixShortening_refuted :
    ¬ RequestedGrowthWitnessDescentOrPrefixShortening := by
  intro h
  have hcase := h 2 2 (by decide) (by decide) (by decide) (by decide)
  exact (by decide :
    ¬ (regPotential 3 (acceleratedOrbit (2 ^ 2 * 33 - 1) (2 + 2)) <
          regPotential 3 (2 ^ 2 * 33 - 1) ∨
        prefixShortens (2 ^ 2 * 33 - 1)
          (acceleratedOrbit (2 ^ 2 * 33 - 1) (2 + 2)))) hcase

/-- A stronger unrestricted counterexample: both prefixes exist, the
regularized potential strictly increases, and the prefix strictly lengthens. -/
theorem regularized_growth_and_prefix_lengthening_79_202 :
    acceleratedOrbit 79 5 = 202 ∧
      regPotential 3 79 = 34 ∧ regPotential 3 202 = 38 ∧
      internalDoubleZeroPrefixLength 79 = some 1 ∧
      internalDoubleZeroPrefixLength 202 = some 2 ∧
      internalDoubleZeroPrefixValue 79 = some 1 ∧
      internalDoubleZeroPrefixValue 202 = some 3 := by
  decide

/-- The unrestricted literal proposal is refuted by `(r,e,m) = (4,1,5)`. -/
theorem requestedRegularizedDescentOrPrefixShortening_refuted :
    ¬ RequestedRegularizedDescentOrPrefixShortening 3 := by
  intro h
  have hcase := h 4 1 5 (by decide) (by decide) (by decide) (by decide)
  exact (by decide :
    ¬ (regPotential 3 (acceleratedOrbit (2 ^ 4 * 5 - 1) (4 + 1)) <
          regPotential 3 (2 ^ 4 * 5 - 1) ∨
        prefixShortens (2 ^ 4 * 5 - 1)
          (acceleratedOrbit (2 ^ 4 * 5 - 1) (4 + 1)))) hcase

/-- Canonical values for the named GrowthWitness `(1,4,116507)`. -/
theorem named_growth_case_canonical_values :
    2 ^ 1 * 116507 - 1 = 233013 ∧
      (3 ^ 1 * 116507 - 1) / 2 ^ 4 = 21845 ∧
      acceleratedOrbit 233013 5 = 21845 ∧
      Nat.size 233013 = 18 ∧ Nat.size 21845 = 15 ∧
      Nat.popCount 233013 = 10 ∧ Nat.popCount 21845 = 8 ∧
      bitIslands 233013 = 9 ∧ bitIslands 21845 = 15 ∧
      zeroBits 233013 = 8 ∧ zeroBits 21845 = 7 ∧
      barrierPotential 233013 = 37 ∧ barrierPotential 21845 = 38 ∧
      regPotential 3 233013 = 83 ∧ regPotential 3 21845 = 76 ∧
      internalDoubleZeroPrefix 233013 = some [true, true, true] ∧
      internalDoubleZeroPrefix 21845 = none := by
  decide

/-- The supplied numerical description of the named case is incompatible with
the canonical definitions. -/
theorem named_growth_case_claimed_values_refuted :
    ¬ (bitIslands 233013 = 7 ∧ bitIslands 21845 = 17 ∧
      zeroBits 233013 = 7 ∧ zeroBits 21845 = 9 ∧
      barrierPotential 233013 = 34 ∧ barrierPotential 21845 = 44 ∧
      regPotential 3 233013 = 78 ∧ regPotential 3 21845 = 89) := by
  decide


end CollatzIslandCompensation
