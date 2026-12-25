import Mathlib

namespace BitRunSieve

set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

/-- The Terras accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- A descent certificate on 256 consecutive inputs starting at `lo`. -/
def DescentRange (lo : ℕ) : Prop :=
  ∀ i : Fin 256, 3 ≤ lo + i.val → ∃ k : Fin 89, 1 ≤ k.val ∧
    Nat.size (acceleratedOrbit (lo + i.val) k) < Nat.size (lo + i.val)

/-- A reaching-one certificate on 256 consecutive inputs starting at `lo`. -/
def ReachesOneRange (lo : ℕ) : Prop :=
  ∀ i : Fin 256, 1 ≤ lo + i.val → ∃ m : Fin 151,
    acceleratedOrbit (lo + i.val) m = 1

/-- First descent chunk, ordinary `decide`. -/
theorem descentRange_0_256 : DescentRange 0 := by
  unfold DescentRange
  decide

/-- First reaching-one chunk, ordinary `decide`. -/
theorem reachesOneRange_0_256 : ReachesOneRange 0 := by
  unfold ReachesOneRange
  decide

/-- Descent chunk 256–511, ordinary `decide`. -/
theorem descentRange_256_512 : DescentRange 256 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 256–511, ordinary `decide`. -/
theorem reachesOneRange_256_512 : ReachesOneRange 256 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 512–767, ordinary `decide`. -/
theorem descentRange_512_768 : DescentRange 512 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 512–767, ordinary `decide`. -/
theorem reachesOneRange_512_768 : ReachesOneRange 512 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 768–1023, ordinary `decide`. -/
theorem descentRange_768_1024 : DescentRange 768 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 768–1023, ordinary `decide`. -/
theorem reachesOneRange_768_1024 : ReachesOneRange 768 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 1024–1279, ordinary `decide`. -/
theorem descentRange_1024_1280 : DescentRange 1024 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 1024–1279, ordinary `decide`. -/
theorem reachesOneRange_1024_1280 : ReachesOneRange 1024 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 1280–1535, ordinary `decide`. -/
theorem descentRange_1280_1536 : DescentRange 1280 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 1280–1535, ordinary `decide`. -/
theorem reachesOneRange_1280_1536 : ReachesOneRange 1280 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 1536–1791, ordinary `decide`. -/
theorem descentRange_1536_1792 : DescentRange 1536 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 1536–1791, ordinary `decide`. -/
theorem reachesOneRange_1536_1792 : ReachesOneRange 1536 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 1792–2047, ordinary `decide`. -/
theorem descentRange_1792_2048 : DescentRange 1792 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 1792–2047, ordinary `decide`. -/
theorem reachesOneRange_1792_2048 : ReachesOneRange 1792 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 2048–2303, ordinary `decide`. -/
theorem descentRange_2048_2304 : DescentRange 2048 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 2048–2303, ordinary `decide`. -/
theorem reachesOneRange_2048_2304 : ReachesOneRange 2048 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 2304–2559, ordinary `decide`. -/
theorem descentRange_2304_2560 : DescentRange 2304 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 2304–2559, ordinary `decide`. -/
theorem reachesOneRange_2304_2560 : ReachesOneRange 2304 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 2560–2815, ordinary `decide`. -/
theorem descentRange_2560_2816 : DescentRange 2560 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 2560–2815, ordinary `decide`. -/
theorem reachesOneRange_2560_2816 : ReachesOneRange 2560 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 2816–3071, ordinary `decide`. -/
theorem descentRange_2816_3072 : DescentRange 2816 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 2816–3071, ordinary `decide`. -/
theorem reachesOneRange_2816_3072 : ReachesOneRange 2816 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 3072–3327, ordinary `decide`. -/
theorem descentRange_3072_3328 : DescentRange 3072 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 3072–3327, ordinary `decide`. -/
theorem reachesOneRange_3072_3328 : ReachesOneRange 3072 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 3328–3583, ordinary `decide`. -/
theorem descentRange_3328_3584 : DescentRange 3328 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 3328–3583, ordinary `decide`. -/
theorem reachesOneRange_3328_3584 : ReachesOneRange 3328 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 3584–3839, ordinary `decide`. -/
theorem descentRange_3584_3840 : DescentRange 3584 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 3584–3839, ordinary `decide`. -/
theorem reachesOneRange_3584_3840 : ReachesOneRange 3584 := by
  unfold ReachesOneRange
  decide


/-- Descent chunk 3840–4095, ordinary `decide`. -/
theorem descentRange_3840_4096 : DescentRange 3840 := by
  unfold DescentRange
  decide

/-- Reaching-one chunk 3840–4095, ordinary `decide`. -/
theorem reachesOneRange_3840_4096 : ReachesOneRange 3840 := by
  unfold ReachesOneRange
  decide


end BitRunSieve
