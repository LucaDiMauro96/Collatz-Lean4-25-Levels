import Mathlib

set_option warningAsError true
set_option maxRecDepth 10000

namespace GridCount

open Finset

/-- Count a predicate on the `256 × 256` grid by its low-residue fibers. -/
theorem count_eq_sum_fibers (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R] :
    Nat.count (fun x => R (x % 256) ∧ P x) 65536 =
      ∑ r ∈ (range 256).filter R, Nat.count (fun q => P (256 * q + r)) 256 := by
  let S := {x ∈ range 65536 | R (x % 256) ∧ P x}
  let G := ((range 256) ×ˢ (range 256)).filter
    (fun qr => R qr.2 ∧ P (256 * qr.1 + qr.2))
  have hcard : S.card = G.card := by
    apply Finset.card_bij (fun x _ => (x / 256, x % 256))
    · intro x hx
      simp only [S, mem_filter, mem_range] at hx
      simp only [G, mem_filter, mem_product, mem_range]
      have hdecomp : 256 * (x / 256) + x % 256 = x := Nat.div_add_mod x 256
      refine ⟨⟨by omega, Nat.mod_lt _ (by decide)⟩, ?_⟩
      simpa only [hdecomp] using hx.2
    · intro x _ y _ hxy
      have hdiv : x / 256 = y / 256 := congrArg Prod.fst hxy
      have hmod : x % 256 = y % 256 := congrArg Prod.snd hxy
      calc
        x = 256 * (x / 256) + x % 256 := (Nat.div_add_mod x 256).symm
        _ = 256 * (y / 256) + y % 256 := by rw [hdiv, hmod]
        _ = y := Nat.div_add_mod y 256
    · intro qr hqr
      simp only [G, mem_filter, mem_product, mem_range] at hqr
      have hmod : (256 * qr.1 + qr.2) % 256 = qr.2 := by omega
      refine ⟨256 * qr.1 + qr.2, ?_, ?_⟩
      · simp only [S, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        simpa only [hmod] using hqr.2
      · apply Prod.ext <;> dsimp
        · omega
        · exact hmod
  rw [Nat.count_eq_card_filter_range]
  change S.card = _
  rw [hcard]
  dsimp only [G]
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  have hinner (r : ℕ) :
      (∑ q ∈ range 256, if R r ∧ P (256 * q + r) then 1 else 0) =
        if R r then Nat.count (fun q => P (256 * q + r)) 256 else 0 := by
    by_cases hr : R r
    · rw [if_pos hr]
      simp only [hr, true_and]
      rw [Nat.count_eq_card_filter_range, Finset.card_filter]
    · rw [if_neg hr]
      simp only [hr, false_and]
      simp
  simp_rw [hinner]
  rw [← Finset.sum_filter]

end GridCount
