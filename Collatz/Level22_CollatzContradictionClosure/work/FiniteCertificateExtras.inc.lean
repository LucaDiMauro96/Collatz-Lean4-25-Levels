/- Direction D additions for the coordinator's compiled 16-chunk certificate.
Insert inside `namespace CollatzContradictionClosure`, after `SmallFuel.inc.lean`
(or after the corresponding section of `IntegrationCore.lean`).  This fragment
does not redefine `reachesOneFuel`, `reachesOne_of_reachesOneFuel`, any chunk
certificate, or `reachesOne_of_pos_of_le_4096`.  No import/namespace opener is
needed here. -/

/-- Generic bounded soundness: fuel `f` inspects exactly times `0, ..., f`. -/
theorem reachesOneFuel_bounded_sound {n fuel : ℕ}
    (h : reachesOneFuel n fuel = true) :
    ∃ k : ℕ, k ≤ fuel ∧ acceleratedOrbit n k = 1 := by
  induction fuel generalizing n with
  | zero =>
      simp only [reachesOneFuel, beq_iff_eq] at h
      exact ⟨0, Nat.le_refl 0, by simpa using h⟩
  | succ fuel ih =>
      simp only [reachesOneFuel, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with hn | htail
      · exact ⟨0, Nat.zero_le _, by simpa using hn⟩
      · obtain ⟨k, hk, hone⟩ := ih (n := acceleratedStep n) htail
        refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
        exact (Function.iterate_succ_apply acceleratedStep k n).trans hone

/-- Bounded membership soundness for any certified 256-value chunk. -/
theorem reachesOneFuel_bounded_of_mem_fuel_chunk {start n : ℕ}
    (hcert : (List.range' start 256).all (fun n => reachesOneFuel n 150) = true)
    (hn : n ∈ List.range' start 256) :
    ∃ k : ℕ, k ≤ 150 ∧ acceleratedOrbit n k = 1 := by
  rw [List.all_eq_true] at hcert
  exact reachesOneFuel_bounded_sound (hcert n hn)

/- The already integrated `minimalCounterexample_4097_le` and
`minimalCounterexample_thirteen_le_size` are the canonical final names for the
two range/size consequences.  They are intentionally not duplicated here. -/

/-- The uniform fuel bound is computationally sharp: fuel 149 inspects only
through time 149 and fails at 3711, while fuel 150 succeeds.  These Boolean
facts are not presented as a semantic firstness theorem; the exact external
audit independently checks every earlier orbit value. -/
theorem reachesOneFuel_sharp_3711 :
    reachesOneFuel 3711 149 = false ∧ reachesOneFuel 3711 150 = true := by
  decide
