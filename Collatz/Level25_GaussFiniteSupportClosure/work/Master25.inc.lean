

namespace CollatzGaussClosure

/-- Conditional Level25 master interface, directly from the elementary dynamic
frontier and the explicit no-window premise. -/
theorem collatz_master_theorem_25
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n :=
  collatz_master_theorem_25_of_dynamic hdynamic hwindow

/-- Conditional Level25 minimal-counterexample exclusion; no frontier is proved. -/
theorem no_minimalCounterexample_25
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n :=
  no_minimalCounterexample_25_of_dynamic hdynamic hwindow

end CollatzGaussClosure
