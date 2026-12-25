/- Public names requested by the Level 19 specification. -/

namespace CollatzWeightedTransfer

open scoped BigOperators

/-- Exact weighted mass after `k ≤ K` iterations from the constant-one density. -/
theorem weightedTransfer_iterate_one {K k : ℕ} (hk : k ≤ K) (lambda : ℚ) :
    (∑ r : Fin (2 ^ K), ((weightedTransfer K lambda)^[k] (fun _ => 1)) r) =
      (2 ^ (K - k) : ℚ) * ∑ n : Fin (2 ^ k), lambda ^ (cycleOdds n.val k) := by
  change mass ((weightedTransfer K lambda)^[k] (ones K)) = _
  exact mass_weightedTransfer_iterate_ones_eq_sum hk lambda

/-- Exact binomial generating function of the odd-step counts. -/
theorem sum_lambda_pow_cycleOdds (lambda : ℚ) (k : ℕ) :
    (∑ n : Fin (2 ^ k), lambda ^ (cycleOdds n.val k)) = (1 + lambda) ^ k :=
  sum_cycleOdds_pow lambda k

/-- Public Chernoff/Markov bound on the exceptional residue cylinders. -/
theorem rebel_cylinder_count_bound {k : ℕ} (_hk : 1 ≤ k) (lambda : ℚ)
    (hlambda : 1 ≤ lambda) :
    (RebelCount k : ℚ) * lambda ^ (minOddsForGrowth k) ≤ (1 + lambda) ^ k :=
  RebelCount_chernoff k lambda hlambda

end CollatzWeightedTransfer
