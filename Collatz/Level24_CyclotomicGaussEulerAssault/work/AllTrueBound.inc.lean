namespace CollatzGaussEulerAssault

/-- The all-true residue reaches or exceeds `2^L` for every `k ≥ L+1`. -/
theorem gaussCanonicalResidue_replicate_true_ge_two_pow {L k : ℕ}
    (hL : 2 ≤ L) (hk : L + 1 ≤ k) :
    2 ^ L ≤ gaussCanonicalResidue (List.replicate k true) := by
  rw [gaussCanonicalResidue_replicate_true]
  have hpow : 2 ^ L ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have htwo : 2 ≤ 2 ^ (k - 1) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k - 1 by omega)
    simpa using h
  have hnext : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

end CollatzGaussEulerAssault
