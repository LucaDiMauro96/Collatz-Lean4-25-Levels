/- Integration fragment: place after the sealed Level24 declarations, in the
same namespace (or rename that namespace uniformly with the autonomous base).
It contains only theorems and ordinary comments. -/

namespace CollatzGaussClosure

/-- Time shifting commutes with taking a parity observable. -/
theorem parityVector_add (n k j : ℕ) :
    parityVector n (k + j) = parityVector (acceleratedOrbit n k) j := by
  simp only [parityVector, acceleratedOrbit_add]

/-- The canonical residue is stationary under an appended word exactly when
that word is the chronological parity word of the shifted orbit. -/
theorem gaussCanonicalResidue_append_eq_self_iff (w0 w1 : List Bool) :
    gaussCanonicalResidue (w0 ++ w1) = gaussCanonicalResidue w0 ↔
      parityWord (acceleratedOrbit (gaussCanonicalResidue w0) w0.length)
        w1.length = w1 := by
  induction w1 using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      have hlen : w0.length ≤ (w0 ++ w).length := by simp
      have hn0lt : gaussCanonicalResidue w0 < 2 ^ (w0 ++ w).length :=
        (gaussCanonicalResidue_lt w0).trans_le
          (Nat.pow_le_pow_right (by decide) hlen)
      rw [← List.append_assoc]
      simp only [List.length_append, List.length_singleton]
      rw [parityWord_succ]
      constructor
      · intro h
        have hmod := gaussCanonicalResidue_snoc_modEq (w0 ++ w) b
        rw [h] at hmod
        have hv : gaussCanonicalResidue (w0 ++ w) = gaussCanonicalResidue w0 :=
          (hmod.eq_of_lt_of_lt hn0lt (gaussCanonicalResidue_lt (w0 ++ w))).symm
        have hstationary :
            gaussCanonicalResidue ((w0 ++ w) ++ [b]) =
              gaussCanonicalResidue (w0 ++ w) := h.trans hv.symm
        have hbit :=
          (gaussCanonicalResidue_snoc_eq_self_iff (w0 ++ w) b).mp hstationary
        apply List.append_singleton_inj.mpr
        refine ⟨ih.mp hv, ?_⟩
        rw [hv] at hbit
        simpa only [List.length_append, parityVector_add] using hbit
      · intro h
        have hparts := List.append_singleton_inj.mp h
        have hv : gaussCanonicalResidue (w0 ++ w) = gaussCanonicalResidue w0 :=
          ih.mpr hparts.1
        have hbit : parityVector (gaussCanonicalResidue (w0 ++ w))
            (w0 ++ w).length = b := by
          rw [hv]
          simpa only [List.length_append, parityVector_add] using hparts.2
        exact ((gaussCanonicalResidue_snoc_eq_self_iff (w0 ++ w) b).mpr hbit).trans hv

/-- Prefix coherence with explicit length and residue parameters. -/
theorem gaussCanonicalResidue_append_eq_iff
    (w0 w1 : List Bool) {k0 m n0 : ℕ}
    (hk0 : w0.length = k0) (hm : w1.length = m)
    (hn0 : n0 = gaussCanonicalResidue w0) :
    gaussCanonicalResidue (w0 ++ w1) = n0 ↔
      parityWord (acceleratedOrbit n0 k0) m = w1 := by
  subst k0
  subst m
  subst n0
  exact gaussCanonicalResidue_append_eq_self_iff w0 w1

end CollatzGaussClosure
