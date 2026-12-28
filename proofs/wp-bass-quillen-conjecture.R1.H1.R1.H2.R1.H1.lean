import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R1_H2_R1

/-!
# Proof of wp-bass-quillen-conjecture.R1.H1.R1.H2.R1.H1

A finite commutative ring `R` has Krull dimension `0` (every prime quotient `R ⧸ P` is a finite
integral domain, hence a field, so every prime ideal is maximal). If `R` is also a regular local
ring, then `(IsLocalRing.maximalIdeal R).spanFinrank = ringKrullDim R = 0`, forcing
`IsLocalRing.maximalIdeal R = ⊥`, which contradicts the existence of a nonzero element
`(p : R) ∈ IsLocalRing.maximalIdeal R`.
-/

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro R _ _ hfin ⟨p, _, hp_mem, hp_ne⟩
  have hdim0 : Ring.KrullDimLE 0 R := by
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    have _ : P.IsPrime := hP
    have _ : Finite (R ⧸ P) := Quotient.finite _
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr
      (Finite.isField_of_domain (R ⧸ P))
  have hkd : ringKrullDim R = 0 :=
    (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := R)).mp hdim0
  have hsf_coe : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = 0 := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal, hkd]
  have hsf : (IsLocalRing.maximalIdeal R).spanFinrank = 0 := by
    exact_mod_cast hsf_coe
  have hfg : (IsLocalRing.maximalIdeal R).FG :=
    (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing
  have hbot : IsLocalRing.maximalIdeal R = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp hsf
  rw [hbot, Submodule.mem_bot] at hp_mem
  exact False.elim (hp_ne hp_mem)
