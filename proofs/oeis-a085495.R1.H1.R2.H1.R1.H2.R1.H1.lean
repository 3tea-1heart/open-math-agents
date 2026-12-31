import OMAReductions.R_oeis_a085495_R1_H1_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a085495_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro H htop hfin
  subst htop
  exfalso
  have : Finite (Matrix.SpecialLinearGroup (Fin 4) ℚ) :=
    Finite.of_equiv (⊤ : Subgroup _) Subgroup.topEquiv.toEquiv
  have : Infinite (Matrix.SpecialLinearGroup (Fin 4) ℚ) := by
    refine Infinite.of_injective
      (fun q : ℚ => ⟨Matrix.transvection (0 : Fin 4) 1 q,
        Matrix.det_transvection_of_ne (i := (0 : Fin 4)) (j := 1) (by decide) q⟩) ?_
    intro q₁ q₂ h
    have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simpa [Matrix.transvection] using h01
  exact not_finite (Matrix.SpecialLinearGroup (Fin 4) ℚ)
