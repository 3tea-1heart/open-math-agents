import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2_H3_R1

-- Step Erdos723.erdos_723.variants.leq_11.R2.H3.R1.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R2.H3.R1
-- Credit: @koganei
-- H1 := ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L], Fintype.card P ≤ 10 → ∀ pp : ProjectivePlane P L, pp.order = 10 → False

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2_H3_R1.H1 := by
  intro P L _ _ _ hP pp ho
  have h := Configuration.ProjectivePlane.card_points P L
  rw [ho] at h
  omega

