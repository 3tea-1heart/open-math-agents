import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/

theorem OMA.solution : OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ _ _ _ g
  obtain ⟨F, hFsm, hFiso⟩ := OAI.ClosedSurfaceR4.FiniteOrderSmoothing.smooth_isometric_immersion g
  refine ⟨F, hFsm, fun p v w hvw => ?_, hFiso⟩
  have h0 : mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hg0 : g.inner p (v - w) (v - w) = 0 := by
    rw [← hFiso p (v - w) (v - w), h0]; change @inner ℝ OMA.S_mo_78026.Space _ 0 0 = 0; simp
  by_contra hne
  exact ne_of_gt (g.pos p (v - w) (sub_ne_zero.mpr hne)) hg0
