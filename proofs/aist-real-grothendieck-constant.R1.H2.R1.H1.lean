import OMAReductions.R_aist_real_grothendieck_constant_R1_H2_R1

theorem OMA.solution : OMA.R_aist_real_grothendieck_constant_R1_H2_R1.H1 := by
  intro K hK0 hsqrt _
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith
