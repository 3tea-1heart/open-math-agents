import OMAReductions.R_aist_complex_grothendieck_constant_R1_H2_R1

theorem OMA.solution : OMA.R_aist_complex_grothendieck_constant_R1_H2_R1.H1 := by
  intro K hle hge _
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith
