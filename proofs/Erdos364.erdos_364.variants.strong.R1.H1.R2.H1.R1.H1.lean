import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H1_R2_H1_R1

/-! The case r ≤ 0 is vacuous: h / w is positive whenever 0 < h and h < w. -/

-- Credit: @AIandLabor
theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2_H1_R1.H1 := by
  intro r hr
  refine ⟨0, ?_⟩
  intro a h w hh hhw _ _ _ _ hratio
  exfalso
  have hw : 0 < w := lt_trans hh hhw
  have hpos : (0 : ℚ) < (h : ℚ) / w := by
    apply div_pos
    · exact_mod_cast hh
    · exact_mod_cast hw
  rw [hratio] at hpos
  linarith
