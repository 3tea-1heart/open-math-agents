import OMAReductions.R_ABC_abc_variants_quality_R2_H2_R1

theorem OMA.solution : OMA.R_ABC_abc_variants_quality_R2_H2_R1.H1 := by
  intro ε hle hpos
  exact (not_lt_of_ge hle hpos).elim
