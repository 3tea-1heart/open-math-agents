import OMAReductions.R_oeis_a227938_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a227938_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a227938_R1_H2_R1_H1_R1.H1
  intro N hN
  refine ⟨302, by omega, ?_⟩
  unfold OMA.S_oeis_a227938.IsSophieGermain
  norm_num
