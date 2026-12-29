import OMAReductions.R_oeis_a335976_R1_H2_R1_H2_R1


theorem OMA.solution : OMA.R_oeis_a335976_R1_H2_R1_H2_R1.H1 := by
  intro p h41 hm
  exact ⟨by omega, ⟨p / 2, by omega⟩⟩
