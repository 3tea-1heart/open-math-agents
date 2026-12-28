import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1

/-!
# Proof of opg-caccetta-haggkvist-conjecture.R2.H2.R2.H2.R1.H1

Closes the empty lower branch `Fintype.card V <= 10`, `2 <= r`, and
`5 * r < Fintype.card V` by `omega`.
-/

namespace OMA.P_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1_H1

theorem main : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1.H1 := by
  intro V _ _ G _ r hle hr _ _ hgt
  omega

end OMA.P_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1.H1 :=
  OMA.P_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1_H1.main
