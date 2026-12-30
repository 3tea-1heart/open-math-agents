import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R1_H2_R1

/-!
# Proof of opg-jorgensens-conjecture.R1.H2.R1.H2.R1.H1

Closes the empty lower branch `Fintype.card V <= 10` and `11 <= Fintype.card V`
by `omega`.
-/

namespace OMA.P_opg_jorgensens_conjecture_R1_H2_R1_H2_R1_H1

theorem main : OMA.R_opg_jorgensens_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ hle hge
  omega

end OMA.P_opg_jorgensens_conjecture_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_jorgensens_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.P_opg_jorgensens_conjecture_R1_H2_R1_H2_R1_H1.main
