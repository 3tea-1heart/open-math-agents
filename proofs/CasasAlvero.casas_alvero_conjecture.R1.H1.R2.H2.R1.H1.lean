import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2_H2_R1

/-!
# Proof of CasasAlvero.casas_alvero_conjecture.R1.H1.R2.H2.R1.H1

Closes the empty branch where a field `K` of characteristic zero is assumed
finite (`CharZero` implies `Infinite`, contradicting `Finite K`).
-/

namespace OMA.P_CasasAlvero_R1_H1_R2_H2_R1_H1

theorem main : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro K _ _ _ _ _ _ _
  exact False.elim (not_finite K)

end OMA.P_CasasAlvero_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2_H2_R1.H1 :=
  OMA.P_CasasAlvero_R1_H1_R2_H2_R1_H1.main
