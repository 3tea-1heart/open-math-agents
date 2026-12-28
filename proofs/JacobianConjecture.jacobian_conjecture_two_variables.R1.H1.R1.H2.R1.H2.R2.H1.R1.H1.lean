import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-!
# Proof of JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1

Closes the empty branch where a field `K` of characteristic zero is assumed
finite (`CharZero` implies `Infinite`, contradicting `Finite K`).
-/

namespace OMA.P_Jacobian_two_vars_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1

theorem main : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro K _ _ _ _ _
  exact False.elim (not_finite K)

end OMA.P_Jacobian_two_vars_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2_H1_R1.H1 :=
  OMA.P_Jacobian_two_vars_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1.main
