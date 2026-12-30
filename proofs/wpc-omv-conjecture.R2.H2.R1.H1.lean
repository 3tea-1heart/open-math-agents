import OMAReductions.R_wpc_omv_conjecture_R2_H2_R1

/-!
# Proof of wpc-omv-conjecture.R2.H2.R1.H1

Closes the empty branch `eps <= 0` and `0 < eps` by `linarith`.
-/

namespace OMA.P_wpc_omv_conjecture_R2_H2_R1_H1

theorem main : OMA.R_wpc_omv_conjecture_R2_H2_R1.H1 := by
  intro ε hle hgt
  linarith

end OMA.P_wpc_omv_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R2_H2_R1.H1 :=
  OMA.P_wpc_omv_conjecture_R2_H2_R1_H1.main
