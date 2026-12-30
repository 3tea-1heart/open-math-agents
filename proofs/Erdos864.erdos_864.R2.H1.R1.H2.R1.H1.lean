import OMAReductions.R_Erdos864_erdos_864_R2_H1_R1_H2_R1

/-!
# Proof of `Erdos864.erdos_864.R2.H1.R1.H2.R1.H1`

The hypothesis `H1` assumes both `ε < 0` and `0 < ε` for a real number `ε`,
which is contradictory by strict order asymmetry (`lt_asymm`).
-/

theorem OMA.solution : OMA.R_Erdos864_erdos_864_R2_H1_R1_H2_R1.H1 := by
  intro ε hneg hpos
  exact absurd hpos (lt_asymm hneg)
