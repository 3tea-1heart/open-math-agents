import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The lower bound on k requires at least fourteen vertices in this
branch of the bipartite reduction.
-/

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro V _ G _ k small hk large
  have lower : 14 ≤ Fintype.card V := (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hk) 6).trans large
  exact (absurd (lower.trans small) (by decide))
