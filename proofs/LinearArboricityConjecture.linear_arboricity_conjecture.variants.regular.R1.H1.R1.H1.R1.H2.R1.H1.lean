import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The regular case at k at least five requires eleven or more vertices.
-/

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro W _ _ H _ k small hk large
  have lower : 11 ≤ Fintype.card W := (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) 1).trans large
  exact (absurd (lower.trans small) (by decide))
