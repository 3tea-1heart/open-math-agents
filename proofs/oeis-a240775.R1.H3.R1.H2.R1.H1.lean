import OMAReductions.R_oeis_a240775_R1_H3_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a240775_R1_H3_R1_H2_R1.H1 := by
  intro p lo hi hp residues
  rw [Nat.mod_eq_of_lt (show p < 840 by omega)] at residues
  have cases : p = 361 ∨ p = 529 := by omega
  rcases cases with rfl | rfl
  · exact (Nat.not_prime_mul (a := 19) (b := 19) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_mul (a := 23) (b := 23) (by decide) (by decide) hp).elim
