import OMAReductions.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1_H4_R1

-- Credit: @SultanovIlnur
-- Step oeis-a002450.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1: vacuous. The residue n % M is at most n, which is below every entry of the residue list.

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro n _ a _ b
  have key : ∀ x ∈ ([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ), 301 < x := by decide +kernel
  exact absurd ((Nat.mod_le _ _).trans a) (Nat.not_le.mpr (key _ b))
