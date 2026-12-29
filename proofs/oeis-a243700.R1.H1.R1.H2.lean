import OMAReductions.R_oeis_a243700_R1_H1_R1

-- Credit: @bdolan02
-- Source: https://oeis.org/A243700
-- @walterreade's split (receipt 151963) of @perturbedmuffin's prefix sum
-- condition. The sequence starts at index 1. In @Dugongue's statement,
-- IsValidA243700 fixes the auxiliary value at index 0, excluding this case.

theorem OMA.solution : OMA.R_oeis_a243700_R1_H1_R1.H2 := by
  intro a hlarge ha
  have hzero : a 0 = 0 := ha.1.1
  rw [hzero] at hlarge
  exact (Nat.not_lt_zero 300 hlarge).elim
