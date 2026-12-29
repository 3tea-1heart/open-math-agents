import OMAReductions.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1

-- Problem: oeis-a263613.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade, reduction in receipt 150376.
-- Source: https://oeis.org/A263613

/- Even before testing palindromicity, the specified base-four suffix
   forces r + 1 ≥ 3 · 4^5, outside the interval under consideration. -/
theorem OMA.solution : OMA.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r n m hr _ _ _ hm _ _ suffix
  have lower : 1024 ≤ 4 ^ m := Nat.pow_le_pow_right (by decide : 0 < 4) hm
  have upper := Nat.mod_le r (4 ^ (m+1))
  omega
