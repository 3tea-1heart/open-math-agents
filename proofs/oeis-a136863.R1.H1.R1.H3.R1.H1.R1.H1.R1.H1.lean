import OMAReductions.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Problem: oeis-a136863.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @parton69
-- Uses: @walterreade, the split at 300, receipt 147947.
-- Source: https://oeis.org/A136863

/- Any prefix equal to 10 forces v ≥ 10. But the last three digits
   determine v outright when v is below 1000, and here they give 1. -/

theorem OMA.solution : OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro v j k t hsmall hr _ hp
  rw [Nat.mod_eq_of_lt (by omega : v < 1000)] at hr
  have lower := Nat.div_le_self v (10 ^ j)
  omega
