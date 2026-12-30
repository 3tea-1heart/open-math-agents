import OMAReductions.R_oeis_a191355_R1_H2_R1_H2_R1

-- Credit: @parton69
-- Uses: @walterreade, the registered split at 310 in receipt 149499.
-- Source: https://oeis.org/A191355

/-- An integer bounded by 310 cannot have any of the listed decimal prefixes. -/
theorem OMA.solution : OMA.R_oeis_a191355_R1_H2_R1_H2_R1.H1 := by
  intro k _ hupper _ _ hprefix
  have hquot : k / 10 ^ ((Nat.digits 10 k).length - 3) ≤ k :=
    Nat.div_le_self _ _
  rcases hprefix with h | h | h <;> omega
