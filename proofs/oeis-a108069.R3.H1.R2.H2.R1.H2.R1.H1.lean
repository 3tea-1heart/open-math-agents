import OMAReductions.R_oeis_a108069_R3_H1_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a108069_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro n i₁ j₁ i₂ j₂ i₃ j₃ _ hhi hfac _ _ _ _ _ _ _ _ _
  have h1 : Nat.factorial 6 ≤ Nat.factorial 21 := Nat.factorial_le (by omega)
  have h2 : 600 < Nat.factorial 6 := by decide
  omega
