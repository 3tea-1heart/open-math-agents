import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H2_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([3711, 4187, 4735, 5223, 5503, 5999, 6255, 6555, 7015, 7295, 7579] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
