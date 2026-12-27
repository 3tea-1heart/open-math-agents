import OMAReductions.R_oeis_a002450_R1_H2_R1_H3_R1_H3_R1_H2_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([9679, 9883, 9887, 9935, 10143, 10151, 10399, 10407, 10447, 10655, 10687, 10703] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
