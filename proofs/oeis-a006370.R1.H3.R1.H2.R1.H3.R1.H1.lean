import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H3_R1
-- Source: https://oeis.org/A006370
-- Credit: @stoyanov-x (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro n hn hm
  exfalso
  have he : n % 8192 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] : List ℕ), 300 < x := by decide
  have := hb n hm
  omega
