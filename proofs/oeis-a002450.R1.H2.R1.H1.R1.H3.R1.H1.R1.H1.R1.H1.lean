import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 262144 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
