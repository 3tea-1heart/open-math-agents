import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H3_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([1903, 1919, 2139, 2151, 2159, 2175, 2407, 2459, 2651, 2671, 2687] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
