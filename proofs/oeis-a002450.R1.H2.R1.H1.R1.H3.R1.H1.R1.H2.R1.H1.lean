import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 262144 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
