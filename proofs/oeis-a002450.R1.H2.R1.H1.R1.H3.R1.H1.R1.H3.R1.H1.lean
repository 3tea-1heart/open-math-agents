import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 262144 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
