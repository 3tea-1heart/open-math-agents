import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hn hle _ hm
  have he : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([8283, 8295, 8303, 8319, 8347, 8551, 8603, 8795, 8831, 9051, 9063, 9087, 9307, 9319, 9343, 9371, 9575, 9599, 9819, 9831, 9855, 10075, 10087, 10095, 10111, 10331, 10343, 10351, 10367, 10599, 10651, 10843, 10863, 10879, 11111, 11119, 11135, 11355, 11367, 11375, 11391, 11419, 11623, 11887, 11903] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
