import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H2_R1
-- Source: https://oeis.org/A006370
-- Credit: @stoyanov-x (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn hm
  exfalso
  have he : n % 8192 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867] : List ℕ), 300 < x := by decide
  have := hb n hm
  omega
