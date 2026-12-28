import OMAReductions.R_oeis_a006370_R1_H3_R1_H2_R1_H4_R1
-- Source: https://oeis.org/A006370
-- Credit: @stoyanov-x (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro n hn hm
  exfalso
  have he : n % 8192 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([6427, 6555, 6811, 6907, 6939, 7163, 7195, 7323, 7419, 7451, 7579, 7707, 7835, 7931, 7963, 8027, 8187] : List ℕ), 300 < x := by decide
  have := hb n hm
  omega
