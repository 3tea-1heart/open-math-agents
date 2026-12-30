import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H4_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([2919, 2927, 2943, 3163, 3175, 3183, 3199, 3227, 3431, 3695, 3711] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
