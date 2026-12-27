import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
-- Source: https://oeis.org/A002450
-- Credit: @Dugongue (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 262144 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
