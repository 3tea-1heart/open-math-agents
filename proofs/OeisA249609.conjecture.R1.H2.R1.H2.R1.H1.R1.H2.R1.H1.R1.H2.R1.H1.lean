import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
-- Source: https://oeis.org/A249609
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro q hn hm
  exfalso
  have he : q % 9450 = q := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([1165, 1270, 3055, 3160, 3475, 4945, 5050, 5365, 5575, 7465, 8830, 9145] : List ℕ), 300 < x := by decide
  have := hb q hm
  omega
