import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
-- Source: https://oeis.org/A249609
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro q hn hm
  exfalso
  have he : q % 9450 = q := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 5465, 7040, 8195, 8615] : List ℕ), 300 < x := by decide
  have := hb q hm
  omega
