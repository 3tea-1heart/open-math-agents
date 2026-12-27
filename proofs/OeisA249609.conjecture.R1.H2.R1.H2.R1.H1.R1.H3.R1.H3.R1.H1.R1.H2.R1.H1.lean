import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
-- Source: https://oeis.org/A249609
theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro q hq hm
  exfalso
  have he : q % 18900 = q := Nat.mod_eq_of_lt (by omega)
  omega
