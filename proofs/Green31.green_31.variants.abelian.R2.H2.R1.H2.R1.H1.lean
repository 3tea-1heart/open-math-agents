import OMAReductions.R_Green31_green_31_variants_abelian_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R2_H2_R1_H2_R1.H1 := by
  intro G _ _ r d hG hd _ h
  have hp : 0 < ∏ i, (d i + 1) / 2 :=
    Finset.prod_pos fun i _ => by have := hd i; omega
  exfalso
  omega
