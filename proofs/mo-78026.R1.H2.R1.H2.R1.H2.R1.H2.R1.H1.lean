import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @inho6019-star
-- Source: https://mathoverflow.net/questions/78026
-- Adapted from openai/math (25d68c07) and sphere-eversion (9c53f91e), Apache-2.0.
theorem OMA.solution : OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n P ε τ G hG φ K s c C D J hC hD hJ q m
  exact c.residualFactor_eq_residualProfile hC hD hJ q m
