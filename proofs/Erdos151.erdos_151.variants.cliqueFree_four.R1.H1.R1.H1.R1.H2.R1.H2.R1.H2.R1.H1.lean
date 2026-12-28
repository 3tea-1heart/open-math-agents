import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Even without the specified order or triangle restrictions, a simple
graph on at most ten vertices cannot realize this edge count.
-/

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ M _ small _ _ _ _ edges
  have upper := M.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_choose 2 small)
  rw [edges] at upper
  exact absurd upper (by decide)
