import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
A triangle-free graph with at least 66 edges has at least 17 vertices,
by the two-part case of the Turán bound. No enumeration is needed.
-/

open SimpleGraph

private theorem order_bound {V : Type} [Fintype V] (M : SimpleGraph V)
    [DecidableRel M.Adj] (free : M.CliqueFree 3) (many : 66 ≤ M.edgeFinset.card) :
    17 ≤ Fintype.card V := by
  have bound := CliqueFree.card_edgeFinset_le (r := 2) free
  dsimp only at bound
  rw [Nat.choose_eq_zero_of_lt (Nat.mod_lt (Fintype.card V) (by decide : 0 < 2))] at bound
  by_contra! small
  have square : Fintype.card V ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ M _ small _ free _ _ many
  exact absurd ((order_bound M free many).trans small) (by decide)
