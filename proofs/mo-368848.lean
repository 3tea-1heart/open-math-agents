import OMAStatements.S_mo_368848
import Mathlib
open Cardinal FirstOrder
 theorem OMA.solution : type_of% @OMA.S_mo_368848.main := by
  intro L T h
  rintro ⟨M, hM⟩
  let κ := max (2 ^ Cardinal.mk M) (max L.card ℵ₀)
  have hinf : ℵ₀ ≤ κ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlang : L.card ≤ κ := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨N, hN⟩ := T.exists_model_card_eq h κ hinf (by simpa using hlang)
  obtain ⟨e⟩ := hM N
  have hle : Cardinal.mk N ≤ Cardinal.mk M := Cardinal.mk_le_of_injective e.injective
  rw [hN] at hle
  exact (not_le_of_gt (Cardinal.cantor (Cardinal.mk M))) ((le_max_left _ _).trans hle)
