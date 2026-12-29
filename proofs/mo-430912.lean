import OMAStatements.S_mo_430912
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_430912.main := by
  refine ⟨fun _ => 0, fun _ _ _ => le_rfl, ?_⟩
  rintro ⟨D, E, V, _, _, hsucc, homega, hcard⟩
  have h1 : E (V ((0 : ℕ) : Ordinal)) (V ((0 + 1 : ℕ) : Ordinal)) :=
    (hsucc 0 _).2 (fun y hy => hy)
  have h2 := homega 1 _ h1
  have h3 := hcard Ordinal.omega0 le_rfl
  rw [Cardinal.mk_eq_zero_iff] at h3
  exact h3.false ⟨_, h2⟩
