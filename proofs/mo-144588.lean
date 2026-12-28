import OMAStatements.S_mo_144588

open OMA.S_mo_144588

theorem OMA.solution : type_of% @OMA.S_mo_144588.main := by
  intro R D
  have hrr := R.rr D
  have hnn := R.l_nonneg (R.dual D)
  have hd := R.deg_dual D
  refine ⟨by omega, fun h => by omega, by omega⟩
