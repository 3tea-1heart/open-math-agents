import OMAStatements.S_mo_437955
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_437955.main := by
  intro V _ _ B v hB
  have hval : B ((2 / B v v) • v) ((2 / B v v) • v) = 4 / B v v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hB]
    ring
  rw [hval, smul_smul]
  have hscal : (2 / (4 / B v v)) * (2 / B v v) = 1 := by
    field_simp [hB]
    ring
  rw [hscal, one_smul]
