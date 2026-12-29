import OMAStatements.S_mo_364992

open OMA.S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hrad : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hsq : Real.sqrt (1 - d ^ 2 / 4) ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt hrad.le
  refine ⟨Real.sqrt_pos.mpr hrad, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = d / 2 := by nlinarith
    subst hx
    have hy2 : y ^ 2 = Real.sqrt (1 - d ^ 2 / 4) ^ 2 := by linarith
    exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hy2⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> constructor <;> nlinarith
