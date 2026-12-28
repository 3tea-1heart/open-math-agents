import OMAStatements.S_mo_72206

open OMA.S_mo_72206

theorem OMA.solution : type_of% @OMA.S_mo_72206.main := by
  intro P p F U V W T hUV hVW hWT s
  rw [F.res_comp hVW hWT s, F.res_comp hUV (p.le_trans V W T hVW hWT) s]
