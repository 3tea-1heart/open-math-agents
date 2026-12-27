import OMAStatements.S_mo_230018

theorem OMA.solution : type_of% @OMA.S_mo_230018.main := by
  intro t
  have ha := t.ha
  have hb := t.hb
  have hs := t.hsum
  omega
