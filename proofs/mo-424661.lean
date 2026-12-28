import OMAStatements.S_mo_424661

theorem OMA.solution : type_of% @OMA.S_mo_424661.main := by
  intro x hperf
  unfold OMA.S_mo_424661.isPerfect at hperf
  have hab := x.ab_formula
  omega
