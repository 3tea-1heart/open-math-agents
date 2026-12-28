import OMAStatements.S_mo_447504

open OMA.S_mo_447504

theorem OMA.solution : type_of% @OMA.S_mo_447504.main := by
  intro G H W D
  refine ⟨?_, D.actH_one, D.actH_mul⟩
  intro h w hw g
  rw [D.comm g h w, hw g]
