import OMAStatements.S_mo_328233

open OMA.S_mo_328233

theorem OMA.solution : type_of% @OMA.S_mo_328233.main := by
  intro G R A
  refine ⟨A.act_zero, A.act_one, ?_⟩
  intro x y hx hy g
  rw [A.act_mul g x y, hx g, hy g]
