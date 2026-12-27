import OMAStatements.S_mo_217540

open OMA.S_mo_217540

theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro A B C k resA resB resC f g
  refine ⟨?_, ?_⟩
  · intro x y h
    exact f.inj x y (g.inj (f.map x) (f.map y) h)
  · intro x
    rw [g.res_compat, f.res_compat]
