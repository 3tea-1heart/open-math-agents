import OMAStatements.S_mo_333085

theorem OMA.solution : type_of% @OMA.S_mo_333085.main := by
  refine ⟨?_, ?_⟩
  · intro A B C f g hf hg x y h
    exact hf x y (hg (f x) (f y) h)
  · intro dimC dimS h1 h2
    omega
