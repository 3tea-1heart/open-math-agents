import OMAStatements.S_mo_503452

theorem OMA.solution : type_of% @OMA.S_mo_503452.main := by
  intro X f g
  refine ⟨⟨fun x => f.toFun (g.toFun x), fun x => g.invFun (f.invFun x), ?_, ?_⟩, ?_, ?_⟩
  · intro x; rw [f.left_inv, g.left_inv]
  · intro x; rw [g.right_inv, f.right_inv]
  · intro x; rfl
  · exact f.left_inv
