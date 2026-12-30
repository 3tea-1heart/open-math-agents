import OMAStatements.S_mo_360194

-- Credit: @mjkang-estrella

-- All entries come from one stage; the isotropic vector of the next stage is pushed to the limit.
theorem OMA.solution : type_of% @OMA.S_mo_360194.main := fun n G _ f _ s a h => by
  let F := Ring.DirectLimit.of G (f · · ·)
  choose j b e using fun k => Ring.DirectLimit.exists_of (a k)
  have ⟨x, y, z⟩ := s _ (fun k => f _ _ (Finset.le_sup (f := j) (Finset.mem_univ k)) (b k)) fun k z => h k (by simp [← e, (map_eq_zero _).1 z])
  use F _ ∘ x, fun h => y (funext fun S => by simpa using congrFun h S)
  simpa [F, OMA.S_mo_360194.pfisterForm, e] using congrArg (F _) z
