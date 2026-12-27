import OMAStatements.S_mo_508589

-- Both adjoints are composites of linear equivalences (duals of pd and tn, and the double dual).
theorem OMA.solution : type_of% @OMA.S_mo_508589.main :=
  ⟨by omega, fun K A B D _ _ _ _ _ _ _ _ _ _ t p =>
  have h := (t ≪≫ₗ p.dualMap).bijective
  have i := (p ≪≫ₗ Module.evalEquiv K B ≪≫ₗ t.dualMap).bijective
  ⟨h, i, fun _ j => h.1 (by ext d; simpa using j d), fun _ j => i.1 (by ext d; simpa using j d)⟩⟩
