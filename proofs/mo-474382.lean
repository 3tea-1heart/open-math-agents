import OMAStatements.S_mo_474382

/-!
Proof of `mo-474382`: equivalence properties of `BuildingIso` and dimension of `regularTree`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474382.main :=
  ⟨fun B => ⟨OMA.S_mo_474382.isoRefl B⟩,
   fun _ _ ⟨e⟩ => ⟨OMA.S_mo_474382.isoSymm e⟩,
   fun _ _ _ ⟨e1⟩ ⟨e2⟩ => ⟨OMA.S_mo_474382.isoTrans e1 e2⟩,
   fun _ _ ⟨e⟩ => e.dim_eq,
   fun _ => rfl⟩
