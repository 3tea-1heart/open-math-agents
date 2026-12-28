import OMAStatements.S_mo_217540

theorem OMA.solution : type_of% @OMA.S_mo_217540.main :=
  fun _ _ _ _ _ _ _ f g =>
    ⟨fun _ _ h => f.inj _ _ (g.inj _ _ h),
     fun x => (g.res_compat (f.map x)).trans (f.res_compat x)⟩
