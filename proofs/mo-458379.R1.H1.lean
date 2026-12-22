import OMAReductions.R_mo_458379_R1


theorem OMA.solution : OMA.R_mo_458379_R1.H1 := by
  rintro M _ ⟨x₀, hx₀⟩
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun f _ => ⟨x₀, hx₀ (f x₀)⟩⟩
