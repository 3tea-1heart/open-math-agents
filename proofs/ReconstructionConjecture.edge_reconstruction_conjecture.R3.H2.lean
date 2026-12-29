import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R3

theorem OMA.solution : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R3.H2 := by
  intro V _ G H _ _ hc
  haveI : IsEmpty V := not_nonempty_iff.mp hc
  exact ⟨⟨Equiv.equivOfIsEmpty V V, fun {a} => IsEmpty.elim ‹IsEmpty V› a⟩⟩
