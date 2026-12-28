import OMAStatements.S_mo_354103

theorem OMA.solution : type_of% @OMA.S_mo_354103.main := by
  intro X Y H hid hcomp
  refine ⟨?_, ?_⟩
  · intro f
    exact ⟨fun x => x, hid, fun _ => rfl⟩
  · intro f g h ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
    exact ⟨fun x => φ (ψ x), hcomp φ ψ hφ hψ, fun x => (hf (ψ x)).trans (hg x)⟩
