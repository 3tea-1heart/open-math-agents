import OMAStatements.S_mo_311149

open OMA.S_mo_311149

theorem OMA.solution : type_of% @OMA.S_mo_311149.main := by
  intro A B mA mB f I ⟨_, hmul⟩ hsurj hI y₁ y₂ ⟨x₁, hx₁, hf₁⟩
  obtain ⟨x₂, hx₂⟩ := hsurj y₂
  exact ⟨mA.mul x₁ x₂, hI x₁ x₂ hx₁, by rw [hmul, hf₁, hx₂]⟩
