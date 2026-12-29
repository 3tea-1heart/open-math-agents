import OMAStatements.S_mo_467040

open OMA.S_mo_467040

theorem OMA.solution : type_of% @OMA.S_mo_467040.main := by
  intro R C
  have hmul : ∀ f g P, basicOpen C (C.mul f g) P ↔ basicOpen C f P ∧ basicOpen C g P := by
    intro f g P
    constructor
    · rintro ⟨hP, hfg⟩
      refine ⟨⟨hP, ?_⟩, ⟨hP, ?_⟩⟩
      · intro hf
        exact hfg (hP.2.2.2.2.2 f g hf)
      · intro hg
        have : P (C.mul g f) := hP.2.2.2.2.2 g f hg
        rw [C.mul_comm] at this
        exact hfg this
    · rintro ⟨⟨hP, hf⟩, ⟨_, hg⟩⟩
      refine ⟨hP, ?_⟩
      intro hfg
      rcases hP.2.2.2.2.1 f g hfg with h | h
      · exact hf h
      · exact hg h
  refine ⟨?_, ?_, hmul, ?_, ?_⟩
  · intro P
    constructor
    · exact fun h => h.1
    · intro hP
      exact ⟨hP, hP.2.1⟩
  · intro P ⟨hP, h0⟩
    exact h0 hP.1
  · intro f n P hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        change basicOpen C (C.mul f C.one) P ↔ basicOpen C f P
        rw [C.mul_comm, C.one_mul]
      | succ m =>
        change basicOpen C (C.mul f (pow C f (m + 1))) P ↔ basicOpen C f P
        rw [hmul, ih (Nat.succ_le_succ (Nat.zero_le m))]
        exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  · intro f g P ⟨hP, hfg⟩
    by_cases hf : P f
    · right
      refine ⟨hP, ?_⟩
      intro hg
      exact hfg (hP.2.2.1 f g hf hg)
    · left
      exact ⟨hP, hf⟩
