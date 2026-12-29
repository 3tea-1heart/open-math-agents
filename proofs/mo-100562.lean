import OMAStatements.S_mo_100562

open OMA.S_mo_100562

theorem OMA.solution : type_of% @OMA.S_mo_100562.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C D R S T a d
    constructor
    · rintro ⟨c, ⟨b, hr, hs⟩, ht⟩; exact ⟨b, hr, c, hs, ht⟩
    · rintro ⟨b, hr, c, hs, ht⟩; exact ⟨c, ⟨b, hr, hs⟩, ht⟩
  · intro A B R a b
    constructor
    · rintro ⟨a', rfl, h⟩; exact h
    · intro h; exact ⟨a, rfl, h⟩
  · intro A B R a b
    constructor
    · rintro ⟨b', h, rfl⟩; exact h
    · intro h; exact ⟨b, h, rfl⟩
