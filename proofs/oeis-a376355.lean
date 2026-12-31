import OMAStatements.S_oeis_a376355

open OMA.S_oeis_a376355

-- Copy the gap from 2273 to 2279 into the block starting at the 2278th
-- triangular number. Crossing the boundary extends the gap by one.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376355.main) := by
  intro h
  have e : Consecutive 1 2598054 2598061 := by unfold Consecutive; decide +kernel
  have t : 7 ∈ ({2,3,4,5,6} : Set ℕ) := h ▸ ⟨_,_,e,rfl⟩
  simp at t
