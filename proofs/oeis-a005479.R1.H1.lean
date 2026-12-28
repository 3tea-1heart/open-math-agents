import OMAReductions.R_oeis_a005479_R1

-- Credit: @ivillar (original proof, PR #10208).
-- Shorter proof: @kaijin7.
open OMA.S_oeis_a005479 in
theorem OMA.solution : OMA.R_oeis_a005479_R1.H1 := by
  constructor <;> intro p hp <;> simp at hp <;> rcases hp with rfl | rfl | rfl
  · exact ⟨⟨4, rfl⟩, by decide, by decide⟩
  · exact ⟨⟨8, rfl⟩, by decide, by decide⟩
  · exact ⟨⟨16, rfl⟩, by norm_num, by decide⟩
  · exact ⟨4, by decide, by decide, rfl, by decide⟩
  · exact ⟨8, by decide, by decide, rfl, by decide⟩
  · exact ⟨16, by decide, by decide, rfl, by norm_num⟩
