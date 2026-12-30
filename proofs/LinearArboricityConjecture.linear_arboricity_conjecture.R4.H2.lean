import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R4

-- Credit: @yi908478-oss
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395022
/- Every simple graph on the empty vertex type is the bottom graph. I use the existing `linear_arboricity_conjecture.variants.bot` from Formal Conjectures for the zero-forest decomposition. -/

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R4.H2 := by
  intro V _ G _ h
  have hg : G = ⊥ := by
    ext v
    exact (h ⟨v⟩).elim
  have hz : LinearArboricityConjecture.linearArboricity G = 0 := by
    rw [hg]
    exact LinearArboricityConjecture.linear_arboricity_conjecture.variants.bot
  rw [hz]
  exact Nat.zero_le _
