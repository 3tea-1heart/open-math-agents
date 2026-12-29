import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R4

-- Credit: @yi908478-oss
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395001
/- Both the vertex and edge cardinalities are zero, so the distinct-colour bound `TotalColoringConjecture.totalChromaticNumber_le_card_add_card` from Formal Conjectures suffices. -/

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R4.H2 := by
  intro V _ _ G _ h
  have hg : G = ⊥ := by
    ext v
    exact (h ⟨v⟩).elim
  have hv : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => h ⟨v⟩⟩
  have he : G.edgeSet.ncard = 0 := by simp [hg]
  have hb := TotalColoringConjecture.totalChromaticNumber_le_card_add_card G
  rw [Set.fintypeCard_eq_ncard, he, hv, zero_add] at hb
  exact hb.trans (Nat.zero_le _)
