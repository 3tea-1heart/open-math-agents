import OMAReductions.R_Erdos128_erdos_128_R3_H1_R3_H1_R1

-- Step Erdos128.erdos_128.R3.H1.R3.H1.R1.H1: hypothesis H1 of reduction Erdos128.erdos_128.R3.H1.R3.H1.R1
-- Credit: @cubeysoft

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R3_H1_R1.H1 := by
  rintro V _ G hsmall _ hfour _ _ _ _ _ ⟨k, e, _⟩
  have hsize : 3 * k = Fintype.card V := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e
  have hzero : Fintype.card V = 0 := by
    have hk : k ≤ 3 := by omega
    interval_cases k <;> omega
  have hedges : (G.induce (∅ : Set V)).edgeSet = ∅ := Subsingleton.elim _ _
  exact ⟨∅, by simp [hzero], by simp [hedges]⟩
