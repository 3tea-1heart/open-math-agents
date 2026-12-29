import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Trim an independent remainder to the largest size permitted by the complement bound. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G R h q k b
  dsimp only
  intro capacity bound I hIR hI
  let j := max (h-q) (R.ncard-I.ncard)
  have hcard : I.ncard ≤ R.ncard := Set.ncard_le_ncard hIR
  have hj : j ≤ R.ncard := by dsimp [j]; omega
  have htake : R.ncard-j ≤ I.ncard := by dsimp [j]; omega
  obtain ⟨D, hDI, hD⟩ := Set.exists_subset_card_eq htake
  have hremove : R.ncard-D.ncard = j := by omega
  have hsize : h ≤ q+(R.ncard-D.ncard) := by rw [hremove]; dsimp [j]; omega
  have hno : (G.induce D).edgeSet = ∅ := by
    rw [SimpleGraph.edgeSet_eq_empty]
    apply le_antisymm _ bot_le
    intro x y hadj
    exact (hI (hDI x.property) (hDI y.property)
      (fun hxy => hadj.ne (Subtype.ext hxy)) hadj).elim
  simpa only [hremove, hno, Set.ncard_empty, zero_add] using
    (bound D (hDI.trans hIR) hsize)
