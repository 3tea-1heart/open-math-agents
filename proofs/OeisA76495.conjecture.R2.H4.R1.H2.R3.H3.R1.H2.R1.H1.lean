import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17dc929cf934062bfb0a64f6c4ec476a4ed29c3f/reductions/OeisA76495.conjecture.R2.H4.R1.H2.R3.H3.R1.H2.R1.lean
-- Source: https://oeis.org/A76495
theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro s hs hh
  have hc : s.primeFactors ⊆ Finset.range 301 := by
    intro p hp
    have hd := (Nat.mem_primeFactors.mp hp).2
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1
    exact Finset.mem_range.mpr (by omega)
  have hb := Finset.card_le_card hc
  rw [Finset.card_range] at hb
  have := hh.2.2.1
  omega
