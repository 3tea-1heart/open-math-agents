import OMAReductions.R_oeis_a007850_R1_H3_R1_H2_R1

-- Source: https://oeis.org/A007850
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fae8c01f53a7ca66a6b6a7ede15541a3e4ff15e/reductions/oeis-a007850.R1.H3.R1.H2.R1.lean
theorem OMA.solution : OMA.R_oeis_a007850_R1_H3_R1_H2_R1.H1 := by
  intro n hn _ _ _ hcard
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    simp at hcard
  have hsub : n.primeFactors ⊆ Finset.range 301 := by
    intro p hp
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
    exact Finset.mem_range.mpr (by omega)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  omega
