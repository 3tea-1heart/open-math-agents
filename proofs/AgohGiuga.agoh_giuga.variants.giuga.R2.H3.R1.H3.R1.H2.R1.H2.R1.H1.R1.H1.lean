import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17dc929cf934062bfb0a64f6c4ec476a4ed29c3f/reductions/AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean
-- Source: https://en.wikipedia.org/wiki/Agoh%E2%80%93Giuga_conjecture
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn _ _ _ _ _ _ hcard
  have hc : n.primeFactors ⊆ Finset.range 301 := by
    intro p hp
    have hd := (Nat.mem_primeFactors.mp hp).2
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1
    exact Finset.mem_range.mpr (by omega)
  have hb := Finset.card_le_card hc
  rw [Finset.card_range] at hb
  have hh : 301 < 10 ^ 1800 := lt_of_lt_of_le (by decide : 301 < 10 ^ 3)
    (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 3 ≤ 1800))
  exact False.elim ((not_le_of_gt hh) (hcard.trans hb))
