import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1

-- Credit: @csjune

theorem OMA.solution : OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1.H1 := by
  intro k p hk _ hlo hp he _ hqr _
  have cover : ∀ t ∈ List.range' 51 100, t.Prime →
      ∃ q ∈ [3, 5, 7, 13], q < t ∧ q.Prime ∧ (2*t-q).Prime := by
    decide +kernel
  obtain ⟨q, _, hq, h, g⟩ := cover p (List.mem_range'_1.mpr (by omega)) hp
  refine (hqr q (2*p-q) 0 0 h g (by omega) ?_).elim
  simp only [pow_zero, one_mul]
  omega
