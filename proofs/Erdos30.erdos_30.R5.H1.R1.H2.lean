import OMAReductions.R_Erdos30_erdos_30_R5_H1_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R5_H1_R1.H2 := by
  unfold OMA.R_Erdos30_erdos_30_R5_H1_R1.H2
  intro ε hε h1
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hh : Erdos30.h N ≤ N := by
    unfold Erdos30.h Finset.maxSidonSubsetCard
    apply Finset.sup_le
    intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    simpa using Finset.card_le_card hB.1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N:ℝ) ≤ (N:ℝ) ^ ε := by simpa using Real.rpow_le_rpow_of_exponent_le hN1 h1.le
  have hs := Real.sqrt_nonneg (N:ℝ)
  have h3 : (Erdos30.h N : ℝ) ≤ N := by exact_mod_cast hh
  linarith
