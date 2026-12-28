import OMAReductions.R_Erdos30_erdos_30_R5_H2_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R5_H2_R1.H2 := by
  unfold OMA.R_Erdos30_erdos_30_R5_H2_R1.H2
  intro ε hε h1
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N:ℝ) ≤ (N:ℝ) ^ ε := by simpa using Real.rpow_le_rpow_of_exponent_le hN1 h1.le
  have hs : Real.sqrt (N:ℝ) ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h3 : (0:ℝ) ≤ (Erdos30.h N : ℝ) := Nat.cast_nonneg _
  linarith
