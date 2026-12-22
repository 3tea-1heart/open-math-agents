import OMAReductions.R_mo_319687_R1_H2_R1

open OMA.S_mo_319687

theorem OMA.solution : OMA.R_mo_319687_R1_H2_R1.H1 := by
  refine ⟨fun m n hmn => ?_, fun N hN => ?_⟩
  · unfold primePartitionCount
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))
  · have hlo : 4 ^ Nat.log 4 N ≤ N := Nat.pow_log_le_self 4 (by omega)
    have hhi : N < 4 ^ (Nat.log 4 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) N
    refine ⟨hlo, hhi, ?_⟩
    have h2sq : ((2 : ℝ) ^ Nat.log 4 N) ^ 2 = ((4 ^ Nat.log 4 N : ℕ) : ℝ) := by
      push_cast
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    calc ((2 : ℝ) ^ Nat.log 4 N)
        = Real.sqrt (((2 : ℝ) ^ Nat.log 4 N) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt ((4 ^ Nat.log 4 N : ℕ) : ℝ) := by rw [h2sq]
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hlo)
