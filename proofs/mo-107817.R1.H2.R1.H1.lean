import OMAReductions.R_mo_107817_R1_H2_R1

-- Step mo-107817.R1.H2.R1.H1: hypothesis H1 of reduction mo-107817.R1.H2.R1
-- Credit: @chrisneeley

open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_107817_R1_H2_R1.H1 := by
  intro V _ _ _ b A hA x
  rw [← b.sum_sq_inner_right (A x), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ⟪b j, A x⟫ = ⟪A (b j), x⟫ := by
    rw [real_inner_comm, hA, real_inner_comm]
  rw [h1, ← mul_pow]
  have h2 := abs_real_inner_le_norm (A (b j)) x
  calc ⟪A (b j), x⟫ ^ 2 = |⟪A (b j), x⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖A (b j)‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
