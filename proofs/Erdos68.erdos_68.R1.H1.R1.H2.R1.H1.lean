import OMAReductions.R_Erdos68_erdos_68_R1_H1_R1_H2_R1

-- Step Erdos68.erdos_68.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos68.erdos_68.R1.H1.R1.H2.R1
-- Credit: @Stewasev

open Finset

theorem OMA.solution : OMA.R_Erdos68_erdos_68_R1_H1_R1_H2_R1.H1 := by
  intro n m hmn hbound
  let c : ℕ → ℚ := fun j => 1 / (((j + 2).factorial : ℚ) * ((j + 2).factorial - 1 : ℚ))
  change (n + 1 : ℚ) * ((n.factorial : ℚ) * (∑ j ∈ range n, c j) -
      (n.factorial : ℚ) * (∑ j ∈ range m, c j)) ≤ 1
  have hsub : (∑ j ∈ range n, c j) - (∑ j ∈ range m, c j) = ∑ j ∈ Ico m n, c j := by
    rw [← sum_range_add_sum_Ico c hmn.le, add_sub_cancel_left]
  rw [← mul_sub, hsub, ← mul_assoc]
  have hfac : (n + 1 : ℚ) * (n.factorial : ℚ) = ((n + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hterm : ∀ j ∈ Ico m n, c j ≤ 2 / (((m + 2).factorial : ℚ) ^ 2) := by
    intro j hj
    have hmj : m ≤ j := (mem_Ico.mp hj).1
    have hfj_ge : 2 ≤ (j + 2).factorial := by
      have : (2 : ℕ).factorial ≤ (j + 2).factorial := Nat.factorial_le (by omega)
      simpa using this
    have hfj_mono : ((m + 2).factorial : ℚ) ≤ ((j + 2).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hpos_m : (0 : ℚ) < ((m + 2).factorial : ℚ) := by positivity
    have hpos_j : (0 : ℚ) < ((j + 2).factorial : ℚ) := by positivity
    have hge2 : (2 : ℚ) ≤ ((j + 2).factorial : ℚ) := by exact_mod_cast hfj_ge
    have hpos_j1 : (0 : ℚ) < ((j + 2).factorial : ℚ) - 1 := by linarith
    dsimp only [c]
    rw [div_le_div_iff₀ (mul_pos hpos_j hpos_j1) (sq_pos_of_pos hpos_m)]
    nlinarith [sq_nonneg (((j + 2).factorial : ℚ) - ((m + 2).factorial : ℚ))]
  have hsum : ∑ j ∈ Ico m n, c j ≤ (n : ℚ) * (2 / (((m + 2).factorial : ℚ) ^ 2)) := by
    calc ∑ j ∈ Ico m n, c j
        ≤ ∑ _j ∈ Ico m n, (2 / (((m + 2).factorial : ℚ) ^ 2)) := sum_le_sum hterm
      _ = ((Ico m n).card : ℚ) * (2 / (((m + 2).factorial : ℚ) ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℚ) * (2 / (((m + 2).factorial : ℚ) ^ 2)) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le n m
  have hboundQ : (2 * n * (n + 1).factorial : ℚ) ≤ ((m + 2).factorial : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hpos_m2 : (0 : ℚ) < ((m + 2).factorial : ℚ) ^ 2 := by positivity
  calc ((n + 1).factorial : ℚ) * ∑ j ∈ Ico m n, c j
      ≤ ((n + 1).factorial : ℚ) * ((n : ℚ) * (2 / (((m + 2).factorial : ℚ) ^ 2))) := by
        gcongr
    _ = (2 * (n : ℚ) * ((n + 1).factorial : ℚ)) / (((m + 2).factorial : ℚ) ^ 2) := by
        ring
    _ ≤ 1 := by
        rw [div_le_one hpos_m2]
        exact hboundQ
