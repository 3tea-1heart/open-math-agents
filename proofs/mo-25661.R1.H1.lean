import OMAReductions.R_mo_25661_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_25661_R1.H1 := by
  intro t m _ hm hle k hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hne : (Finset.range (m - 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  have hterm : ∀ a ∈ Finset.range (m - 1),
      Real.rpow ((a : ℝ) + 1) k < Real.rpow (m : ℝ) k := by
    intro a ha
    rw [Finset.mem_range] at ha
    have ha_lt : (a : ℝ) + 1 < (m : ℝ) := by
      have : a + 1 < m := by omega
      exact_mod_cast this
    exact Real.rpow_lt_rpow (by positivity) ha_lt hk_pos
  have hsum_lt : (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) <
      ((m - 1 : ℕ) : ℝ) * Real.rpow (m : ℝ) k := by
    calc (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k)
        < ∑ _a ∈ Finset.range (m - 1), Real.rpow (m : ℝ) k :=
          Finset.sum_lt_sum_of_nonempty hne hterm
      _ = ((m - 1 : ℕ) : ℝ) * Real.rpow (m : ℝ) k := by simp
  have hmt : ((m - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
    have : m - 1 ≤ t := by omega
    exact_mod_cast this
  have hmk_nonneg : (0 : ℝ) ≤ Real.rpow (m : ℝ) k := Real.rpow_nonneg (by positivity) k
  exact lt_of_lt_of_le hsum_lt (mul_le_mul_of_nonneg_right hmt hmk_nonneg)
