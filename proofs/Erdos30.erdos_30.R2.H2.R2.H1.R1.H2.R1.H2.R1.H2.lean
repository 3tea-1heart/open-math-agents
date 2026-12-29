import OMAReductions.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos30.erdos_30.R2.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @koganei
-- H2 := ∀ C : ℝ, 0 < C → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →     C * (p : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ^ ((7 : ℝ) / 12)

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro C hC
  refine ⟨⌈C ^ ((120:ℝ)/7)⌉₊ + 1, fun p _ hp => ?_⟩
  have hp0 : (0:ℝ) < p := by
    have : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    linarith
  have hge : C ^ ((120:ℝ)/7) ≤ p := by
    have h1 := Nat.le_ceil (C ^ ((120:ℝ)/7))
    have h2 : ((⌈C ^ ((120:ℝ)/7)⌉₊ : ℕ) : ℝ) ≤ p := by
      exact_mod_cast (by omega : ⌈C ^ ((120:ℝ)/7)⌉₊ ≤ p)
    linarith
  have hC' : C ≤ (p:ℝ) ^ ((7:ℝ)/120) := by
    calc C = (C ^ ((120:ℝ)/7)) ^ ((7:ℝ)/120) := by
            rw [← Real.rpow_mul hC.le]; norm_num
      _ ≤ (p:ℝ) ^ ((7:ℝ)/120) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
  calc C * (p:ℝ) ^ ((21:ℝ)/40) ≤ (p:ℝ) ^ ((7:ℝ)/120) * (p:ℝ) ^ ((21:ℝ)/40) :=
        mul_le_mul_of_nonneg_right hC' (by positivity)
    _ = (p:ℝ) ^ ((7:ℝ)/12) := by rw [← Real.rpow_add hp0]; norm_num

