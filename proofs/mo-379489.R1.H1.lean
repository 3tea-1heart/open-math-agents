import OMAReductions.R_mo_379489_R1

open OMA.S_mo_379489

theorem OMA.solution : OMA.R_mo_379489_R1.H1 := by
  intro n hn x₀ c hc
  ext y
  constructor
  · rintro ⟨⟨u, t⟩, rfl⟩
    dsimp only
    rw [hc u, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hu : ‖(u : Space n)‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp u.property
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    rw [hu, Real.norm_of_nonneg ht0, mul_one]
    exact ht1
  · intro hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    by_cases h0 : y - x₀ = 0
    · have hyx : y = x₀ := sub_eq_zero.mp h0
      subst hyx
      let i₀ : Fin n := ⟨0, by omega⟩
      let u₀ : Direction n := ⟨PiLp.single 2 i₀ (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
        norm_num⟩
      refine ⟨(u₀, ⟨0, by norm_num, by norm_num⟩), ?_⟩
      simp [hc u₀]
    · let r : ℝ := ‖y - x₀‖
      have hr_pos : 0 < r := norm_pos_iff.mpr h0
      let u : Direction n := ⟨r⁻¹ • (y - x₀), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        exact inv_mul_cancel₀ hr_pos.ne'⟩
      refine ⟨(u, ⟨r, hr_pos.le, hy⟩), ?_⟩
      dsimp [u]
      rw [hc u, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
