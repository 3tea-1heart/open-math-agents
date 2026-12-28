import OMAStatements.S_mo_362312_c2

namespace OMA.P_mo_362312_c2

open OMA.S_mo_362312_c2 Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma rho_le (v : E → ℝ) (hv : Continuous v) (h1 : ∀ x, 1 ≤ v x) (x y : E) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, v (AffineMap.lineMap x y t) ≤ M) :
    rho v x y ≤ M * ‖y - x‖ := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => AffineMap.lineMap x y t) := by
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun t : ℝ => AffineMap.lineMap x y t) (Icc 0 1) t = y - x := fun t ht =>
    (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc one_pos t ht)
  have hlen : weightedLength v (fun t : ℝ => AffineMap.lineMap x y t) ≤ M * ‖y - x‖ := by
    have e : weightedLength v (fun t : ℝ => AffineMap.lineMap x y t)
        = ∫ t in (0 : ℝ)..1, v (AffineMap.lineMap x y t) * ‖y - x‖ := by
      unfold weightedLength
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [hd t ht]
    rw [e]
    calc _ ≤ ∫ t in (0 : ℝ)..1, M * ‖y - x‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ (by simp) fun t ht => ?_
          · exact ((hv.comp hc.continuous).mul continuous_const).intervalIntegrable _ _
          · exact mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)
      _ = _ := by simp
  have hbdd : BddBelow {L : ℝ | ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
      L = weightedLength v c} := by
    refine ⟨0, ?_⟩
    rintro L ⟨c, -, -, -, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      mul_nonneg (zero_le_one.trans (h1 _)) (norm_nonneg _)
  have hle : rho v x y ≤ weightedLength v (fun t : ℝ => AffineMap.lineMap x y t) :=
    csInf_le hbdd ⟨_, hc.contDiffOn, by simp, by simp, rfl⟩
  exact hle.trans hlen

end OMA.P_mo_362312_c2

open OMA.S_mo_362312_c2 OMA.P_mo_362312_c2 Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_362312_c2.main := by
  intro E _ _ _ v v₁ v₂ c₁ θ δ β f hv h1 _ _ _ _ _ _ _ _ _ _ _ hδ hβ hf _ hL x
  have hK : 0 < 1 / δ + β := by positivity
  have key : ∀ M > v x, ‖fderiv ℝ f x‖ ≤ (1 / δ + β) * M := by
    intro M hM
    have hM0 : 0 ≤ M := by linarith [h1 x]
    refine (hf x).hasFDerivAt.le_of_lip' (by positivity) ?_
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      (hv.continuousAt.eventually (gt_mem_nhds hM) : ∀ᶠ y in nhds x, v y < M)
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hρ : rho v y x ≤ M * ‖y - x‖ := by
      rw [norm_sub_rev]
      refine rho_le v hv h1 y x M fun t ht => (hb _ ?_).le
      exact (convex_ball x r).lineMap_mem hy (Metric.mem_ball_self hr) ht
    calc ‖f y - f x‖ ≤ dist4 v δ β y x := hL y x
      _ ≤ rho v y x / δ + β * rho v y x := by
          unfold dist4; gcongr; exact min_le_right _ _
      _ = (1 / δ + β) * rho v y x := by ring
      _ ≤ (1 / δ + β) * (M * ‖y - x‖) := by gcongr
      _ = _ := by ring
  rw [← div_le_iff₀' hK]
  exact le_of_forall_gt_imp_ge_of_dense fun M hM => (div_le_iff₀' hK).2 (key M hM)
