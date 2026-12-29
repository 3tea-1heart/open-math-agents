import OMAReductions.R_mo_32785_R1_H1_R1

-- Proof of mo-32785.R1.H1.R1.H2 (pointwise completion of a bounded Cauchy sequence in the dual)
-- Credit: @andreafulcheri

open Filter Topology

theorem OMA.solution : OMA.R_mo_32785_R1_H1_R1.H2 := by
  intro E _ _ u hu hcauchy
  have hex : ∀ x : E, ∃ l : ℝ, Tendsto (fun n => u n x) atTop (𝓝 l) := by
    intro x
    set r : ℝ := max 1 ‖x‖
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)
    have hmem : r⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc r⁻¹ * ‖x‖ ≤ r⁻¹ * r :=
            mul_le_mul_of_nonneg_left (le_max_right 1 ‖x‖) (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy (r⁻¹ • x) hmem)
    refine ⟨r * l, (hl.const_mul r).congr fun n => ?_⟩
    have hsm : r • (r⁻¹ • x) = x := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    calc r * u n (r⁻¹ • x) = u n (r • (r⁻¹ • x)) := by simp [map_smul]
      _ = u n x := by rw [hsm]
  choose v0 hv0 using hex
  have hadd : ∀ x y : E, v0 (x + y) = v0 x + v0 y := fun x y =>
    tendsto_nhds_unique (hv0 (x + y)) (by simpa [map_add] using (hv0 x).add (hv0 y))
  have hsmul : ∀ (c : ℝ) (x : E), v0 (c • x) = c • v0 x := fun c x =>
    tendsto_nhds_unique (hv0 (c • x)) (by simpa [map_smul] using (hv0 x).const_mul c)
  have hbound : ∀ x : E, ‖v0 x‖ ≤ 1 * ‖x‖ := fun x =>
    le_of_tendsto (hv0 x).norm (Eventually.of_forall fun n =>
      ((u n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg x)))
  let v : StrongDual ℝ E :=
    LinearMap.mkContinuous { toFun := v0, map_add' := hadd, map_smul' := hsmul } 1 hbound
  exact ⟨v, LinearMap.mkContinuous_norm_le _ zero_le_one hbound, hv0⟩
