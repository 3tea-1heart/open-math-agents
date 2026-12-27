import OMAReductions.R_mo_32785_R1_H1_R1

/-!
# Pointwise completion of a norm-bounded Cauchy sequence of continuous linear functionals

Step `mo-32785.R1.H1.R1.H2`: hypothesis `H2` of reduction `mo-32785.R1.H1.R1`
(credit: `@qixingyiguan` for the parent reduction).

Given `u : ℕ → StrongDual ℝ E` with `‖u n‖ ≤ 1` for all `n` such that `(u n x)` is Cauchy
for every `x` in the closed unit ball `Metric.closedBall (0 : E) 1`, scaling extends the
Cauchy property to all `x : E`. Completeness of `ℝ` yields a pointwise limit `f : E → ℝ`,
uniqueness of limits gives `ℝ`-linearity, and passing to the limit in `‖u n x‖ ≤ 1 * ‖x‖`
yields a continuous linear functional `v : StrongDual ℝ E` with `‖v‖ ≤ 1`.
-/

open Filter Topology

theorem OMA.solution : OMA.R_mo_32785_R1_H1_R1.H2 := by
  intro E _ _ u hu hcau
  have hcau_all : ∀ x : E, CauchySeq (fun n => u n x) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [map_zero]
      exact cauchySeq_const 0
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := (‖x‖)⁻¹ • x
      have hy : y ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        simp [y, norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hcy : CauchySeq (fun n => u n y) := hcau y hy
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcy (ε / ‖x‖) (div_pos hε hpos)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : u m x = ‖x‖ * u m y := by
        simp only [y, map_smul, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      have h2 : u n x = ‖x‖ * u n y := by
        simp only [y, map_smul, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      rw [h1, h2, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hpos]
      have hlt : |u m y - u n y| < ε / ‖x‖ := by
        rw [← Real.dist_eq]
        exact hN m hm n hn
      calc ‖x‖ * |u m y - u n y|
          < ‖x‖ * (ε / ‖x‖) := mul_lt_mul_of_pos_left hlt hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
  have hconv : ∀ x : E, ∃ l : ℝ, Tendsto (fun n => u n x) atTop (𝓝 l) :=
    fun x => cauchySeq_tendsto_of_complete (hcau_all x)
  choose f hf using hconv
  have hadd : ∀ x y : E, f (x + y) = f x + f y := by
    intro x y
    have h1 : Tendsto (fun n => u n x + u n y) atTop (𝓝 (f (x + y))) := by
      simpa [map_add] using hf (x + y)
    have h2 : Tendsto (fun n => u n x + u n y) atTop (𝓝 (f x + f y)) := (hf x).add (hf y)
    exact tendsto_nhds_unique h1 h2
  have hsmul : ∀ (c : ℝ) (x : E), f (c • x) = c * f x := by
    intro c x
    have h1 : Tendsto (fun n => c * u n x) atTop (𝓝 (f (c • x))) := by
      simpa [map_smul, smul_eq_mul] using hf (c • x)
    have h2 : Tendsto (fun n => c * u n x) atTop (𝓝 (c * f x)) := (hf x).const_mul c
    exact tendsto_nhds_unique h1 h2
  have hbound : ∀ x : E, ‖f x‖ ≤ 1 * ‖x‖ := by
    intro x
    refine le_of_tendsto (hf x).norm (Eventually.of_forall fun n => ?_)
    calc ‖u n x‖ ≤ ‖u n‖ * ‖x‖ := (u n).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hu n) (norm_nonneg x)
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := hadd
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact hsmul c x }
  let v : StrongDual ℝ E := L.mkContinuous 1 hbound
  refine ⟨v, LinearMap.mkContinuous_norm_le L zero_le_one hbound, fun x => ?_⟩
  exact hf x
