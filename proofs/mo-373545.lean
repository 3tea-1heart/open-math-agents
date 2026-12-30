import OMAStatements.S_mo_373545
import Mathlib
open MeasureTheory Metric InnerProductSpace EuclideanSpace

theorem OMA.solution : type_of% @OMA.S_mo_373545.main := by
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let E := EuclideanSpace ℝ (Fin n)
  intro U N
  have hN : 2 < N := by
    rw [lt_div_iff₀] <;> linarith
  let φ (x : E) := ‖x‖ ^ 2
  let R (x : E) := (2 * n - min (φ x ^ (N - 1)) 1) / φ x
  have r0 x : 0 ≤ R x := div_nonneg (by linarith [min_le_right (φ x ^ (N - 1)) 1]) (sq_nonneg _)
  have hU {x : E} (h : x ∈ closedBall 0 1) : φ x ≤ 1 := by
    simp at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hR : LocallyIntegrable R := by
    refine locallyIntegrable_of_norm_le_rpow (C := 2 * n) (α := 2) (by simp [E]; omega) (by simp [E]; linarith) (.of_forall fun x => ?_) (Measurable.aestronglyMeasurable (by unfold R φ; fun_prop))
    rw [Real.norm_of_nonneg (r0 x), Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    norm_cast
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    push_cast
    exact sub_le_self _ (by positivity)
  have K := isCompact_closedBall (0 : E) 1
  have I {g : E → ℝ} (hg : Continuous g) : IntegrableOn (fun x => R x * g x) U :=
    ((hR.integrableOn_isCompact K).mul_continuousOn hg.continuousOn K).mono_set ball_subset_closedBall
  have J {g : E → ℝ} (hg : Continuous g) : IntegrableOn g U :=
    (hg.continuousOn.integrableOn_compact K).mono_set ball_subset_closedBall
  have hφ : ContDiff ℝ ⊤ φ := contDiff_norm_sq ℝ
  have gc {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
    (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have gφ x : gradient φ x = (2 : ℝ) • x := by
    refine (toDual ℝ E).symm_apply_eq.2 ?_
    rw [fderiv_norm_sq_apply]
    ext
    simp
  have ga {f : E → ℝ} (hf : ContDiff ℝ 1 f) x : gradient (fun x => φ x + f x) x = (2 : ℝ) • x + gradient f x := by
    rw [← gφ, gradient, fderiv_fun_add (hφ.differentiable (by simp) x) (hf.differentiable (by simp) x), map_add]
    rfl
  let V (f : E → ℝ) x := inner ℝ (gradient φ x) (gradient f x) + R x * φ x * f x + φ x ^ (N - 1) * f x
  have w f (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (hV : tsupport f ⊆ U) : IntegrableOn (V f) U ∧ ∫ x in U, V f x = 0 := by
    have : NeZero n := ⟨by omega⟩
    have e : ∀ᵐ x ∂volume.restrict U, V f x = 2 * (fderiv ℝ f x x + n * f x) := by
      filter_upwards [ae_restrict_mem measurableSet_ball, compl_mem_ae_iff.2 (measure_singleton 0)] with x h k
      have k : φ x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 k)
      simp only [V, gφ, real_inner_smul_left, R, div_mul_cancel₀ _ k]
      rw [real_inner_comm, gradient, toDual_symm_apply, min_eq_left (Real.rpow_le_one (sq_nonneg _) (hU (ball_subset_closedBall h)) (by linarith))]
      ring
    have s x : fderiv ℝ f x x = ∑ i, x i * fderiv ℝ f x (single i 1) := by
      simpa using congr(fderiv ℝ f x $((basisFun (Fin n) ℝ).sum_repr x)).symm
    have c := hf.continuous.integrable_of_hasCompactSupport hs (μ := volume)
    have t i : Integrable fun x => x i * fderiv ℝ f x (single i 1) :=
      ((proj i).continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _).mul_left
    have q := integrable_finsetSum Finset.univ fun i _ => t i
    refine ⟨?_, ?_⟩
    · refine Integrable.congr ?_ (Filter.EventuallyEq.symm e)
      simp_rw [s]
      exact ((q.add (c.const_mul _)).const_mul _).integrableOn
    rw [integral_congr_ae e, setIntegral_eq_integral_of_forall_compl_eq_zero fun x h => by
      simp [image_eq_zero_of_notMem_tsupport (h ∘ @hV x), fderiv_of_notMem_tsupport ℝ (h ∘ @hV x)]]
    have p i : ∫ x, x i * fderiv ℝ f x (single i 1) = -∫ x, f x := by
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := proj i) (by simp only [ContinuousLinearMap.fderiv]; simpa using c) (t i)
        (((proj i).continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left) (by fun_prop) fun x _ => hf.differentiable (by simp) x
      simp only [ContinuousLinearMap.fderiv] at this
      simpa using this
    simp_rw [s]
    rw [integral_const_mul, integral_add q (c.const_mul _), integral_finsetSum _ fun i _ => t i]
    simp [p, integral_const_mul]
  have T (f : E → ℝ) (hf : ContDiff ℝ 1 f) :=
    (((J ((gc hf).norm.pow 2)).add (I (hf.continuous.pow 2))).const_mul (1 / 2 : ℝ)).add
      (J ((hf.continuous.abs.rpow_const (p := N) fun _ => .inr (by linarith)).const_mul ((n - 2) / (2 * n : ℝ))))
  refine ⟨R, φ, by simpa using I continuous_const (g := 1), fun x _ => le_trans (by norm_num) (r0 x), hφ, fun x h => ⟨sq_nonneg _, hU h⟩, fun x h => ?_, fun f a b c => (w f a b c).2, fun f hf hs hU => ?_, ?_⟩
  · simp at h
    simp [φ, h]
  · obtain ⟨i,e⟩ := w f hf hs hU
    have := integral_mono ((T φ (hφ.of_le le_top)).add i) (T _ ((hφ.of_le le_top).add hf)) fun x => ?_
    · have j := integral_add (T φ (hφ.of_le le_top)) i
      rw [e, add_zero] at j
      exact j.symm.trans_le this
    have a : 0 ≤ φ x := sq_nonneg _
    have c := Real.HolderConjugate.conjExponent (by linarith : 1 < N)
    have y := Real.young_inequality (φ x + f x) (φ x ^ (N - 1)) c
    rw [abs_of_nonneg (by positivity : 0 ≤ φ x ^ (N - 1)), ← Real.rpow_mul a, c.sub_one_mul_conj] at y
    have z := Real.rpow_add_one' a (show N-1+1 ≠ 0 by linarith)
    simp at z
    have := mul_nonneg (r0 x) (sq_nonneg (f x))
    have g : (n - 2) / (2 * n : ℝ) = N⁻¹ := (inv_div ..).symm
    rw [div_eq_mul_inv, div_eq_mul_inv, eq_sub_of_add_eq' c.inv_add_inv_eq_one] at y
    simp only [V, ga hf, gφ, Pi.pow_apply, norm_add_sq_real, g, Pi.add_apply, abs_of_nonneg a]
    nlinarith [sq_nonneg ‖gradient f x‖]
  · rintro ⟨c, hc, h⟩
    obtain ⟨x, hx, k⟩ := (Measure.dense_of_ae ((ae_restrict_iff' measurableSet_ball).1 h)).inter_open_nonempty _
      (isOpen_ball.inter (isOpen_lt hφ.continuous continuous_const)) ⟨0, mem_ball_self one_pos, by simpa [φ]⟩
    exact hx.2.not_ge (k hx.1)
