import OMAStatements.S_mo_103457_c2

namespace OMA.P_mo_103457_c2

open MeasureTheory OMA.S_mo_103457_c2
open scoped FourierTransform SchwartzMap

abbrev EE (m : ℕ) := EuclideanSpace ℝ (Fin m)

lemma upper (m : ℕ) : ∃ (k : ℕ) (C : ℝ), ∀ x : EE m, ‖x‖ ≤ C * (1 + ‖‖x‖ ^ 2‖) ^ k := by
  refine ⟨1, 1, fun x => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- `F_m` as a Schwartz function. -/
noncomputable def FS (m : ℕ) (w : 𝓢(ℝ, ℝ)) : 𝓢(EE m, ℝ) :=
  SchwartzMap.compCLM ℝ (Function.hasTemperateGrowth_norm_sq (EE m)) (upper m) w

lemma FS_apply (m : ℕ) (w : 𝓢(ℝ, ℝ)) (x : EE m) : FS m w x = w (‖x‖ ^ 2) := by
  simp [FS, SchwartzMap.compCLM_apply]

lemma int_pow (m : ℕ) (w : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Integrable (fun v : EE m => ‖v‖ ^ n * ‖((w (‖v‖ ^ 2) : ℝ) : ℂ)‖) := by
  have h := (FS m w).integrable_pow_mul volume n
  simpa [FS_apply] using h

lemma cont_w (m : ℕ) (w : 𝓢(ℝ, ℝ)) : Continuous (fun v : EE m => w (‖v‖ ^ 2)) :=
  w.continuous.comp (by fun_prop)

lemma int_quad (m : ℕ) (w : 𝓢(ℝ, ℝ)) (ξ a b : EE m) :
    Integrable (fun v : EE m => inner ℝ v a * inner ℝ v b * w (‖v‖ ^ 2) *
      Real.cos (2 * Real.pi * inner ℝ v ξ)) := by
  refine ((int_pow m w 2).const_mul (‖a‖ * ‖b‖)).mono' ?_ (.of_forall fun v => ?_)
  · have := cont_w m w
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · have h1 := abs_real_inner_le_norm v a
    have h2 := abs_real_inner_le_norm v b
    have h3 := Real.abs_cos_le_one (2 * Real.pi * inner ℝ v ξ)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |inner ℝ v a| * |inner ℝ v b| * |w (‖v‖ ^ 2)| * |Real.cos (2 * Real.pi * inner ℝ v ξ)|
        ≤ (‖v‖ * ‖a‖) * (‖v‖ * ‖b‖) * |w (‖v‖ ^ 2)| * 1 := by gcongr
      _ = _ := by ring

lemma key (m : ℕ) (w : 𝓢(ℝ, ℝ)) (ξ a b : EE m) :
    iteratedFDeriv ℝ 2 (fourierRadial m w) ξ ![a, b] =
      -(4 * Real.pi ^ 2) * ∫ v : EE m, inner ℝ v a * inner ℝ v b * w (‖v‖ ^ 2) *
        Real.cos (2 * Real.pi * inner ℝ v ξ) := by
  set F : EE m → ℂ := fun x => ((w (‖x‖ ^ 2) : ℝ) : ℂ) with hF
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ ⊤ → Integrable (fun v => ‖v‖ ^ n * ‖F v‖) :=
    fun n _ => int_pow m w n
  have hmeas : AEStronglyMeasurable F volume :=
    (Complex.continuous_ofReal.comp (cont_w m w)).aestronglyMeasurable
  have hsm : ContDiff ℝ 2 (𝓕 F) :=
    Real.contDiff_fourier (N := 2) (fun n _ => int_pow m w n)
  have e1 : fourierRadial m w = Complex.reCLM ∘ 𝓕 F := by
    ext ξ; simp [fourierRadial, hF]
  have hG : Integrable (fun v => VectorFourier.fourierPowSMulRight (innerSL ℝ) F v 2) volume :=
    VectorFourier.integrable_fourierPowSMulRight _ (int_pow m w 2) hmeas
  rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_left _ hsm.contDiffAt (le_refl _)]
  rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Real.iteratedFDeriv_fourier hint hmeas le_top,
    Real.fourier_continuousMultilinearMap_apply hG, Real.fourier_eq']
  have hG2 : Integrable (fun v : EE m => Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) •
      (VectorFourier.fourierPowSMulRight (innerSL ℝ) F v 2) ![a, b]) volume := by
    have h0 : Integrable (fun v => (VectorFourier.fourierPowSMulRight (innerSL ℝ) F v 2) ![a, b])
        volume :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EE m) ℂ ![a, b]).integrable_comp hG
    refine h0.norm.mono' ?_ (.of_forall fun v => ?_)
    · have hce : Continuous fun v : EE m =>
          Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) := by fun_prop
      exact hce.aestronglyMeasurable.smul h0.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← ContinuousLinearMap.integral_comp_comm _ hG2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have e2 : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 = ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  simp only [VectorFourier.fourierPowSMulRight_apply, e2, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hF, Complex.reCLM_apply, smul_eq_mul,
    Complex.real_smul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  rw [show -2 * Real.pi * inner ℝ v ξ = -(2 * Real.pi * inner ℝ v ξ) by ring, Real.cos_neg]
  have ei : ∀ c : EE m, (innerSL ℝ v) c = inner ℝ v c := fun _ => rfl
  rw [ei, ei]
  ring

lemma inner_sum (m : ℕ) (v : EE m) (x : Fin m → ℝ) :
    inner ℝ v (WithLp.toLp 2 x) = ∑ i, x i * inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
  simp [PiLp.inner_apply]

lemma quad (m : ℕ) (w : 𝓢(ℝ, ℝ)) (ξ : EE m) (x : Fin m → ℝ) :
    star x ⬝ᵥ (hessian m w ξ - hessian m w 0).mulVec x =
      (4 * Real.pi ^ 2) * ∫ v : EE m, (inner ℝ v (WithLp.toLp 2 x)) ^ 2 * w (‖v‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * inner ℝ v ξ)) := by
  have hq : ∀ η : EE m, star x ⬝ᵥ (hessian m w η).mulVec x =
      -(4 * Real.pi ^ 2) * ∫ v : EE m, (inner ℝ v (WithLp.toLp 2 x)) ^ 2 * w (‖v‖ ^ 2) *
        Real.cos (2 * Real.pi * inner ℝ v η) := by
    intro η
    have e : ∀ v : EE m, (inner ℝ v (WithLp.toLp 2 x)) ^ 2 * w (‖v‖ ^ 2) *
        Real.cos (2 * Real.pi * inner ℝ v η) = ∑ i, ∑ j, x i * x j *
          (inner ℝ v (EuclideanSpace.single i (1 : ℝ)) * inner ℝ v (EuclideanSpace.single j (1 : ℝ))
            * w (‖v‖ ^ 2) * Real.cos (2 * Real.pi * inner ℝ v η)) := by
      intro v
      rw [inner_sum, sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (int_quad m w η _ _).const_mul _, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (int_quad m w η _ _).const_mul _, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    simp only [hessian, Matrix.of_apply, key]
    ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hq, hq]
  have i1 := int_quad m w ξ (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  have i0 := int_quad m w 0 (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  simp only [← sq] at i1 i0
  have : ∀ v : EE m, (inner ℝ v (WithLp.toLp 2 x)) ^ 2 * w (‖v‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * inner ℝ v ξ)) =
      (inner ℝ v (WithLp.toLp 2 x)) ^ 2 * w (‖v‖ ^ 2) * Real.cos (2 * Real.pi * inner ℝ v (0 : EE m))
      - (inner ℝ v (WithLp.toLp 2 x)) ^ 2 * w (‖v‖ ^ 2) * Real.cos (2 * Real.pi * inner ℝ v ξ) := by
    intro v; simp; ring
  simp_rw [this]
  rw [integral_sub i0 i1]
  ring

lemma exists_dir {m : ℕ} (x ξ : EE m) (hx : x ≠ 0) (hξ : ξ ≠ 0) :
    ∃ u : EE m, inner ℝ u x ≠ 0 ∧ inner ℝ u ξ ≠ 0 := by
  by_cases h : inner ℝ x ξ = 0
  · refine ⟨x + ξ, ?_, ?_⟩
    · rw [inner_add_left, real_inner_comm x ξ, h]; simpa using hx
    · rw [inner_add_left, h]; simpa using hξ
  · exact ⟨x, by simpa using hx, h⟩

lemma countable_bad (a : ℝ) (ha : a ≠ 0) :
    {r : ℝ | Real.cos (2 * Real.pi * (r * a)) = 1}.Countable := by
  refine (Set.countable_range (fun n : ℤ => (n : ℝ) / a)).mono ?_
  rintro r hr
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hr
  refine ⟨n, ?_⟩
  have : (n : ℝ) = r * a := by
    have hp := Real.pi_pos
    have : (2 * Real.pi) * (n - r * a) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  simp only []
  rw [this]; field_simp

lemma pos (m : ℕ) (w : 𝓢(ℝ, ℝ)) (hw : ∀ t, 0 ≤ w t) (s : ℝ) (hs : 0 < s) (hws : w s ≠ 0)
    (x ξ : EE m) (hx : x ≠ 0) (hξ : ξ ≠ 0) :
    0 < ∫ v : EE m, (inner ℝ v x) ^ 2 * w (‖v‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * inner ℝ v ξ)) := by
  have hnn : 0 ≤ fun v : EE m => (inner ℝ v x) ^ 2 * w (‖v‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * inner ℝ v ξ)) := fun v =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (hw _)) (by linarith [Real.cos_le_one (2 * Real.pi * inner ℝ v ξ)])
  have hint : Integrable (fun v : EE m => (inner ℝ v x) ^ 2 * w (‖v‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * inner ℝ v ξ))) := by
    have i1 := int_quad m w ξ x x
    have i0 := int_quad m w 0 x x
    refine (i0.sub i1).congr (.of_forall fun v => ?_)
    simp; ring
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h => ?_
  have hc := cont_w m w
  have h1 := (Continuous.ae_eq_iff_eq volume (by fun_prop) (by exact continuous_zero)).1
    ((integral_eq_zero_iff_of_nonneg hnn hint).1 h.symm)
  obtain ⟨u, hux, huξ⟩ := exists_dir x ξ hx hξ
  have hu : u ≠ 0 := by rintro rfl; simp at hux
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hopen : IsOpen {r : ℝ | w (‖r • u‖ ^ 2) ≠ 0 ∧ r ≠ 0} := by
    refine IsOpen.inter (isOpen_ne_fun (hc.comp (by fun_prop)) continuous_const) isOpen_ne
  have hne : {r : ℝ | w (‖r • u‖ ^ 2) ≠ 0 ∧ r ≠ 0}.Nonempty := by
    refine ⟨Real.sqrt s / ‖u‖, ?_, (by positivity)⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hun.ne',
      Real.sq_sqrt hs.le]
    exact hws
  obtain ⟨r, ⟨hr1, hr0⟩, hr2⟩ :=
    ((countable_bad _ huξ).dense_compl ℝ).inter_open_nonempty _ hopen hne
  have h2 := congrFun h1 (r • u)
  simp only [Pi.zero_apply, inner_smul_left, conj_trivial] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact mul_ne_zero hr0 hux (pow_eq_zero_iff (two_ne_zero) |>.1 h4)
    · exact hr1 h4
  · exact hr2 (by simp only [Set.mem_ofPred_eq]; linarith)

lemma hess_symm (m : ℕ) (w : 𝓢(ℝ, ℝ)) (ξ : EE m) : (hessian m w ξ).IsHermitian := by
  ext i j
  simp only [hessian, Matrix.conjTranspose_apply, Matrix.of_apply, key, star_trivial]
  congr 1
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only []
  ring

lemma weightSet_eq (m : ℕ) (hm : 0 < m) :
    weightSet m = {w | (∀ t, 0 ≤ w t) ∧ ∃ t, 0 < t ∧ w t ≠ 0} := by
  ext w
  simp only [weightSet, Set.mem_ofPred_eq]
  refine and_congr_right fun hw => ⟨fun h => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hx : (EuclideanSpace.single ⟨0, hm⟩ 1 : EE m) ≠ 0 := by simp
    have h1 := (Matrix.posDef_iff_dotProduct_mulVec.1 (h _ hx)).2
      (x := Pi.single ⟨0, hm⟩ 1) (by simp)
    rw [quad] at h1
    have h2 : ∀ v : EE m, (inner ℝ v (WithLp.toLp 2 (Pi.single ⟨0, hm⟩ 1 : Fin m → ℝ))) ^ 2 *
        w (‖v‖ ^ 2) * (1 - Real.cos (2 * Real.pi *
          inner ℝ v (EuclideanSpace.single ⟨0, hm⟩ 1 : EE m))) = 0 := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp
      · rw [hcon (‖v‖ ^ 2) (by have := norm_pos_iff.2 hv; positivity)]; ring
    simp_rw [h2] at h1
    simp at h1
  · rintro ⟨s, hs, hws⟩ ξ hξ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ((hess_symm m w ξ).sub (hess_symm m w 0)) ?_
    intro x hx
    rw [quad]
    have := pos m w hw s hs hws (WithLp.toLp 2 x) ξ (by simpa using hx) hξ
    positivity

lemma all_eq : weightSetAll = {w | (∀ t, 0 ≤ w t) ∧ ∃ t, 0 < t ∧ w t ≠ 0} := by
  ext w
  simp only [weightSetAll, Set.mem_iInter]
  constructor
  · intro h
    have := h 1 one_pos
    rwa [weightSet_eq 1 one_pos] at this
  · intro h m hm
    rwa [weightSet_eq m hm]

lemma exists_not_cm : ∃ w ∈ weightSetAll, ¬ CompletelyMonotone w := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let w : 𝓢(ℝ, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hwb : ∀ t, w t = b t := fun t => rfl
  have h2 : w 2 = 1 := by
    rw [hwb]; exact b.one_of_mem_closedBall (by simp [b])
  have h1 : w 1 = 0 := by
    rw [hwb]; exact b.zero_of_le_dist (by norm_num [b, Real.dist_eq])
  refine ⟨w, ?_, fun h => ?_⟩
  · rw [all_eq]
    exact ⟨fun t => by rw [hwb]; exact b.nonneg, 2, by norm_num, by rw [h2]; norm_num⟩
  · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope w (show (1 : ℝ) < 2 by norm_num)
      w.continuous.continuousOn w.differentiable.differentiableOn
    have := h 1 c (by linarith [hc.1])
    rw [iteratedDeriv_one, hc', h1, h2] at this
    norm_num at this

end OMA.P_mo_103457_c2

theorem OMA.solution : type_of% @OMA.S_mo_103457_c2.main :=
  ⟨OMA.P_mo_103457_c2.weightSet_eq, OMA.P_mo_103457_c2.all_eq, OMA.P_mo_103457_c2.exists_not_cm,
    fun m hm => (OMA.P_mo_103457_c2.weightSet_eq m hm).trans OMA.P_mo_103457_c2.all_eq.symm⟩
