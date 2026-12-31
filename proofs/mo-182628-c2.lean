import OMAStatements.S_mo_182628_c2

/-!
Proof of `mo-182628-c2`: orthonormal polynomials on `(0, 1)` for the logarithmic weight
`ln(1/x)`: exact moments `1 / (k + 1)^2`, positive definiteness of `logInner` and Hankel matrices,
existence and uniqueness of the orthonormal sequence `(p_n)`, three-term recurrence and uniqueness
of `(a_n, b_n)`, Hankel-determinant formulas, Christoffel–Darboux identity, explicit low degrees
`n ≤ 2`, strict bounds on `(a_n, b_n)`, simple roots in `(0, 1)`, sign at `0`, strict interlacing,
and non-existence of a Pearson equation.
-/

namespace OMAProof_mo_182628_c2

open Polynomial MeasureTheory Filter Topology
open OMA.S_mo_182628_c2

/-! ### Part 1: Moments and Integrability -/

private lemma log_one_div_eq_neg_log {x : ℝ} : Real.log (1 / x) = -Real.log x := by
  rw [one_div, Real.log_inv]

private lemma log_one_div_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Real.log (1 / x) := by
  rw [log_one_div_eq_neg_log]
  linarith [Real.log_neg hx0 hx1]

private lemma log_one_div_le_two_rpow {x : ℝ} (hx0 : 0 < x) :
    Real.log (1 / x) ≤ 2 * x ^ ((-1 : ℝ) / 2) := by
  have hy : 0 < x ^ ((-1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have hsq : (x ^ ((-1 : ℝ) / 2)) ^ 2 = 1 / x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
    exact Real.rpow_neg_one x
  have hlog : Real.log (1 / x) = 2 * Real.log (x ^ ((-1 : ℝ) / 2)) := by
    rw [← hsq, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  linarith [Real.log_le_sub_one_of_pos hy]

private lemma tendsto_mul_log_zero_right :
    Tendsto (fun x : ℝ => x * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.log t ^ 1 / (1 * t + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => -(Real.log x⁻¹ ^ 1 / (1 * x⁻¹ + 0)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-0)) :=
    (h1.comp tendsto_inv_nhdsGT_zero).neg
  rw [neg_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.log_inv, pow_one, one_mul, add_zero, div_inv_eq_mul]
  ring

private lemma tendsto_pow_mul_log_zero_right (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ (k + 1) * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hpow : Tendsto (fun x : ℝ => x ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ k)) :=
    (continuous_pow k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul := hpow.mul tendsto_mul_log_zero_right
  rw [mul_zero] at hmul
  refine hmul.congr fun x => ?_
  rw [pow_succ']
  ring

private lemma integrableOn_pow_log (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.log (1 / x)) (Set.Ioo 0 1) volume := by
  have hrpow : IntervalIntegrable (fun x : ℝ => x ^ ((-1 : ℝ) / 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrpow_Ioc : IntegrableOn (fun x : ℝ => x ^ ((-1 : ℝ) / 2)) (Set.Ioc 0 1) volume :=
    hrpow.1
  have hdom : IntegrableOn (fun x : ℝ => 2 * x ^ ((-1 : ℝ) / 2)) (Set.Ioo 0 1) volume :=
    IntegrableOn.mono_set (hrpow_Ioc.const_mul 2) Set.Ioo_subset_Ioc_self
  have hcont : ContinuousOn (fun x : ℝ => x ^ k * Real.log (1 / x)) (Set.Ioo 0 1) := by
    refine (continuousOn_pow k).mul ?_
    refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne') ?_
    intro x hx
    exact div_ne_zero one_ne_zero hx.1.ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hnn : 0 ≤ x ^ k * Real.log (1 / x) :=
    mul_nonneg (pow_nonneg hx.1.le k) (log_one_div_pos hx.1 hx.2).le
  rw [Real.norm_of_nonneg hnn]
  have hxk : x ^ k ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
  calc x ^ k * Real.log (1 / x)
      ≤ 1 * Real.log (1 / x) := mul_le_mul_of_nonneg_right hxk (log_one_div_pos hx.1 hx.2).le
    _ = Real.log (1 / x) := one_mul _
    _ ≤ 2 * x ^ ((-1 : ℝ) / 2) := log_one_div_le_two_rpow hx.1

private lemma integral_pow_log (k : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * Real.log (1 / x)) = logMoment k := by
  have hint_Ioo := integrableOn_pow_log k
  have hint_Ioc : IntegrableOn (fun x : ℝ => x ^ k * Real.log (1 / x)) (Set.Ioc 0 1) volume :=
    hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint_ivl : IntervalIntegrable (fun x : ℝ => x ^ k * Real.log (1 / x)) volume 0 1 :=
    ⟨hint_Ioc, by rw [Set.Ioc_eq_empty (not_lt.mpr zero_le_one)]; exact integrableOn_empty⟩
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun x =>
    x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 - x ^ (k + 1) * Real.log x / ((k : ℝ) + 1)
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ k * Real.log (1 / x)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have h1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
    have h3 : HasDerivAt F
        (((k + 1 : ℕ) : ℝ) * x ^ k / ((k : ℝ) + 1) ^ 2 -
          (((k + 1 : ℕ) : ℝ) * x ^ k * Real.log x + x ^ (k + 1) * x⁻¹) / ((k : ℝ) + 1)) x :=
      (h1.div_const (((k : ℝ) + 1) ^ 2)).sub ((h1.mul h2).div_const ((k : ℝ) + 1))
    have hval : ((k + 1 : ℕ) : ℝ) * x ^ k / ((k : ℝ) + 1) ^ 2 -
        (((k + 1 : ℕ) : ℝ) * x ^ k * Real.log x + x ^ (k + 1) * x⁻¹) / ((k : ℝ) + 1) =
        x ^ k * Real.log (1 / x) := by
      rw [log_one_div_eq_neg_log]
      push_cast
      have hxpow : x ^ (k + 1) * x⁻¹ = x ^ k := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
      rw [hxpow]
      field_simp [hk_ne]
      ring
    exact hval ▸ h3
  have h0 : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ha : Tendsto (fun x : ℝ => x ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h : Tendsto (fun x : ℝ => x ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ 2)) :=
        (((continuous_pow (k + 1)).div_const (((k : ℝ) + 1) ^ 2)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      simpa using h
    have hb : Tendsto (fun x : ℝ => x ^ (k + 1) * Real.log x / ((k : ℝ) + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (tendsto_pow_mul_log_zero_right k).div_const ((k : ℝ) + 1)
      simpa using h
    simpa using ha.sub hb
  have h1 : Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds (logMoment k)) := by
    have hcont : ContinuousAt F 1 := by
      refine ((continuous_pow (k + 1)).div_const _).continuousAt.sub ?_
      exact (((continuous_pow (k + 1)).continuousAt.mul
        (Real.continuousAt_log one_ne_zero)).div_const _)
    have hval : F 1 = logMoment k := by
      simp [F, logMoment, Real.log_one]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint_ivl h0 h1
  simpa using heq

private lemma integrableOn_poly_log (f : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ => f.eval x * Real.log (1 / x)) (Set.Ioo 0 1) volume := by
  have heq : (fun x : ℝ => f.eval x * Real.log (1 / x)) =
      fun x => ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (x ^ k * Real.log (1 / x)) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ => (integrableOn_pow_log k).const_mul (f.coeff k)

private lemma integrableOn_poly_mul_poly_log (f g : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ => f.eval x * g.eval x * Real.log (1 / x)) (Set.Ioo 0 1) volume := by
  simpa [Polynomial.eval_mul] using integrableOn_poly_log (f * g)

/-! ### Part 2: Inner Product Properties, Positive Definiteness, and Hankel Matrices -/

private lemma logInner_symm (f g : Polynomial ℝ) : logInner f g = logInner g f := by
  unfold logInner
  congr 1; ext x; ring

private lemma logInner_add_left (f₁ f₂ g : Polynomial ℝ) :
    logInner (f₁ + f₂) g = logInner f₁ g + logInner f₂ g := by
  unfold logInner
  have heq : (fun x : ℝ => (f₁ + f₂).eval x * g.eval x * Real.log (1 / x)) =
      (fun x : ℝ => f₁.eval x * g.eval x * Real.log (1 / x) +
        f₂.eval x * g.eval x * Real.log (1 / x)) := by
    ext x; simp [Polynomial.eval_add]; ring
  rw [heq, MeasureTheory.integral_add (integrableOn_poly_mul_poly_log f₁ g)
    (integrableOn_poly_mul_poly_log f₂ g)]

private lemma logInner_add_right (f g₁ g₂ : Polynomial ℝ) :
    logInner f (g₁ + g₂) = logInner f g₁ + logInner f g₂ := by
  rw [logInner_symm, logInner_add_left, logInner_symm, logInner_symm g₂]

private lemma logInner_smul_left (c : ℝ) (f g : Polynomial ℝ) :
    logInner (c • f) g = c * logInner f g := by
  unfold logInner
  have heq : (fun x : ℝ => (c • f).eval x * g.eval x * Real.log (1 / x)) =
      (fun x : ℝ => c * (f.eval x * g.eval x * Real.log (1 / x))) := by
    ext x; simp [Polynomial.eval_smul]; ring
  rw [heq, MeasureTheory.integral_const_mul]

private lemma logInner_smul_right (c : ℝ) (f g : Polynomial ℝ) :
    logInner f (c • g) = c * logInner f g := by
  rw [logInner_symm, logInner_smul_left, logInner_symm]

private lemma logInner_sub_left (f₁ f₂ g : Polynomial ℝ) :
    logInner (f₁ - f₂) g = logInner f₁ g - logInner f₂ g := by
  rw [sub_eq_add_neg, logInner_add_left, ← neg_one_smul ℝ f₂, logInner_smul_left]
  ring

private lemma logInner_sub_right (f g₁ g₂ : Polynomial ℝ) :
    logInner f (g₁ - g₂) = logInner f g₁ - logInner f g₂ := by
  rw [logInner_symm, logInner_sub_left, logInner_symm, logInner_symm g₂]

private lemma logInner_zero_left (g : Polynomial ℝ) : logInner 0 g = 0 := by
  simp [logInner]

private lemma logInner_zero_right (f : Polynomial ℝ) : logInner f 0 = 0 := by
  simp [logInner]

private lemma logInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (g : Polynomial ℝ) :
    logInner (∑ i ∈ s, f i) g = ∑ i ∈ s, logInner (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [logInner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, logInner_add_left, ih, Finset.sum_insert ha]

private lemma logInner_sum_right {ι : Type*} (s : Finset ι) (f : Polynomial ℝ) (g : ι → Polynomial ℝ) :
    logInner f (∑ i ∈ s, g i) = ∑ i ∈ s, logInner f (g i) := by
  rw [logInner_symm, logInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => logInner_symm _ _

private lemma logInner_C_mul_left (c : ℝ) (f g : Polynomial ℝ) :
    logInner (C c * f) g = c * logInner f g := by
  rw [← Polynomial.smul_eq_C_mul, logInner_smul_left]

private lemma logInner_C_mul_right (c : ℝ) (f g : Polynomial ℝ) :
    logInner f (C c * g) = c * logInner f g := by
  rw [← Polynomial.smul_eq_C_mul, logInner_smul_right]

private lemma logInner_X_mul (f g : Polynomial ℝ) :
    logInner (X * f) g = logInner f (X * g) := by
  unfold logInner
  congr 1; ext x; simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma logInner_X_pow (i j : ℕ) :
    logInner (X ^ i) (X ^ j) = logMoment (i + j) := by
  unfold logInner
  have heq : (fun x : ℝ => (X ^ i : Polynomial ℝ).eval x * (X ^ j : Polynomial ℝ).eval x * Real.log (1 / x)) =
      fun x => x ^ (i + j) * Real.log (1 / x) := by
    ext x; simp [pow_add]
  rw [heq, integral_pow_log]

private lemma continuousOn_log_one_div : ContinuousOn (fun x : ℝ => Real.log (1 / x)) (Set.Ioo 0 1) := by
  refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne') ?_
  intro x hx; exact div_ne_zero one_ne_zero hx.1.ne'

private lemma integral_pos_of_nonneg_of_pos_at {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ioo 0 1))
    (hint : IntegrableOn g (Set.Ioo 0 1) volume)
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < g x₀) :
    0 < ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hnn x hx
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae hint]
  have hcontAt : ContinuousAt g x₀ := hcont.continuousAt (isOpen_Ioo.mem_nhds hx₀)
  have hnhds : {x : ℝ | 0 < g x} ∈ nhds x₀ := hcontAt.eventually (lt_mem_nhds hpos)
  have hmem : ({x : ℝ | 0 < g x} ∩ Set.Ioo 0 1) ∈ nhds x₀ :=
    Filter.inter_mem hnhds (isOpen_Ioo.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hsub : Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ Function.support g ∩ Set.Ioo 0 1 := by
    intro x hx
    have hdist : dist x x₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hx' := hball hdist
    exact ⟨hx'.1.ne', hx'.2⟩
  have hvol : 0 < volume (Set.Ioo (x₀ - ε) (x₀ + ε)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le hvol (measure_mono hsub)

private lemma exists_eval_ne_zero_Ioo {f : Polynomial ℝ} (hf : f ≠ 0) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, f.eval x₀ ≠ 0 := by
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  have hfin : (f.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨x₀, hx₀, hx₀_not⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨x₀, hx₀, fun hzero => hx₀_not ?_⟩
  simp [Polynomial.mem_roots hf, hzero]

private lemma logInner_self_nonneg (f : Polynomial ℝ) : 0 ≤ logInner f f := by
  unfold logInner
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun x hx => ?_
  exact mul_nonneg (mul_self_nonneg _) (log_one_div_pos hx.1 hx.2).le

private lemma logInner_self_pos {f : Polynomial ℝ} (hf : f ≠ 0) : 0 < logInner f f := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := exists_eval_ne_zero_Ioo hf
  have hcont : ContinuousOn (fun x : ℝ => f.eval x * f.eval x * Real.log (1 / x)) (Set.Ioo 0 1) :=
    ((f.continuous.mul f.continuous).continuousOn).mul continuousOn_log_one_div
  refine integral_pos_of_nonneg_of_pos_at hcont (integrableOn_poly_mul_poly_log f f)
    (fun x hx => mul_nonneg (mul_self_nonneg _) (log_one_div_pos hx.1 hx.2).le) hx₀ ?_
  exact mul_pos (mul_self_pos.mpr hfx₀) (log_one_div_pos hx₀.1 hx₀.2)

private lemma logInner_self_eq_zero_iff (f : Polynomial ℝ) : logInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    exact (logInner_self_pos hf).ne' h
  · rintro rfl
    exact logInner_zero_left 0

private lemma hankel_posDef (n : ℕ) :
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * hankelMat n i j * v j) ∧
    0 < hankelDet n := by
  have hquad : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * hankelMat n i j * v j := by
    intro v hv
    let f : Polynomial ℝ := ∑ i : Fin n, C (v i) * X ^ i.1
    have hf : f ≠ 0 := by
      intro hzero
      apply hv
      ext i
      have hc : f.coeff i.1 = 0 := by rw [hzero]; simp
      simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro j _ hji
        have : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
        simp [this]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have heq : ∑ i : Fin n, ∑ j : Fin n, v i * hankelMat n i j * v j = logInner f f := by
      simp only [f, logInner_sum_left, logInner_sum_right]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [logInner_C_mul_left, logInner_C_mul_right, logInner_X_pow]
      simp only [hankelMat, Matrix.of_apply]
      ring
    rw [heq]
    exact logInner_self_pos hf
  refine ⟨hquad, ?_⟩
  have hpd : (hankelMat n).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [hankelMat, add_comm]
    · intro v hv
      have heq : star v ⬝ᵥ (hankelMat n).mulVec v =
          ∑ i : Fin n, ∑ j : Fin n, v i * hankelMat n i j * v j := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [heq]
      exact hquad v hv
  exact hpd.det_pos

/-! ### Part 3: Gram–Schmidt Orthonormal Polynomials and Three-Term Recurrence -/

private noncomputable def orthoList : ℕ → List (Polynomial ℝ)
  | 0 => []
  | n + 1 =>
    let prev := orthoList n
    let q := X ^ n - ∑ k ∈ Finset.range n, (logInner (X ^ n) (prev.getD k 0)) • prev.getD k 0
    prev ++ [(Real.sqrt (logInner q q))⁻¹ • q]

private lemma orthoList_length (n : ℕ) : (orthoList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orthoList, ih]

private lemma orthoList_getD_of_lt {m n k : ℕ} (hk : k < m) (hmn : m ≤ n) :
    (orthoList n).getD k 0 = (orthoList m).getD k 0 := by
  induction hmn with
  | refl => rfl
  | @step n' hmn' ih =>
    have hlen : k < (orthoList n').length := by rw [orthoList_length]; exact lt_of_lt_of_le hk hmn'
    simp only [orthoList, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
    exact ih

private noncomputable def pSeq (n : ℕ) : Polynomial ℝ :=
  (orthoList (n + 1)).getD n 0

private lemma orthoList_getD_eq_pSeq {n k : ℕ} (hk : k < n) :
    (orthoList n).getD k 0 = pSeq k :=
  orthoList_getD_of_lt (Nat.lt_succ_self k) hk

private noncomputable def qSeq (n : ℕ) : Polynomial ℝ :=
  X ^ n - ∑ k ∈ Finset.range n, (logInner (X ^ n) (pSeq k)) • pSeq k

private lemma pSeq_eq (n : ℕ) :
    pSeq n = (Real.sqrt (logInner (qSeq n) (qSeq n)))⁻¹ • qSeq n := by
  have hsum : ∑ k ∈ Finset.range n, (logInner (X ^ n) ((orthoList n).getD k 0)) • (orthoList n).getD k 0 =
      ∑ k ∈ Finset.range n, (logInner (X ^ n) (pSeq k)) • pSeq k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [orthoList_getD_eq_pSeq (Finset.mem_range.mp hk)]
  have hlen : (orthoList n).length = n := orthoList_length n
  unfold pSeq
  rw [orthoList, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    Nat.sub_self, List.getElem?_cons_zero]
  dsimp only [Option.getD_some]
  rw [hsum]
  rfl

private lemma degree_sum_lt {n : ℕ} {f : ℕ → Polynomial ℝ}
    (hdeg : ∀ k < n, (f k).degree < (n : WithBot ℕ)) :
    (∑ k ∈ Finset.range n, f k).degree < (n : WithBot ℕ) := by
  suffices ∀ s : Finset ℕ, (∀ k ∈ s, (f k).degree < (n : WithBot ℕ)) →
      (∑ k ∈ s, f k).degree < (n : WithBot ℕ) from
    this (Finset.range n) fun k hk => hdeg k (Finset.mem_range.mp hk)
  intro s
  induction s using Finset.induction with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private lemma pSeq_props (n : ℕ) :
    (pSeq n).natDegree = n ∧
    0 < (pSeq n).leadingCoeff ∧
    (∀ k < n, logInner (pSeq n) (pSeq k) = 0) ∧
    logInner (pSeq n) (pSeq n) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hsum_deg : (∑ k ∈ Finset.range n, (logInner (X ^ n) (pSeq k)) • pSeq k).degree <
        (n : WithBot ℕ) := by
      refine degree_sum_lt fun k hk => ?_
      refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
      have hdk := (ih k hk).1
      rw [Polynomial.degree_eq_natDegree (by intro h; have := (ih k hk).2.1; simp [h] at this), hdk]
      exact WithBot.coe_lt_coe.mpr hk
    have hXn_deg : (X ^ n : Polynomial ℝ).degree = (n : WithBot ℕ) := Polynomial.degree_X_pow n
    have hq_deg : (qSeq n).degree = (n : WithBot ℕ) := by
      unfold qSeq
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [hXn_deg]; exact hsum_deg), hXn_deg]
    have hq_ne : qSeq n ≠ 0 := by
      intro h; rw [h] at hq_deg; simp at hq_deg
    have hq_natDeg : (qSeq n).natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hq_deg
    have hq_lc : (qSeq n).leadingCoeff = 1 := by
      unfold qSeq
      rw [Polynomial.leadingCoeff_sub_of_degree_lt (by rw [hXn_deg]; exact hsum_deg)]
      simp
    have hq_pos : 0 < logInner (qSeq n) (qSeq n) := logInner_self_pos hq_ne
    have hsqrt_pos : 0 < Real.sqrt (logInner (qSeq n) (qSeq n)) := Real.sqrt_pos.mpr hq_pos
    have hinv_pos : 0 < (Real.sqrt (logInner (qSeq n) (qSeq n)))⁻¹ := inv_pos.mpr hsqrt_pos
    have hq_orth : ∀ k < n, logInner (qSeq n) (pSeq k) = 0 := by
      intro k hk
      unfold qSeq
      rw [logInner_sub_left, logInner_sum_left]
      have hsum : ∑ j ∈ Finset.range n, logInner ((logInner (X ^ n) (pSeq j)) • pSeq j) (pSeq k) =
          logInner (X ^ n) (pSeq k) := by
        rw [Finset.sum_eq_single k]
        · rw [logInner_smul_left, (ih k hk).2.2.2, mul_one]
        · intro j hj hjk
          rw [logInner_smul_left]
          have hjlt : j < n := Finset.mem_range.mp hj
          have horth : logInner (pSeq j) (pSeq k) = 0 := by
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · rw [logInner_symm]; exact (ih k hk).2.2.1 j hlt
            · exact (ih j hjlt).2.2.1 k hgt
          rw [horth, mul_zero]
        · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
      rw [hsum, sub_self]
    rw [pSeq_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hinv_pos.ne', hq_natDeg]
    · rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hq_lc, mul_one]
      exact hinv_pos
    · intro k hk
      rw [logInner_smul_left, hq_orth k hk, mul_zero]
    · rw [logInner_smul_left, logInner_smul_right]
      have hsq : (Real.sqrt (logInner (qSeq n) (qSeq n))) ^ 2 = logInner (qSeq n) (qSeq n) :=
        Real.sq_sqrt hq_pos.le
      have hne : Real.sqrt (logInner (qSeq n) (qSeq n)) ≠ 0 := hsqrt_pos.ne'
      calc (Real.sqrt (logInner (qSeq n) (qSeq n)))⁻¹ *
            ((Real.sqrt (logInner (qSeq n) (qSeq n)))⁻¹ * logInner (qSeq n) (qSeq n))
          = (Real.sqrt (logInner (qSeq n) (qSeq n)))⁻¹ ^ 2 *
              (Real.sqrt (logInner (qSeq n) (qSeq n))) ^ 2 := by rw [hsq]; ring
        _ = 1 := by field_simp [hne]

private lemma pSeq_orthonormal : IsLogOrthonormal pSeq := by
  refine ⟨fun n => (pSeq_props n).1, fun n => (pSeq_props n).2.1, fun n m => ?_⟩
  by_cases h : n = m
  · subst h; simp [(pSeq_props n).2.2.2]
  · simp only [if_neg h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [logInner_symm]; exact (pSeq_props m).2.2.1 n hlt
    · exact (pSeq_props n).2.2.1 m hgt

private lemma pSeq_ne_zero (n : ℕ) : pSeq n ≠ 0 := by
  intro h
  have := (pSeq_props n).2.1
  simp [h] at this

private lemma poly_eq_sum_pSeq (f : Polynomial ℝ) (m : ℕ) (hdeg : f.natDegree ≤ m) :
    f = ∑ k ∈ Finset.range (m + 1), (logInner f (pSeq k)) • pSeq k := by
  induction m generalizing f with
  | zero =>
    have hf0 : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have hp0 : pSeq 0 = C ((pSeq 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (by rw [(pSeq_props 0).1])
    have hp0_ne : (pSeq 0).coeff 0 ≠ 0 := by
      have := (pSeq_props 0).2.1
      rw [Polynomial.leadingCoeff, (pSeq_props 0).1] at this
      exact this.ne'
    let c : ℝ := f.coeff 0 / (pSeq 0).coeff 0
    have hfc : f = c • pSeq 0 := by
      rw [hf0, hp0, Polynomial.smul_C, smul_eq_mul]
      congr 1; dsimp only [c]; field_simp [hp0_ne]
    rw [Finset.sum_range_one, hfc, logInner_smul_left, (pSeq_props 0).2.2.2, mul_one]
  | succ m ih =>
    let c : ℝ := f.coeff (m + 1) / (pSeq (m + 1)).leadingCoeff
    let g : Polynomial ℝ := f - c • pSeq (m + 1)
    have hlc_pos : 0 < (pSeq (m + 1)).leadingCoeff := (pSeq_props (m + 1)).2.1
    have hlc_ne : (pSeq (m + 1)).leadingCoeff ≠ 0 := hlc_pos.ne'
    have hg_deg : g.natDegree ≤ m := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · refine Nat.le_of_lt_succ ?_
        have hle : g.natDegree ≤ m + 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
          exact le_trans (Polynomial.natDegree_smul_le _ _) (by rw [(pSeq_props (m + 1)).1])
        have hcoeff : g.coeff (m + 1) = 0 := by
          simp only [g, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
          have hpc : (pSeq (m + 1)).coeff (m + 1) = (pSeq (m + 1)).leadingCoeff := by
            rw [Polynomial.leadingCoeff, (pSeq_props (m + 1)).1]
          rw [hpc]
          dsimp only [c]
          field_simp [hlc_ne]
          ring
        by_contra hge
        have heq : g.natDegree = m + 1 := by omega
        have := Polynomial.leadingCoeff_ne_zero.mpr hg0
        rw [Polynomial.leadingCoeff, heq] at this
        exact this hcoeff
    have hg_exp := ih g hg_deg
    have hf_eq : f = g + c • pSeq (m + 1) := by simp [g]
    have hc_eq : logInner f (pSeq (m + 1)) = c := by
      rw [hf_eq, logInner_add_left, hg_exp, logInner_sum_left, logInner_smul_left,
        (pSeq_props (m + 1)).2.2.2, mul_one]
      have hsum0 : ∑ k ∈ Finset.range (m + 1),
          logInner ((logInner g (pSeq k)) • pSeq k) (pSeq (m + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [logInner_smul_left, logInner_symm (pSeq k) (pSeq (m + 1)),
          (pSeq_props (m + 1)).2.2.1 k (Finset.mem_range.mp hk), mul_zero]
      rw [hsum0, zero_add]
    have hcoeff_k : ∀ k ∈ Finset.range (m + 1), logInner g (pSeq k) = logInner f (pSeq k) := by
      intro k hk
      rw [show g = f - c • pSeq (m + 1) from rfl, logInner_sub_left, logInner_smul_left,
        (pSeq_props (m + 1)).2.2.1 k (Finset.mem_range.mp hk), mul_zero, sub_zero]
    have hsum_eq : ∑ k ∈ Finset.range (m + 1), (logInner f (pSeq k)) • pSeq k =
        ∑ k ∈ Finset.range (m + 1), (logInner g (pSeq k)) • pSeq k :=
      Finset.sum_congr rfl fun k hk => by rw [hcoeff_k k hk]
    rw [Finset.sum_range_succ, hc_eq, hsum_eq, ← hg_exp, ← hf_eq]

private lemma logInner_pSeq_of_natDegree_lt {n : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree < n) :
    logInner (pSeq n) f = 0 := by
  rcases n with _ | m
  · omega
  · rw [poly_eq_sum_pSeq f m (by omega), logInner_sum_right]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [logInner_smul_right, (pSeq_props (m + 1)).2.2.1 k (Finset.mem_range.mp hk), mul_zero]

private lemma pSeq_unique_at (n : ℕ) (f : Polynomial ℝ)
    (hdeg : f.natDegree = n) (hlc : 0 < f.leadingCoeff)
    (horth : ∀ k < n, logInner f (pSeq k) = 0) (hnorm : logInner f f = 1) :
    f = pSeq n := by
  have hexp := poly_eq_sum_pSeq f n (le_of_eq hdeg)
  rw [Finset.sum_range_succ] at hexp
  have hsum0 : ∑ k ∈ Finset.range n, (logInner f (pSeq k)) • pSeq k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [horth k (Finset.mem_range.mp hk), zero_smul]
  rw [hsum0, zero_add] at hexp
  set c := logInner f (pSeq n)
  have hc_pos : 0 < c := by
    have hlc_eq : f.leadingCoeff = c * (pSeq n).leadingCoeff := by
      conv_lhs => rw [hexp]
      rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    nlinarith [(pSeq_props n).2.1]
  have hc_sq : c ^ 2 = 1 := by
    have := hnorm
    conv_lhs at this => rw [hexp]
    rw [logInner_smul_left, logInner_smul_right, (pSeq_props n).2.2.2] at this
    linarith
  have hc1 : c = 1 := by nlinarith
  rw [hexp, hc1, one_smul]

private lemma pSeq_unique (q : ℕ → Polynomial ℝ) (hq : IsLogOrthonormal q) : q = pSeq := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine pSeq_unique_at n (q n) (hq.1 n) (hq.2.1 n) ?_ ?_
    · intro k hk
      rw [← ih k hk, hq.2.2 n k, if_neg (Nat.ne_of_gt hk)]
    · simpa using hq.2.2 n n

/-! ### Part 4: Three-Term Recurrence, Hankel Determinant Formulas, and Christoffel–Darboux -/

private noncomputable def aSeq (n : ℕ) : ℝ := logInner (X * pSeq n) (pSeq n)
private noncomputable def bSeq (n : ℕ) : ℝ := logInner (X * pSeq n) (pSeq (n + 1))

private lemma natDegree_X_mul_pSeq (n : ℕ) : (X * pSeq n).natDegree = n + 1 := by
  rw [Polynomial.natDegree_X_mul (pSeq_ne_zero n), (pSeq_props n).1]

private lemma recurrence_zero : X * pSeq 0 = bSeq 0 • pSeq 1 + aSeq 0 • pSeq 0 := by
  have h := poly_eq_sum_pSeq (X * pSeq 0) 1 (le_of_eq (natDegree_X_mul_pSeq 0))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h, add_comm]
  rfl

private lemma recurrence_succ (n : ℕ) :
    X * pSeq (n + 1) = bSeq (n + 1) • pSeq (n + 2) + aSeq (n + 1) • pSeq (n + 1) + bSeq n • pSeq n := by
  have h := poly_eq_sum_pSeq (X * pSeq (n + 1)) (n + 2) (le_of_eq (natDegree_X_mul_pSeq (n + 1)))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h
  have hsum0 : ∑ k ∈ Finset.range n, (logInner (X * pSeq (n + 1)) (pSeq k)) • pSeq k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hzero : logInner (X * pSeq (n + 1)) (pSeq k) = 0 := by
      rw [logInner_X_mul]
      refine logInner_pSeq_of_natDegree_lt ?_
      rw [natDegree_X_mul_pSeq]
      omega
    rw [hzero, zero_smul]
  rw [hsum0, zero_add] at h
  have hbn : logInner (X * pSeq (n + 1)) (pSeq n) = bSeq n := by
    unfold bSeq
    rw [logInner_X_mul, logInner_symm]
  rw [hbn] at h
  rw [h]
  unfold aSeq bSeq
  abel

private lemma bSeq_eq_leadingCoeff_div (n : ℕ) :
    bSeq n = (pSeq n).leadingCoeff / (pSeq (n + 1)).leadingCoeff := by
  have hcoeff : (X * pSeq n).coeff (n + 1) = bSeq n * (pSeq (n + 1)).leadingCoeff := by
    cases n with
    | zero =>
      rw [recurrence_zero]
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
      have h0 : (pSeq 0).coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(pSeq_props 0).1]; omega)
      have h1 : (pSeq 1).coeff 1 = (pSeq 1).leadingCoeff := by rw [Polynomial.leadingCoeff, (pSeq_props 1).1]
      rw [h0, h1]; ring
    | succ m =>
      rw [recurrence_succ m]
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
      have h0 : (pSeq m).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(pSeq_props m).1]; omega)
      have h1 : (pSeq (m + 1)).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(pSeq_props (m + 1)).1]; omega)
      have h2 : (pSeq (m + 2)).coeff (m + 2) = (pSeq (m + 2)).leadingCoeff := by
        rw [Polynomial.leadingCoeff, (pSeq_props (m + 2)).1]
      rw [h0, h1, h2]; ring
  have hlhs : (X * pSeq n).coeff (n + 1) = (pSeq n).leadingCoeff := by
    rw [Polynomial.coeff_X_mul, Polynomial.leadingCoeff, (pSeq_props n).1]
  have hlc_ne : (pSeq (n + 1)).leadingCoeff ≠ 0 := (pSeq_props (n + 1)).2.1.ne'
  rw [hlhs] at hcoeff
  field_simp [hlc_ne]
  linarith

private lemma bSeq_pos (n : ℕ) : 0 < bSeq n := by
  rw [bSeq_eq_leadingCoeff_div]
  exact div_pos (pSeq_props n).2.1 (pSeq_props (n + 1)).2.1

private lemma recurrence_unique (a' b' : ℕ → ℝ)
    (h0 : X * pSeq 0 = b' 0 • pSeq 1 + a' 0 • pSeq 0)
    (hs : ∀ n, X * pSeq (n + 1) = b' (n + 1) • pSeq (n + 2) + a' (n + 1) • pSeq (n + 1) + b' n • pSeq n) :
    a' = aSeq ∧ b' = bSeq := by
  have ha : ∀ n, a' n = aSeq n := by
    intro n
    unfold aSeq
    cases n with
    | zero =>
      rw [h0, logInner_add_left, logInner_smul_left, logInner_smul_left,
        (pSeq_props 1).2.2.1 0 (by omega), (pSeq_props 0).2.2.2]
      ring
    | succ m =>
      rw [hs m, logInner_add_left, logInner_add_left, logInner_smul_left, logInner_smul_left,
        logInner_smul_left, (pSeq_props (m + 2)).2.2.1 (m + 1) (by omega),
        (pSeq_props (m + 1)).2.2.2, logInner_symm (pSeq m),
        (pSeq_props (m + 1)).2.2.1 m (by omega)]
      ring
  have hb : ∀ n, b' n = bSeq n := by
    intro n
    unfold bSeq
    cases n with
    | zero =>
      rw [h0, logInner_add_left, logInner_smul_left, logInner_smul_left,
        (pSeq_props 1).2.2.2, logInner_symm (pSeq 0), (pSeq_props 1).2.2.1 0 (by omega)]
      ring
    | succ m =>
      rw [hs m, logInner_add_left, logInner_add_left, logInner_smul_left, logInner_smul_left,
        logInner_smul_left, (pSeq_props (m + 2)).2.2.2,
        logInner_symm (pSeq (m + 1)), (pSeq_props (m + 2)).2.2.1 (m + 1) (by omega),
        logInner_symm (pSeq m), (pSeq_props (m + 2)).2.2.1 m (by omega)]
      ring
  exact ⟨funext ha, funext hb⟩

-- Monic orthogonal polynomial `P_n = (p_n).leadingCoeff⁻¹ • p_n`
private noncomputable def monicP (n : ℕ) : Polynomial ℝ :=
  (pSeq n).leadingCoeff⁻¹ • pSeq n

private lemma monicP_natDegree (n : ℕ) : (monicP n).natDegree = n := by
  unfold monicP
  rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul (inv_ne_zero (pSeq_props n).2.1.ne'),
    (pSeq_props n).1]

private lemma monicP_coeff_top (n : ℕ) : (monicP n).coeff n = 1 := by
  unfold monicP
  rw [Polynomial.coeff_smul, smul_eq_mul]
  have htop : (pSeq n).coeff n = (pSeq n).leadingCoeff := by
    rw [Polynomial.leadingCoeff, (pSeq_props n).1]
  rw [htop, inv_mul_cancel₀ (pSeq_props n).2.1.ne']

private lemma monicP_eq_sum (n : ℕ) :
    monicP n = ∑ j : Fin (n + 1), C ((monicP n).coeff j.1) * X ^ j.1 := by
  conv_lhs => rw [Polynomial.as_sum_range' (monicP n) (n + 1) (by rw [monicP_natDegree]; omega)]
  rw [Fin.sum_univ_eq_sum_range (fun j => C ((monicP n).coeff j) * X ^ j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext k
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial, eq_comm]

private lemma logInner_monicP_X_pow_lt (n i : ℕ) (hi : i < n) :
    logInner (monicP n) (X ^ i) = 0 := by
  unfold monicP
  rw [logInner_smul_left]
  have hdeg : (X ^ i : Polynomial ℝ).natDegree < n := by simp [hi]
  rw [logInner_pSeq_of_natDegree_lt hdeg, mul_zero]

private lemma logInner_monicP_X_pow_self (n : ℕ) :
    logInner (monicP n) (X ^ n) = (pSeq n).leadingCoeff⁻¹ ^ 2 := by
  have hsub_deg : (monicP n - X ^ n).natDegree < n ∨ n = 0 := by
    by_cases hn : n = 0
    · exact Or.inr hn
    · left
      by_cases hz : monicP n - X ^ n = 0
      · simp [hz]; omega
      · have hle : (monicP n - X ^ n).natDegree ≤ n := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · rw [monicP_natDegree]
          · simp
        have hcn : (monicP n - X ^ n).coeff n = 0 := by
          simp [monicP_coeff_top]
        by_contra hge
        have heq : (monicP n - X ^ n).natDegree = n := by omega
        have := Polynomial.leadingCoeff_ne_zero.mpr hz
        rw [Polynomial.leadingCoeff, heq] at this
        exact this hcn
  have hnorm : logInner (monicP n) (monicP n) = (pSeq n).leadingCoeff⁻¹ ^ 2 := by
    unfold monicP
    rw [logInner_smul_left, logInner_smul_right, (pSeq_props n).2.2.2]
    ring
  rw [← hnorm]
  rcases hsub_deg with hlt | rfl
  · have h0 : logInner (monicP n) (monicP n - X ^ n) = 0 := by
      change logInner ((pSeq n).leadingCoeff⁻¹ • pSeq n) (monicP n - X ^ n) = 0
      rw [logInner_smul_left, logInner_pSeq_of_natDegree_lt hlt, mul_zero]
    rw [logInner_sub_right] at h0
    linarith
  · have hm0 : monicP 0 = 1 := by
      have h := Polynomial.eq_C_of_natDegree_le_zero (le_of_eq (monicP_natDegree 0))
      rw [h, monicP_coeff_top 0]; simp
    simp [hm0]

private lemma hankelDet_succ_formula (n : ℕ) :
    (pSeq n).leadingCoeff ^ 2 = hankelDet n / hankelDet (n + 1) := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun j k =>
    if k = Fin.last n then (monicP n).coeff j.1 else if j = k then 1 else 0
  have hU_tri : U.BlockTriangular id := by
    intro j k hlt
    change k.1 < j.1 at hlt
    have hk_ne : k ≠ Fin.last n := by
      intro h; subst h; simp only [Fin.val_last] at hlt; omega
    have hjk : j ≠ k := by intro h; subst h; omega
    simp [U, hk_ne, hjk]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = Fin.last n
    · subst hi; simp [U, monicP_coeff_top]
    · simp [U, hi]
  let M := hankelMat (n + 1) * U
  have hM_last : ∀ i : Fin (n + 1), M i (Fin.last n) =
      if i = Fin.last n then (pSeq n).leadingCoeff⁻¹ ^ 2 else 0 := by
    intro i
    simp only [M, Matrix.mul_apply, U, Matrix.of_apply, ↓reduceIte]
    have hsum : ∑ j : Fin (n + 1), hankelMat (n + 1) i j * (monicP n).coeff j.1 =
        logInner (monicP n) (X ^ i.1) := by
      conv_rhs => rw [monicP_eq_sum n]
      rw [logInner_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [logInner_C_mul_left, logInner_X_pow]
      simp only [hankelMat, Matrix.of_apply]
      rw [add_comm i.1 j.1, mul_comm]
    rw [hsum]
    split_ifs with hi
    · subst hi; exact logInner_monicP_X_pow_self n
    · have hilt : i.1 < n := by
        have := i.2
        have hne : i.1 ≠ n := fun h => hi (Fin.ext h)
        omega
      exact logInner_monicP_X_pow_lt n i.1 hilt
  have hM_sub : M.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = hankelMat n := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, Matrix.mul_apply, U, Matrix.of_apply]
    have hj_ne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    simp only [hj_ne, ↓reduceIte]
    rw [Finset.sum_eq_single j.castSucc]
    · simp [hankelMat]
    · intro k _ hkj; simp [hkj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hM_det : M.det = (pSeq n).leadingCoeff⁻¹ ^ 2 * hankelDet n := by
    rw [Matrix.det_succ_column M (Fin.last n)]
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [hM_last, if_pos rfl, hM_sub]
      have hsign : (-1 : ℝ) ^ ((Fin.last n).1 + (Fin.last n).1) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul]
      rfl
    · intro i _ hi
      rw [hM_last, if_neg hi]; ring
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_eq : hankelDet (n + 1) = (pSeq n).leadingCoeff⁻¹ ^ 2 * hankelDet n := by
    calc hankelDet (n + 1) = (hankelMat (n + 1)).det * 1 := by simp [hankelDet]
      _ = (hankelMat (n + 1)).det * U.det := by rw [hU_det]
      _ = M.det := (Matrix.det_mul _ _).symm
      _ = (pSeq n).leadingCoeff⁻¹ ^ 2 * hankelDet n := hM_det
  have hD_pos : 0 < hankelDet (n + 1) := (hankel_posDef (n + 1)).2
  have hlc_ne : (pSeq n).leadingCoeff ≠ 0 := (pSeq_props n).2.1.ne'
  rw [eq_div_iff hD_pos.ne']
  rw [hdet_eq]
  field_simp [hlc_ne]

private lemma bSeq_sq_hankel (n : ℕ) :
    (bSeq n) ^ 2 = hankelDet (n + 2) * hankelDet n / (hankelDet (n + 1)) ^ 2 := by
  rw [bSeq_eq_leadingCoeff_div, div_pow, hankelDet_succ_formula n, hankelDet_succ_formula (n + 1)]
  have hD1 : hankelDet (n + 1) ≠ 0 := (hankel_posDef (n + 1)).2.ne'
  have hD2 : hankelDet (n + 2) ≠ 0 := (hankel_posDef (n + 2)).2.ne'
  field_simp [hD1, hD2]

private lemma monicP_subtop_coeff_eq_shiftedColDet (n : ℕ) (hn : 1 ≤ n) :
    (monicP n).coeff (n - 1) = -shiftedColDet n / hankelDet n := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k =>
    if k = last then (monicP n).coeff j.1 else if j = k then 1 else 0
  have hV_tri : V.BlockTriangular id := by
    intro j k hlt
    change k.1 < j.1 at hlt
    have hk_ne : k ≠ last := by
      intro h; subst h; simp only [last] at hlt; omega
    have hjk : j ≠ k := by intro h; subst h; omega
    simp [V, hk_ne, hjk]
  have hV_det : V.det = (monicP n).coeff (n - 1) := by
    rw [Matrix.det_of_isUpperTriangular hV_tri]
    rw [Finset.prod_eq_single last]
    · simp [V, last]
    · intro i _ hi; simp [V, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k => if k = last then -1 else 1
  have hD_det : D.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single last]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hprod : hankelMat n * V = shiftedColMat n * D := by
    ext i k
    by_cases hk : k = last
    · subst hk
      have hlhs : (hankelMat n * V) i last = ∑ j : Fin n, hankelMat n i j * (monicP n).coeff j.1 := by
        simp [Matrix.mul_apply, V]
      have hrhs : (shiftedColMat n * D) i last = -logMoment (i.1 + n) := by
        simp only [Matrix.mul_apply, D, Matrix.diagonal]
        rw [Finset.sum_eq_single last]
        · simp only [shiftedColMat, Matrix.of_apply, last]
          have hnotlt : ¬ (n - 1 + 1 < n) := by omega
          simp [hnotlt]
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hlhs, hrhs]
      have horth : logInner (monicP n) (X ^ i.1) = 0 := logInner_monicP_X_pow_lt n i.1 i.2
      rw [monicP_eq_sum n, Fin.sum_univ_castSucc, logInner_add_left, logInner_sum_left] at horth
      simp only [Fin.val_last, Fin.val_castSucc, monicP_coeff_top, map_one, one_mul, logInner_X_pow] at horth
      have hsum : ∑ j : Fin n, hankelMat n i j * (monicP n).coeff j.1 =
          ∑ j : Fin n, logInner (C ((monicP n).coeff j.1) * X ^ j.1) (X ^ i.1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [logInner_C_mul_left, logInner_X_pow]
        simp only [hankelMat, Matrix.of_apply]
        rw [add_comm i.1 j.1, mul_comm]
      rw [hsum]
      rw [add_comm n i.1] at horth
      linarith
    · simp only [Matrix.mul_apply, V, Matrix.of_apply, hk, ↓reduceIte, D, Matrix.diagonal]
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
      · have hklt : k.1 + 1 < n := by
          have := k.2
          have hne : k.1 ≠ n - 1 := fun h => hk (Fin.ext h)
          omega
        simp [hankelMat, shiftedColMat, hk, hklt]
      · intro j _ hjk; simp [hjk]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hjk; simp [hjk]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet : hankelDet n * (monicP n).coeff (n - 1) = -shiftedColDet n := by
    have h1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_mul, hV_det, hD_det] at h1
    have hn0 : n ≠ 0 := by omega
    simp only [hankelDet, shiftedColDet, hn0, ↓reduceIte] at h1 ⊢
    linarith
  have hD_pos : 0 < hankelDet n := (hankel_posDef n).2
  rw [eq_div_iff hD_pos.ne']
  linarith

private lemma aSeq_hankel (n : ℕ) :
    aSeq n = shiftedColDet (n + 1) / hankelDet (n + 1) - shiftedColDet n / hankelDet n := by
  have hrec_monic : (X * monicP n).coeff n = (monicP (n + 1)).coeff n + aSeq n := by
    have hlc_ne : (pSeq n).leadingCoeff ≠ 0 := (pSeq_props n).2.1.ne'
    have hlc1_ne : (pSeq (n + 1)).leadingCoeff ≠ 0 := (pSeq_props (n + 1)).2.1.ne'
    have hmul : X * monicP n = (pSeq n).leadingCoeff⁻¹ • (X * pSeq n) := by
      unfold monicP; rw [mul_smul_comm]
    rw [hmul]
    cases n with
    | zero =>
      rw [recurrence_zero]
      simp only [Polynomial.coeff_smul, Polynomial.coeff_add, smul_eq_mul]
      have h0 : (pSeq 0).coeff 0 = (pSeq 0).leadingCoeff := by rw [Polynomial.leadingCoeff, (pSeq_props 0).1]
      rw [h0, bSeq_eq_leadingCoeff_div 0]
      unfold monicP
      simp only [Polynomial.coeff_smul, smul_eq_mul]
      field_simp [hlc_ne, hlc1_ne]
    | succ m =>
      rw [recurrence_succ m]
      simp only [Polynomial.coeff_smul, Polynomial.coeff_add, smul_eq_mul]
      have hm0 : (pSeq m).coeff (m + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(pSeq_props m).1]; omega)
      have hm1 : (pSeq (m + 1)).coeff (m + 1) = (pSeq (m + 1)).leadingCoeff := by
        rw [Polynomial.leadingCoeff, (pSeq_props (m + 1)).1]
      rw [hm0, hm1, bSeq_eq_leadingCoeff_div (m + 1)]
      unfold monicP
      simp only [Polynomial.coeff_smul, smul_eq_mul, mul_zero, add_zero]
      field_simp [hlc_ne, hlc1_ne]
  have hs1 : (monicP (n + 1)).coeff n = -shiftedColDet (n + 1) / hankelDet (n + 1) := by
    simpa using monicP_subtop_coeff_eq_shiftedColDet (n + 1) (by omega)
  cases n with
  | zero =>
    have h0 : (X * monicP 0).coeff 0 = 0 := by simp
    have hG0 : shiftedColDet 0 = 0 := by simp [shiftedColDet]
    rw [h0, hs1, neg_div] at hrec_monic
    rw [hG0, zero_div, sub_zero]
    linarith
  | succ m =>
    have hs0 : (X * monicP (m + 1)).coeff (m + 1) = -shiftedColDet (m + 1) / hankelDet (m + 1) := by
      rw [Polynomial.coeff_X_mul]
      simpa using monicP_subtop_coeff_eq_shiftedColDet (m + 1) (by omega)
    rw [hs0, hs1, neg_div, neg_div] at hrec_monic
    linarith

private lemma christoffel_darboux (n : ℕ) (x y : ℝ) :
    (x - y) * (∑ k ∈ Finset.range (n + 1), (pSeq k).eval x * (pSeq k).eval y) =
      bSeq n * ((pSeq (n + 1)).eval x * (pSeq n).eval y - (pSeq n).eval x * (pSeq (n + 1)).eval y) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have hx := congrArg (Polynomial.eval x) recurrence_zero
    have hy := congrArg (Polynomial.eval y) recurrence_zero
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_smul,
      smul_eq_mul] at hx hy
    have hdiff : x * (pSeq 0).eval x * (pSeq 0).eval y - y * (pSeq 0).eval y * (pSeq 0).eval x =
        (bSeq 0 * (pSeq 1).eval x + aSeq 0 * (pSeq 0).eval x) * (pSeq 0).eval y -
        (bSeq 0 * (pSeq 1).eval y + aSeq 0 * (pSeq 0).eval y) * (pSeq 0).eval x := by
      rw [← hx, ← hy]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hx := congrArg (Polynomial.eval x) (recurrence_succ n)
    have hy := congrArg (Polynomial.eval y) (recurrence_succ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_smul,
      smul_eq_mul] at hx hy
    have hstep : (x - y) * ((pSeq (n + 1)).eval x * (pSeq (n + 1)).eval y) =
        (bSeq (n + 1) * (pSeq (n + 2)).eval x + aSeq (n + 1) * (pSeq (n + 1)).eval x + bSeq n * (pSeq n).eval x) *
          (pSeq (n + 1)).eval y -
        (bSeq (n + 1) * (pSeq (n + 2)).eval y + aSeq (n + 1) * (pSeq (n + 1)).eval y + bSeq n * (pSeq n).eval y) *
          (pSeq (n + 1)).eval x := by
      rw [← hx, ← hy]; ring
    linarith

/-! ### Part 5: Explicit Low Degrees (`n ≤ 2`) -/

private lemma logInner_C_X_pow (c : ℝ) (k : ℕ) :
    logInner (C c) (X ^ k) = c * logMoment k := by
  have h : C c = C c * (X ^ 0 : Polynomial ℝ) := by simp
  rw [h, logInner_C_mul_left, logInner_X_pow, zero_add]

private lemma logInner_X_left (k : ℕ) : logInner X (X ^ k) = logMoment (1 + k) := by
  simpa using logInner_X_pow 1 k

private lemma logInner_X_right (k : ℕ) : logInner (X ^ k) X = logMoment (k + 1) := by
  simpa using logInner_X_pow k 1

private lemma logInner_X_X : logInner X X = logMoment 2 := by
  simpa using logInner_X_pow 1 1

private lemma logInner_X_one : logInner X 1 = logMoment 1 := by
  simpa using logInner_X_pow 1 0

private lemma logInner_C_one (c : ℝ) : logInner (C c) 1 = c * logMoment 0 := by
  simpa using logInner_C_X_pow c 0

private lemma logInner_C_X (c : ℝ) : logInner (C c) X = c * logMoment 1 := by
  simpa using logInner_C_X_pow c 1

private lemma logInner_C_C (a b : ℝ) : logInner (C a) (C b) = a * b * logMoment 0 := by
  rw [show C b = b • (1 : Polynomial ℝ) by simp [Polynomial.smul_eq_C_mul],
    logInner_smul_right, logInner_C_one]
  ring

private lemma pSeq_zero_explicit : pSeq 0 = 1 := by
  refine (pSeq_unique_at 0 1 (by simp) (by simp) (fun k hk => by omega) ?_).symm
  have h1 : (1 : Polynomial ℝ) = X ^ 0 := by simp
  rw [h1, logInner_X_pow]
  norm_num [logMoment]

private lemma pSeq_one_explicit : pSeq 1 = (12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ)) := by
  let q : Polynomial ℝ := X - C (1 / 4 : ℝ)
  let c : ℝ := 12 / Real.sqrt 7
  have hc_pos : 0 < c := by positivity
  have hq_deg : q.natDegree = 1 := by
    simp only [q]
    compute_degree!
  have hq_lc : q.leadingCoeff = 1 := by
    simp only [q, Polynomial.leadingCoeff, hq_deg, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  have hdeg : (c • q).natDegree = 1 := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc_pos.ne', hq_deg]
  have hlc : 0 < (c • q).leadingCoeff := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hq_lc, mul_one]
    exact hc_pos
  have hq0 : logInner q 1 = 0 := by
    simp only [q]
    rw [logInner_sub_left, logInner_X_one, logInner_C_one]
    norm_num [logMoment]
  have hqq : logInner q q = 7 / 144 := by
    simp only [q]
    rw [logInner_sub_left, logInner_sub_right, logInner_sub_right,
      logInner_X_X, logInner_symm X (C _), logInner_C_X, logInner_C_C]
    norm_num [logMoment]
  refine (pSeq_unique_at 1 (c • q) hdeg hlc ?_ ?_).symm
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [pSeq_zero_explicit, logInner_smul_left, hq0, mul_zero]
  · rw [logInner_smul_left, logInner_smul_right, hqq]
    have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h7ne : Real.sqrt 7 ≠ 0 := by positivity
    dsimp only [c]
    field_simp [h7ne]
    nlinarith

private lemma pSeq_two_explicit :
    pSeq 2 = (180 * Real.sqrt (7 / 647)) • (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) := by
  let q : Polynomial ℝ := X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)
  let c : ℝ := 180 * Real.sqrt (7 / 647)
  have hc_pos : 0 < c := by positivity
  have hq_deg : q.natDegree = 2 := by
    simp only [q]
    compute_degree!
  have hq_lc : q.leadingCoeff = 1 := by
    simp only [q, Polynomial.leadingCoeff, hq_deg, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hdeg : (c • q).natDegree = 2 := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc_pos.ne', hq_deg]
  have hlc : 0 < (c • q).leadingCoeff := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hq_lc, mul_one]
    exact hc_pos
  have hq_pow : ∀ k : ℕ, logInner q (X ^ k) =
      logMoment (2 + k) - (5 / 7 : ℝ) * logMoment (1 + k) + (17 / 252 : ℝ) * logMoment k := by
    intro k
    simp only [q]
    rw [logInner_add_left, logInner_sub_left, logInner_X_pow,
      logInner_C_mul_left, logInner_X_left, logInner_C_X_pow]
  have hq0 : logInner q 1 = 0 := by
    rw [show (1 : Polynomial ℝ) = X ^ 0 by simp, hq_pow 0]
    norm_num [logMoment]
  have hq1 : logInner q X = 0 := by
    rw [show (X : Polynomial ℝ) = X ^ 1 by simp, hq_pow 1]
    norm_num [logMoment]
  have hqq : logInner q q = 647 / 226800 := by
    have hq_expand : logInner q q =
        logInner q (X ^ 2) - (5 / 7 : ℝ) * logInner q (X ^ 1) + (17 / 252 : ℝ) * logInner q (X ^ 0) := by
      conv_lhs => rhs; unfold q
      rw [logInner_add_right, logInner_sub_right, logInner_C_mul_right,
        show C (17 / 252 : ℝ) = (17 / 252 : ℝ) • (X ^ 0 : Polynomial ℝ) by simp [Polynomial.smul_eq_C_mul],
        logInner_smul_right, pow_one]
    rw [hq_expand, hq_pow 2, hq_pow 1, hq_pow 0]
    norm_num [logMoment]
  refine (pSeq_unique_at 2 (c • q) hdeg hlc ?_ ?_).symm
  · intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [pSeq_zero_explicit, logInner_smul_left, hq0, mul_zero]
    · rw [pSeq_one_explicit, logInner_smul_left, logInner_smul_right, logInner_sub_right,
        hq1, show C (1 / 4 : ℝ) = (1 / 4 : ℝ) • (1 : Polynomial ℝ) by simp [Polynomial.smul_eq_C_mul],
        logInner_smul_right, hq0]
      ring
  · rw [logInner_smul_left, logInner_smul_right, hqq]
    have hsq : (Real.sqrt (7 / 647)) ^ 2 = 7 / 647 := Real.sq_sqrt (by norm_num)
    dsimp only [c]
    nlinarith

private lemma logInner_X_pSeq_self_sq_zero :
    logInner (X * pSeq 0) (X * pSeq 0) = bSeq 0 ^ 2 + aSeq 0 ^ 2 := by
  rw [recurrence_zero, logInner_add_left, logInner_add_right, logInner_add_right,
    logInner_smul_left, logInner_smul_left, logInner_smul_left, logInner_smul_left,
    logInner_smul_right, logInner_smul_right, logInner_smul_right, logInner_smul_right,
    (pSeq_props 1).2.2.2, (pSeq_props 0).2.2.2, (pSeq_props 1).2.2.1 0 (by omega),
    logInner_symm (pSeq 0) (pSeq 1), (pSeq_props 1).2.2.1 0 (by omega)]
  ring

private lemma logInner_X_pSeq_self_sq_succ (n : ℕ) :
    logInner (X * pSeq (n + 1)) (X * pSeq (n + 1)) =
      bSeq (n + 1) ^ 2 + aSeq (n + 1) ^ 2 + bSeq n ^ 2 := by
  have h01 : logInner (pSeq (n + 1)) (pSeq n) = 0 := (pSeq_props (n + 1)).2.2.1 n (by omega)
  have h02 : logInner (pSeq (n + 2)) (pSeq n) = 0 := (pSeq_props (n + 2)).2.2.1 n (by omega)
  have h12 : logInner (pSeq (n + 2)) (pSeq (n + 1)) = 0 := (pSeq_props (n + 2)).2.2.1 (n + 1) (by omega)
  have h10 : logInner (pSeq n) (pSeq (n + 1)) = 0 := by rw [logInner_symm]; exact h01
  have h20 : logInner (pSeq n) (pSeq (n + 2)) = 0 := by rw [logInner_symm]; exact h02
  have h21 : logInner (pSeq (n + 1)) (pSeq (n + 2)) = 0 := by rw [logInner_symm]; exact h12
  rw [recurrence_succ n]
  simp only [logInner_add_left, logInner_add_right, logInner_smul_left, logInner_smul_right,
    (pSeq_props n).2.2.2, (pSeq_props (n + 1)).2.2.2, (pSeq_props (n + 2)).2.2.2,
    h01, h02, h12, h10, h20, h21]
  ring

private lemma explicit_ab_values :
    aSeq 0 = 1 / 4 ∧ bSeq 0 ^ 2 = 7 / 144 ∧
    aSeq 1 = 13 / 28 ∧ bSeq 1 ^ 2 = 647 / 11025 ∧
    aSeq 2 = 8795 / 18116 ∧ bSeq 2 ^ 2 = 71180289 / 1172105200 := by
  have ha0 : aSeq 0 = 1 / 4 := by
    unfold aSeq
    rw [pSeq_zero_explicit, mul_one, show (X : Polynomial ℝ) = X ^ 1 by simp,
      show (1 : Polynomial ℝ) = X ^ 0 by simp, logInner_X_pow]
    norm_num [logMoment]
  have hb0 : bSeq 0 ^ 2 = 7 / 144 := by
    have h := logInner_X_pSeq_self_sq_zero
    rw [pSeq_zero_explicit, mul_one, show (X : Polynomial ℝ) = X ^ 1 by simp, logInner_X_pow, ha0] at h
    norm_num [logMoment] at h
    linarith
  have hq1_mul : ∀ (f : Polynomial ℝ),
      logInner (X * (X - C (1 / 4 : ℝ))) f =
        logInner (X ^ 2) f - (1 / 4 : ℝ) * logInner (X ^ 1) f := by
    intro f
    have h : X * (X - C (1 / 4 : ℝ)) = X ^ 2 - C (1 / 4 : ℝ) * X ^ 1 := by ring
    rw [h, logInner_sub_left, logInner_C_mul_left]
  have ha1 : aSeq 1 = 13 / 28 := by
    unfold aSeq
    rw [pSeq_one_explicit, mul_smul_comm, logInner_smul_left, logInner_smul_right, hq1_mul,
      logInner_sub_right, logInner_sub_right, logInner_X_right, logInner_X_right,
      logInner_symm (X ^ 2) (C _), logInner_symm (X ^ 1) (C _),
      logInner_C_X_pow, logInner_C_X_pow]
    have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h7ne : Real.sqrt 7 ≠ 0 := by positivity
    norm_num [logMoment]
    field_simp [h7ne]
    nlinarith
  have hb1 : bSeq 1 ^ 2 = 647 / 11025 := by
    have h := logInner_X_pSeq_self_sq_succ 0
    rw [pSeq_one_explicit, mul_smul_comm, logInner_smul_left, logInner_smul_right, hq1_mul,
      logInner_symm (X ^ 2), logInner_symm (X ^ 1), hq1_mul, hq1_mul,
      logInner_X_pow, logInner_X_pow, logInner_X_pow, ha1, hb0] at h
    have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    simp only [pow_one, logInner_X_X] at h
    norm_num [logMoment] at h
    have hlhs : 12 / Real.sqrt 7 * (12 / Real.sqrt 7 * (113 / 7200 : ℝ)) =
        144 * (113 / 7200) / (Real.sqrt 7) ^ 2 := by ring
    rw [hlhs, h7] at h
    linarith
  have hq2_X_eq : X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) =
      X ^ 3 - C (5 / 7 : ℝ) * X ^ 2 + C (17 / 252 : ℝ) * X ^ 1 := by ring
  have hq2_X_inner : ∀ k : ℕ,
      logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) (X ^ k) =
        logMoment (3 + k) - (5 / 7 : ℝ) * logMoment (2 + k) + (17 / 252 : ℝ) * logMoment (1 + k) := by
    intro k
    rw [hq2_X_eq, logInner_add_left, logInner_sub_left, logInner_X_pow,
      logInner_C_mul_left, logInner_X_pow, logInner_C_mul_left, logInner_X_pow]
  have ha2 : aSeq 2 = 8795 / 18116 := by
    unfold aSeq
    rw [pSeq_two_explicit, mul_smul_comm, logInner_smul_left, logInner_smul_right]
    have hinner : logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)))
        (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) =
        logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) (X ^ 2) -
        (5 / 7 : ℝ) * logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) (X ^ 1) +
        (17 / 252 : ℝ) * logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) (X ^ 0) := by
      rw [logInner_add_right, logInner_sub_right, logInner_C_mul_right,
        show C (17 / 252 : ℝ) = (17 / 252 : ℝ) • (X ^ 0 : Polynomial ℝ) by simp [Polynomial.smul_eq_C_mul],
        logInner_smul_right, pow_one]
    rw [hinner, hq2_X_inner 2, hq2_X_inner 1, hq2_X_inner 0]
    have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h647 : (Real.sqrt 647) ^ 2 = 647 := Real.sq_sqrt (by norm_num)
    norm_num [logMoment]
    have hlhs : 180 * (Real.sqrt 7 / Real.sqrt 647) * (180 * (Real.sqrt 7 / Real.sqrt 647) * (1759 / 1270080 : ℝ)) =
        180 * 180 * (1759 / 1270080) * (Real.sqrt 7) ^ 2 / (Real.sqrt 647) ^ 2 := by ring
    rw [hlhs, h7, h647]
    norm_num
  have hb2 : bSeq 2 ^ 2 = 71180289 / 1172105200 := by
    have h := logInner_X_pSeq_self_sq_succ 1
    rw [pSeq_two_explicit, mul_smul_comm, logInner_smul_left, logInner_smul_right] at h
    have hinner : logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)))
        (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) =
        logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) (X ^ 3) -
        (5 / 7 : ℝ) * logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) (X ^ 2) +
        (17 / 252 : ℝ) * logInner (X * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) (X ^ 1) := by
      conv_lhs => rhs; rw [hq2_X_eq]
      rw [logInner_add_right, logInner_sub_right, logInner_C_mul_right, logInner_C_mul_right]
    rw [hinner, hq2_X_inner 3, hq2_X_inner 2, hq2_X_inner 1, ha2, hb1] at h
    have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h647 : (Real.sqrt 647) ^ 2 = 647 := Real.sq_sqrt (by norm_num)
    norm_num [logMoment] at h
    have hlhs : 180 * (Real.sqrt 7 / Real.sqrt 647) * (180 * (Real.sqrt 7 / Real.sqrt 647) * (28949 / 28576800 : ℝ)) =
        180 * 180 * (28949 / 28576800) * (Real.sqrt 7) ^ 2 / (Real.sqrt 647) ^ 2 := by ring
    rw [hlhs, h7, h647] at h
    linarith
  exact ⟨ha0, hb0, ha1, hb1, ha2, hb2⟩

/-! ### Part 6: Strict Bounds on Recurrence Coefficients -/

private lemma strict_coeff_bounds :
    (∀ n, 0 < aSeq n ∧ aSeq n < 1 ∧ 0 < bSeq n ∧ bSeq n < 1 / 2) ∧
    bSeq 0 ^ 2 < aSeq 0 * (1 - aSeq 0) ∧
    (∀ n, bSeq (n + 1) ^ 2 + bSeq n ^ 2 < aSeq (n + 1) * (1 - aSeq (n + 1))) := by
  have hweight_pos : ∀ (n : ℕ) (w : Polynomial ℝ),
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w.eval x) →
      0 < logInner (w * pSeq n) (pSeq n) := by
    intro n w hw
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_eval_ne_zero_Ioo (pSeq_ne_zero n)
    unfold logInner
    have hcont : ContinuousOn (fun x : ℝ => (w * pSeq n).eval x * (pSeq n).eval x * Real.log (1 / x))
        (Set.Ioo 0 1) :=
      (((w * pSeq n).continuous.mul (pSeq n).continuous).continuousOn).mul continuousOn_log_one_div
    refine integral_pos_of_nonneg_of_pos_at hcont (integrableOn_poly_mul_poly_log (w * pSeq n) (pSeq n))
      (fun x hx => ?_) hx₀ ?_
    · have heq : (w * pSeq n).eval x * (pSeq n).eval x * Real.log (1 / x) =
          w.eval x * ((pSeq n).eval x * (pSeq n).eval x * Real.log (1 / x)) := by
        simp only [Polynomial.eval_mul]; ring
      rw [heq]
      exact mul_nonneg (hw x hx).le (mul_nonneg (mul_self_nonneg _) (log_one_div_pos hx.1 hx.2).le)
    · have heq : (w * pSeq n).eval x₀ * (pSeq n).eval x₀ * Real.log (1 / x₀) =
          w.eval x₀ * ((pSeq n).eval x₀ * (pSeq n).eval x₀ * Real.log (1 / x₀)) := by
        simp only [Polynomial.eval_mul]; ring
      rw [heq]
      exact mul_pos (hw x₀ hx₀) (mul_pos (mul_self_pos.mpr hfx₀) (log_one_div_pos hx₀.1 hx₀.2))
  have ha_pos : ∀ n, 0 < aSeq n := fun n =>
    hweight_pos n X (fun x hx => by simpa using hx.1)
  have ha_lt_one : ∀ n, aSeq n < 1 := by
    intro n
    have h := hweight_pos n (1 - X) (fun x hx => by simp; linarith [hx.2])
    have heq : (1 - X) * pSeq n = pSeq n - X * pSeq n := by ring
    rw [heq, logInner_sub_left, (pSeq_props n).2.2.2] at h
    unfold aSeq; linarith
  have hx1x : ∀ n, 0 < aSeq n - logInner (X * pSeq n) (X * pSeq n) := by
    intro n
    have h := hweight_pos n (X * (1 - X)) (fun x hx => by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      exact mul_pos hx.1 (by linarith [hx.2]))
    have heq : X * (1 - X) * pSeq n = X * pSeq n - X * (X * pSeq n) := by ring
    rw [heq, logInner_sub_left, logInner_X_mul (X * pSeq n) (pSeq n)] at h
    unfold aSeq; linarith
  have hb0_strict : bSeq 0 ^ 2 < aSeq 0 * (1 - aSeq 0) := by
    have h := hx1x 0
    rw [logInner_X_pSeq_self_sq_zero] at h
    nlinarith
  have hbs_strict : ∀ n, bSeq (n + 1) ^ 2 + bSeq n ^ 2 < aSeq (n + 1) * (1 - aSeq (n + 1)) := by
    intro n
    have h := hx1x (n + 1)
    rw [logInner_X_pSeq_self_sq_succ n] at h
    nlinarith
  have hb_lt_half : ∀ n, bSeq n < 1 / 2 := by
    intro n
    have hsq : bSeq n ^ 2 < 1 / 4 := by
      cases n with
      | zero =>
        have h1 := hb0_strict
        have h2 : aSeq 0 * (1 - aSeq 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (aSeq 0 - 1 / 2)]
        linarith
      | succ m =>
        have h1 := hbs_strict m
        have h2 : aSeq (m + 1) * (1 - aSeq (m + 1)) ≤ 1 / 4 := by nlinarith [sq_nonneg (aSeq (m + 1) - 1 / 2)]
        have h3 : 0 ≤ bSeq m ^ 2 := sq_nonneg _
        linarith
    nlinarith [bSeq_pos n]
  exact ⟨fun n => ⟨ha_pos n, ha_lt_one n, bSeq_pos n, hb_lt_half n⟩, hb0_strict, hbs_strict⟩

/-! ### Part 7: Roots in `(0, 1)`, Sign at `0`, Confluent CD, and Strict Interlacing -/

private lemma poly_factor_even_Ioo (f : Polynomial ℝ) (hf : f ≠ 0)
    (heven : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Even (f.rootMultiplicity r)) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f.eval x) ∨ (∀ x ∈ Set.Ioo (0 : ℝ) 1, f.eval x ≤ 0) := by
  classical
  -- Factor out all roots of f in (0, 1) by strong induction on f.natDegree
  suffices ∀ (d : ℕ) (f : Polynomial ℝ), f.natDegree ≤ d → f ≠ 0 →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, Even (f.rootMultiplicity r)) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f.eval x) ∨ (∀ x ∈ Set.Ioo (0 : ℝ) 1, f.eval x ≤ 0) from
    this f.natDegree f le_rfl hf heven
  intro d
  induction d with
  | zero =>
    intro f hdeg _ _
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg]
    rcases le_total 0 (f.coeff 0) with h | h
    · exact Or.inl fun x _ => by simpa using h
    · exact Or.inr fun x _ => by simpa using h
  | succ d ih =>
    intro f hdeg hf heven
    by_cases hroot : ∃ r ∈ Set.Ioo (0 : ℝ) 1, f.eval r = 0
    · obtain ⟨r, hr, hfr⟩ := hroot
      have hm_pos : 0 < f.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hf).mpr hfr
      have hm_even := heven r hr
      obtain ⟨k, hk⟩ := hm_even
      have h2le : 2 ≤ f.rootMultiplicity r := by omega
      have hdvd : (X - C r) ^ 2 ∣ f :=
        dvd_trans (pow_dvd_pow (X - C r) h2le) (Polynomial.pow_rootMultiplicity_dvd f r)
      obtain ⟨g, hfg⟩ := hdvd
      have hg_ne : g ≠ 0 := by intro hg0; rw [hg0, mul_zero] at hfg; exact hf hfg
      have hX2_ne : ((X - C r) ^ 2 : Polynomial ℝ) ≠ 0 := pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
      have hX2_deg : ((X - C r) ^ 2 : Polynomial ℝ).natDegree = 2 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      have hg_deg : g.natDegree ≤ d := by
        have := Polynomial.natDegree_mul hX2_ne hg_ne
        rw [← hfg, hX2_deg] at this
        omega
      have hg_even : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Even (g.rootMultiplicity s) := by
        intro s hs
        have hmul_mult : f.rootMultiplicity s =
            ((X - C r) ^ 2).rootMultiplicity s + g.rootMultiplicity s := by
          rw [hfg, Polynomial.rootMultiplicity_mul (mul_ne_zero hX2_ne hg_ne)]
        have hX2_mult : ((X - C r) ^ 2).rootMultiplicity s = if s = r then 2 else 0 := by
          rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_sub_C_ne_zero r)),
            Polynomial.rootMultiplicity_X_sub_C]
          split_ifs <;> ring
        have hf_even := heven s hs
        rw [hmul_mult, hX2_mult] at hf_even
        split_ifs at hf_even with hsr
        · obtain ⟨m, hm⟩ := hf_even
          exact ⟨m - 1, by omega⟩
        · simpa using hf_even
      rcases ih g hg_deg hg_ne hg_even with hpos | hneg
      · left; intro x hx
        rw [hfg, Polynomial.eval_mul, Polynomial.eval_pow]
        exact mul_nonneg (sq_nonneg _) (hpos x hx)
      · right; intro x hx
        rw [hfg, Polynomial.eval_mul, Polynomial.eval_pow]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg x hx)
    · -- No roots in (0, 1): f has constant sign on (0, 1) by IVT!
      push Not at hroot
      have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
      rcases lt_or_gt_of_ne (hroot (1 / 2) hhalf) with hneg | hpos
      · right; intro x hx
        by_contra hgt
        push Not at hgt
        rcases lt_or_gt_of_ne (show x ≠ 1 / 2 by intro h; subst h; linarith) with hlt | hgt'
        · have hsub := intermediate_value_Ioo' hlt.le f.continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Set.Ioo (f.eval (1 / 2)) (f.eval x) := ⟨hneg, hgt⟩
          obtain ⟨c, hc, hfc⟩ := hsub h0mem
          exact hroot c ⟨lt_trans hx.1 hc.1, lt_trans hc.2 (by norm_num)⟩ hfc
        · have hsub := intermediate_value_Ioo hgt'.le f.continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Set.Ioo (f.eval (1 / 2)) (f.eval x) := ⟨hneg, hgt⟩
          obtain ⟨c, hc, hfc⟩ := hsub h0mem
          exact hroot c ⟨lt_trans (by norm_num) hc.1, lt_trans hc.2 hx.2⟩ hfc
      · left; intro x hx
        by_contra hlt_zero
        push Not at hlt_zero
        rcases lt_or_gt_of_ne (show x ≠ 1 / 2 by intro h; subst h; linarith) with hlt | hgt'
        · have hsub := intermediate_value_Ioo hlt.le f.continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Set.Ioo (f.eval x) (f.eval (1 / 2)) := ⟨hlt_zero, hpos⟩
          obtain ⟨c, hc, hfc⟩ := hsub h0mem
          exact hroot c ⟨lt_trans hx.1 hc.1, lt_trans hc.2 (by norm_num)⟩ hfc
        · have hsub := intermediate_value_Ioo' hgt'.le f.continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Set.Ioo (f.eval x) (f.eval (1 / 2)) := ⟨hlt_zero, hpos⟩
          obtain ⟨c, hc, hfc⟩ := hsub h0mem
          exact hroot c ⟨lt_trans (by norm_num) hc.1, lt_trans hc.2 hx.2⟩ hfc

private lemma pSeq_roots_spec (n : ℕ) :
    ∃ r : Fin n → ℝ,
      StrictMono r ∧
      (∀ i, 0 < r i ∧ r i < 1) ∧
      pSeq n = C (pSeq n).leadingCoeff * ∏ i : Fin n, (X - C (r i)) := by
  classical
  let S : Finset ℝ := (pSeq n).roots.toFinset.filter fun r =>
    0 < r ∧ r < 1 ∧ Odd ((pSeq n).rootMultiplicity r)
  have hS_sub : S ⊆ (pSeq n).roots.toFinset := Finset.filter_subset _ _
  have hS_le : S.card ≤ n := by
    calc S.card ≤ (pSeq n).roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ (pSeq n).roots.card := Multiset.toFinset_card_le _
      _ ≤ (pSeq n).natDegree := Polynomial.card_roots' _
      _ = n := (pSeq_props n).1
  have hS_ge : n ≤ S.card := by
    by_contra hlt
    push Not at hlt
    let q : Polynomial ℝ := ∏ r ∈ S, (X - C r)
    have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
    have hq_ne : q ≠ 0 := hq_monic.ne_zero
    have hq_deg : q.natDegree = S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r]
      simp
    have horth : logInner (pSeq n) q = 0 := logInner_pSeq_of_natDegree_lt (by rw [hq_deg]; exact hlt)
    have hprod_ne : pSeq n * q ≠ 0 := mul_ne_zero (pSeq_ne_zero n) hq_ne
    have heven : ∀ a ∈ Set.Ioo (0 : ℝ) 1, Even ((pSeq n * q).rootMultiplicity a) := by
      intro a ha
      rw [Polynomial.rootMultiplicity_mul hprod_ne]
      have hq_mult : q.rootMultiplicity a = if a ∈ S then 1 else 0 := by
        -- q is product of distinct linear factors (X - C r)
        have h : ∀ T : Finset ℝ, (∏ r ∈ T, (X - C r)).rootMultiplicity a = if a ∈ T then 1 else 0 := by
          intro T
          induction T using Finset.induction with
          | empty =>
            rw [Finset.prod_empty, if_neg (Finset.notMem_empty a)]
            exact Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => by simp [Polynomial.IsRoot] at h)
          | insert b T hb ih =>
            have hne1 : X - C b ≠ 0 := Polynomial.X_sub_C_ne_zero b
            have hne2 : (∏ r ∈ T, (X - C r)) ≠ 0 :=
              (Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r).ne_zero
            rw [Finset.prod_insert hb, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
              Polynomial.rootMultiplicity_X_sub_C, ih]
            by_cases hab : a = b
            · subst hab; simp [hb]
            · simp [hab]
        exact h S
      rw [hq_mult]
      by_cases haS : a ∈ S
      · rw [if_pos haS]
        have hodd : Odd ((pSeq n).rootMultiplicity a) := (Finset.mem_filter.mp haS).2.2.2
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
      · rw [if_neg haS, add_zero]
        by_contra hnot_even
        rw [Nat.not_even_iff_odd] at hnot_even
        have hmem_roots : a ∈ (pSeq n).roots := by
          rw [Polynomial.mem_roots (pSeq_ne_zero n)]
          exact (Polynomial.rootMultiplicity_pos (pSeq_ne_zero n)).mp (by obtain ⟨k, hk⟩ := hnot_even; omega)
        exact haS (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem_roots, ha.1, ha.2, hnot_even⟩)
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_eval_ne_zero_Ioo hprod_ne
    have hcont : ContinuousOn (fun x : ℝ => (pSeq n * q).eval x * Real.log (1 / x)) (Set.Ioo 0 1) :=
      (pSeq n * q).continuous.continuousOn.mul continuousOn_log_one_div
    rcases poly_factor_even_Ioo (pSeq n * q) hprod_ne heven with hnn | hnp
    · have hpos : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, (pSeq n * q).eval x * Real.log (1 / x) := by
        refine integral_pos_of_nonneg_of_pos_at hcont (integrableOn_poly_log (pSeq n * q))
          (fun x hx => mul_nonneg (hnn x hx) (log_one_div_pos hx.1 hx.2).le) hx₀ ?_
        have hgt : 0 < (pSeq n * q).eval x₀ := lt_of_le_of_ne (hnn x₀ hx₀) hfx₀.symm
        exact mul_pos hgt (log_one_div_pos hx₀.1 hx₀.2)
      have heq : (∫ x in Set.Ioo (0 : ℝ) 1, (pSeq n * q).eval x * Real.log (1 / x)) = logInner (pSeq n) q := by
        unfold logInner; congr 1; ext x; simp [Polynomial.eval_mul]
      linarith
    · have hpos : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, -((pSeq n * q).eval x * Real.log (1 / x)) := by
        refine integral_pos_of_nonneg_of_pos_at hcont.neg (integrableOn_poly_log (pSeq n * q)).neg
          (fun x hx => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hnp x hx) (log_one_div_pos hx.1 hx.2).le))
          hx₀ ?_
        have hlt0 : (pSeq n * q).eval x₀ < 0 := lt_of_le_of_ne (hnp x₀ hx₀) hfx₀
        exact neg_pos.mpr (mul_neg_of_neg_of_pos hlt0 (log_one_div_pos hx₀.1 hx₀.2))
      rw [MeasureTheory.integral_neg] at hpos
      have heq : (∫ x in Set.Ioo (0 : ℝ) 1, (pSeq n * q).eval x * Real.log (1 / x)) = logInner (pSeq n) q := by
        unfold logInner; congr 1; ext x; simp [Polynomial.eval_mul]
      linarith
  have hS_card : S.card = n := le_antisymm hS_le hS_ge
  let e : Fin n ↪o ℝ := S.orderEmbOfFin hS_card
  refine ⟨e, e.strictMono, ?_, ?_⟩
  · intro i
    have hmem : e i ∈ S := Finset.orderEmbOfFin_mem S hS_card i
    have hf := (Finset.mem_filter.mp hmem).2
    exact ⟨hf.1, hf.2.1⟩
  · -- Show pSeq n = C (pSeq n).leadingCoeff * ∏ i : Fin n, (X - C (e i))
    have hprod_eq : ∏ i : Fin n, (X - C (e i)) = ∏ r ∈ S, (X - C r) := by
      have hrange : Finset.image e Finset.univ = S := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [← Set.mem_range, Finset.range_orderEmbOfFin S hS_card]
        rfl
      rw [← hrange, Finset.prod_image (fun a _ b _ h => e.injective h)]
    rw [hprod_eq]
    have hroots_eq : (pSeq n).roots = S.val := by
      have hle_m : S.val ≤ (pSeq n).roots := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a ∈ S
        · have h1 : Multiset.count a S.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp S.nodup a
          have hmem : a ∈ (pSeq n).roots := Multiset.mem_toFinset.mp (hS_sub ha)
          have hpos : 1 ≤ Multiset.count a (pSeq n).roots := Multiset.one_le_count_iff_mem.mpr hmem
          omega
        · have h0 : Multiset.count a S.val = 0 := Multiset.count_eq_zero.mpr ha
          omega
      have hcard_eq : S.val.card = (pSeq n).roots.card := by
        have h1 : S.val.card ≤ (pSeq n).roots.card := Multiset.card_le_card hle_m
        have h2 : (pSeq n).roots.card ≤ n := by
          calc (pSeq n).roots.card ≤ (pSeq n).natDegree := Polynomial.card_roots' _
            _ = n := (pSeq_props n).1
        have h3 : S.val.card = n := hS_card
        omega
      exact (Multiset.eq_of_le_of_card_le hle_m (le_of_eq hcard_eq.symm)).symm
    have hmonic : (monicP n).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, monicP_natDegree, monicP_coeff_top]
    have hmonic_roots : (monicP n).roots = S.val := by
      unfold monicP
      rw [Polynomial.smul_eq_C_mul, Polynomial.roots_C_mul _ (inv_ne_zero (pSeq_props n).2.1.ne'), hroots_eq]
    have hmonic_card : (monicP n).roots.card = (monicP n).natDegree := by
      rw [hmonic_roots, monicP_natDegree]; exact hS_card
    have hmonic_prod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hmonic_card
    rw [hmonic_roots] at hmonic_prod
    have hprod_S : (Multiset.map (fun a => X - C a) S.val).prod = ∏ r ∈ S, (X - C r) := rfl
    rw [hprod_S] at hmonic_prod
    rw [hmonic_prod]
    unfold monicP
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pSeq_props n).2.1.ne', map_one, one_mul]

private lemma pSeq_eval_zero_sign (n : ℕ) : 0 < (-1 : ℝ) ^ n * (pSeq n).eval 0 := by
  obtain ⟨r, _, hr, hfac⟩ := pSeq_roots_spec n
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ i : Fin n, (X - C (r i)).eval 0) = (-1 : ℝ) ^ n * ∏ i : Fin n, r i := by
    have h1 : ∀ i : Fin n, (X - C (r i)).eval 0 = (-1 : ℝ) * r i := fun i => by simp
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  have hsq : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n) = 1 := by
    rw [← mul_pow]; norm_num
  have heq : (-1 : ℝ) ^ n * ((pSeq n).leadingCoeff * ((-1 : ℝ) ^ n * ∏ i : Fin n, r i)) =
      (pSeq n).leadingCoeff * ∏ i : Fin n, r i := by
    calc (-1 : ℝ) ^ n * ((pSeq n).leadingCoeff * ((-1 : ℝ) ^ n * ∏ i : Fin n, r i))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((pSeq n).leadingCoeff * ∏ i : Fin n, r i) := by ring
      _ = (pSeq n).leadingCoeff * ∏ i : Fin n, r i := by rw [hsq, one_mul]
  rw [heq]
  exact mul_pos (pSeq_props n).2.1 (Finset.prod_pos fun i _ => (hr i).1)

private lemma confluent_christoffel_darboux (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((pSeq k).eval x) ^ 2 =
      bSeq n * ((Polynomial.derivative (pSeq (n + 1))).eval x * (pSeq n).eval x -
        (Polynomial.derivative (pSeq n)).eval x * (pSeq (n + 1)).eval x) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have hd := congrArg Polynomial.derivative recurrence_zero
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_add, Polynomial.derivative_smul] at hd
    have hp0d : Polynomial.derivative (pSeq 0) = 0 := by rw [pSeq_zero_explicit, Polynomial.derivative_one]
    rw [hp0d, mul_zero, add_zero, smul_zero, add_zero] at hd
    have hev := congrArg (Polynomial.eval x) hd
    simp only [Polynomial.eval_smul, smul_eq_mul] at hev
    rw [hp0d, Polynomial.eval_zero, zero_mul, sub_zero]
    change ((pSeq 0).eval x) ^ 2 = bSeq 0 * ((Polynomial.derivative (pSeq 1)).eval x * (pSeq 0).eval x)
    calc ((pSeq 0).eval x) ^ 2 = (pSeq 0).eval x * (pSeq 0).eval x := sq _
      _ = (bSeq 0 * (Polynomial.derivative (pSeq 1)).eval x) * (pSeq 0).eval x := by rw [hev]
      _ = bSeq 0 * ((Polynomial.derivative (pSeq 1)).eval x * (pSeq 0).eval x) := by ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hr := congrArg (Polynomial.eval x) (recurrence_succ n)
    have hd := congrArg (fun P => (Polynomial.derivative P).eval x) (recurrence_succ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_smul,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_add,
      Polynomial.derivative_smul, smul_eq_mul] at hr hd
    have hstep : ((pSeq (n + 1)).eval x) ^ 2 =
        (bSeq (n + 1) * (Polynomial.derivative (pSeq (n + 2))).eval x +
          aSeq (n + 1) * (Polynomial.derivative (pSeq (n + 1))).eval x +
          bSeq n * (Polynomial.derivative (pSeq n)).eval x) * (pSeq (n + 1)).eval x -
        (bSeq (n + 1) * (pSeq (n + 2)).eval x +
          aSeq (n + 1) * (pSeq (n + 1)).eval x +
          bSeq n * (pSeq n).eval x) * (Polynomial.derivative (pSeq (n + 1))).eval x := by
      rw [← hd, ← hr]; ring
    linarith

private lemma derivative_prod_linear_eval {m : ℕ} (s : Fin m → ℝ) (j : Fin m) :
    (Polynomial.derivative (∏ k : Fin m, (X - C (s k)))).eval (s j) =
      ∏ k ∈ Finset.univ.erase j, (s j - s k) := by
  have hfac : (∏ k : Fin m, (X - C (s k))) = (X - C (s j)) * ∏ k ∈ Finset.univ.erase j, (X - C (s k)) :=
    (Finset.mul_prod_erase Finset.univ (fun k => X - C (s k)) (Finset.mem_univ j)).symm
  rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod]

private lemma pSeq_interlacing (n : ℕ) (r : Fin n → ℝ) (s : Fin (n + 1) → ℝ)
    (hr : StrictMono r) (hs : StrictMono s)
    (hpn : pSeq n = C (pSeq n).leadingCoeff * ∏ i : Fin n, (X - C (r i)))
    (hpn1 : pSeq (n + 1) = C (pSeq (n + 1)).leadingCoeff * ∏ j : Fin (n + 1), (X - C (s j))) :
    ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ := by
  -- Step 1: At each root s j of p_{n+1}, (-1)^(n - j) * p_{n+1}'(s j) > 0
  have hderiv_sign : ∀ j : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n - j.1) * (Polynomial.derivative (pSeq (n + 1))).eval (s j) := by
    intro j
    rw [hpn1, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, derivative_prod_linear_eval s j]
    let Slt : Finset (Fin (n + 1)) := Finset.univ.filter fun k => k < j
    let Sgt : Finset (Fin (n + 1)) := Finset.univ.filter fun k => j < k
    have hunion : Finset.univ.erase j = Slt ∪ Sgt := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Slt, Sgt, Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hSgt_card : Sgt.card = n - j.1 := by
      have hbij : Sgt = Finset.image (fun m : Fin (n - j.1) => (⟨j.1 + 1 + m.1, by omega⟩ : Fin (n + 1)))
          Finset.univ := by
        ext k
        simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
        constructor
        · intro hk
          exact ⟨⟨k.1 - j.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨m, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
    rw [hunion, Finset.prod_union hdisj]
    have hprod_lt : 0 < ∏ k ∈ Slt, (s j - s k) := by
      refine Finset.prod_pos fun k hk => ?_
      have hkj : k < j := (Finset.mem_filter.mp hk).2
      linarith [hs hkj]
    have hprod_gt : ∏ k ∈ Sgt, (s j - s k) = (-1 : ℝ) ^ Sgt.card * ∏ k ∈ Sgt, (s k - s j) := by
      have h1 : ∀ k ∈ Sgt, s j - s k = (-1 : ℝ) * (s k - s j) := fun k _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_gt_pos : 0 < ∏ k ∈ Sgt, (s k - s j) := by
      refine Finset.prod_pos fun k hk => ?_
      have hjk : j < k := (Finset.mem_filter.mp hk).2
      linarith [hs hjk]
    rw [hprod_gt, hSgt_card]
    have hsq : (-1 : ℝ) ^ (n - j.1) * (-1 : ℝ) ^ (n - j.1) = 1 := by rw [← mul_pow]; norm_num
    have heq : (-1 : ℝ) ^ (n - j.1) * ((pSeq (n + 1)).leadingCoeff *
        ((∏ k ∈ Slt, (s j - s k)) * ((-1 : ℝ) ^ (n - j.1) * ∏ k ∈ Sgt, (s k - s j)))) =
        (pSeq (n + 1)).leadingCoeff * (∏ k ∈ Slt, (s j - s k)) * (∏ k ∈ Sgt, (s k - s j)) := by
      calc (-1 : ℝ) ^ (n - j.1) * ((pSeq (n + 1)).leadingCoeff *
            ((∏ k ∈ Slt, (s j - s k)) * ((-1 : ℝ) ^ (n - j.1) * ∏ k ∈ Sgt, (s k - s j))))
          = ((-1 : ℝ) ^ (n - j.1) * (-1 : ℝ) ^ (n - j.1)) *
            ((pSeq (n + 1)).leadingCoeff * (∏ k ∈ Slt, (s j - s k)) * (∏ k ∈ Sgt, (s k - s j))) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [heq]
    exact mul_pos (mul_pos (pSeq_props (n + 1)).2.1 hprod_lt) hprod_gt_pos
  -- Step 2: By confluent CD, p_n(s j) has the same sign as p_{n+1}'(s j)
  have hpn_sign : ∀ j : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - j.1) * (pSeq n).eval (s j) := by
    intro j
    have hcd := confluent_christoffel_darboux n (s j)
    have hp1_zero : (pSeq (n + 1)).eval (s j) = 0 := by
      rw [hpn1, Polynomial.eval_mul, Polynomial.eval_prod]
      have : (∏ k : Fin (n + 1), (X - C (s k)).eval (s j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [this, mul_zero]
    rw [hp1_zero, mul_zero, sub_zero] at hcd
    have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), ((pSeq k).eval (s j)) ^ 2 := by
      have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
      have h0pos : 0 < ((pSeq 0).eval (s j)) ^ 2 := by rw [pSeq_zero_explicit]; norm_num
      have hle : ((pSeq 0).eval (s j)) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), ((pSeq k).eval (s j)) ^ 2 :=
        Finset.single_le_sum (f := fun k => ((pSeq k).eval (s j)) ^ 2) (fun k _ => sq_nonneg _) h0mem
      linarith
    have hprod_pos : 0 < (Polynomial.derivative (pSeq (n + 1))).eval (s j) * (pSeq n).eval (s j) := by
      have hb : 0 < bSeq n := bSeq_pos n
      nlinarith
    have hds := hderiv_sign j
    have hsq : ((-1 : ℝ) ^ (n - j.1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmul : ((-1 : ℝ) ^ (n - j.1) * (Polynomial.derivative (pSeq (n + 1))).eval (s j)) *
        ((-1 : ℝ) ^ (n - j.1) * (pSeq n).eval (s j)) > 0 := by
      have heq : ((-1 : ℝ) ^ (n - j.1) * (Polynomial.derivative (pSeq (n + 1))).eval (s j)) *
          ((-1 : ℝ) ^ (n - j.1) * (pSeq n).eval (s j)) =
          ((-1 : ℝ) ^ (n - j.1)) ^ 2 * ((Polynomial.derivative (pSeq (n + 1))).eval (s j) * (pSeq n).eval (s j)) := by ring
      rw [heq, hsq, one_mul]
      exact hprod_pos
    nlinarith
  -- Step 3: For each i : Fin n, p_n(s i.castSucc) and p_n(s i.succ) have opposite signs, so IVT gives a root t i ∈ (s i.castSucc, s i.succ)
  have hex_t : ∀ i : Fin n, ∃ t : ℝ, s i.castSucc < t ∧ t < s i.succ ∧ (pSeq n).eval t = 0 := by
    intro i
    have h1 := hpn_sign i.castSucc
    have h2 := hpn_sign i.succ
    have hpow : (-1 : ℝ) ^ (n - i.castSucc.1) = -((-1 : ℝ) ^ (n - i.succ.1)) := by
      have heq : n - i.castSucc.1 = (n - i.succ.1) + 1 := by simp; omega
      rw [heq, pow_succ]; ring
    rw [hpow] at h1
    have hmul_neg : (pSeq n).eval (s i.castSucc) * (pSeq n).eval (s i.succ) < 0 := by
      have hsq : ((-1 : ℝ) ^ (n - i.succ.1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hprod := mul_pos h1 h2
      have heq : (-(-1 : ℝ) ^ (n - i.succ.1) * (pSeq n).eval (s i.castSucc)) *
          ((-1 : ℝ) ^ (n - i.succ.1) * (pSeq n).eval (s i.succ)) =
          -((-1 : ℝ) ^ (n - i.succ.1)) ^ 2 * ((pSeq n).eval (s i.castSucc) * (pSeq n).eval (s i.succ)) := by ring
      rw [heq, hsq] at hprod
      linarith
    have hlt_s : s i.castSucc < s i.succ := hs (Fin.castSucc_lt_succ (i := i))
    rcases lt_or_gt_of_ne (show (pSeq n).eval (s i.castSucc) ≠ 0 by intro h; rw [h, zero_mul] at hmul_neg; linarith)
      with hneg | hpos
    · have hpos2 : 0 < (pSeq n).eval (s i.succ) := by nlinarith
      obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo hlt_s.le (pSeq n).continuous.continuousOn ⟨hneg, hpos2⟩
      exact ⟨t, ht.1, ht.2, hft⟩
    · have hneg2 : (pSeq n).eval (s i.succ) < 0 := by nlinarith
      obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo' hlt_s.le (pSeq n).continuous.continuousOn ⟨hneg2, hpos⟩
      exact ⟨t, ht.1, ht.2, hft⟩
  choose t ht1 ht2 hteval using hex_t
  -- Step 4: t is strictly monotone and its image equals the image of r, hence t = r!
  have ht_mono : StrictMono t := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
    exact lt_trans (ht2 i) (lt_of_le_of_lt (hs.monotone hle) (ht1 j))
  have ht_in_r : ∀ i : Fin n, ∃ k : Fin n, t i = r k := by
    intro i
    have h0 := hteval i
    rw [hpn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at h0
    have hlc_ne : (pSeq n).leadingCoeff ≠ 0 := (pSeq_props n).2.1.ne'
    have hprod0 : (∏ k : Fin n, (X - C (r k)).eval (t i)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hlc_ne
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    exact ⟨k, hk⟩
  have himg_eq : Finset.image t Finset.univ = Finset.image r Finset.univ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk⟩ := ht_in_r i
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩
    · rw [Finset.card_image_of_injective _ ht_mono.injective,
        Finset.card_image_of_injective _ hr.injective]
  have htr : t = r := by
    -- Two strictly monotone maps Fin n → ℝ with the same image are equal
    have hle : ∀ i : Fin n, t i = r i := by
      intro i
      -- Count elements strictly less than t i in the common image
      have hcnt : ∀ (f : Fin n → ℝ), StrictMono f → ∀ k : Fin n,
          ((Finset.image f Finset.univ).filter fun x => x < f k).card = k.1 := by
        intro f hf k
        have heq : (Finset.image f Finset.univ).filter (fun x => x < f k) =
            Finset.image f (Finset.univ.filter fun j : Fin n => j < k) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, rfl⟩, hlt⟩
            exact ⟨j, (hf.lt_iff_lt).mp hlt, rfl⟩
          · rintro ⟨j, hlt, rfl⟩
            exact ⟨⟨j, rfl⟩, hf hlt⟩
        rw [heq, Finset.card_image_of_injective _ hf.injective]
        have hbij : (Finset.univ.filter fun j : Fin n => j < k) =
            Finset.image (fun m : Fin k.1 => (⟨m.1, by omega⟩ : Fin n)) Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
          constructor
          · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
          · rintro ⟨m, rfl⟩; exact m.2
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
      obtain ⟨k, hk⟩ := ht_in_r i
      have h1 := hcnt t ht_mono i
      have h2 := hcnt r hr k
      rw [himg_eq, hk] at h1
      have hik : i = k := Fin.ext (by omega)
      subst hik
      exact hk
    exact funext hle
  intro i
  rw [← htr]
  exact ⟨ht1 i, ht2 i⟩

/-! ### Part 8: No Pearson Equation -/

private lemma poly_factor_X_pow {q : Polynomial ℝ} (hq : q ≠ 0) :
    ∃ (m : ℕ) (r : Polynomial ℝ), r.eval 0 ≠ 0 ∧ q = X ^ m * r := by
  suffices ∀ (d : ℕ) (q : Polynomial ℝ), q.natDegree ≤ d → q ≠ 0 →
      ∃ (m : ℕ) (r : Polynomial ℝ), r.eval 0 ≠ 0 ∧ q = X ^ m * r from
    this q.natDegree q le_rfl hq
  intro d
  induction d with
  | zero =>
    intro q hdeg hq
    refine ⟨0, q, ?_, by simp⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hq ⊢
    simpa using hq
  | succ d ih =>
    intro q hdeg hq
    by_cases h0 : q.eval 0 = 0
    · have hdvd : X ∣ q := by
        rw [show (X : Polynomial ℝ) = X - C 0 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; exact h0
      obtain ⟨q', hqq'⟩ := hdvd
      have hq'_ne : q' ≠ 0 := by intro h; rw [h, mul_zero] at hqq'; exact hq hqq'
      have hq'_deg : q'.natDegree ≤ d := by
        have := Polynomial.natDegree_X_mul hq'_ne
        rw [← hqq'] at this
        omega
      obtain ⟨m, r, hr0, hr_eq⟩ := ih q' hq'_deg hq'_ne
      refine ⟨m + 1, r, hr0, ?_⟩
      rw [hqq', hr_eq, pow_succ', mul_assoc]
    · exact ⟨0, q, h0, by simp⟩

private lemma no_pearson_equation :
    ¬ ∃ σ τ : Polynomial ℝ,
      (σ ≠ 0 ∨ τ ≠ 0) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        σ.eval x * (-1 / x) + (Polynomial.derivative σ).eval x * Real.log (1 / x) =
          τ.eval x * Real.log (1 / x) := by
  rintro ⟨σ, τ, hne, heq⟩
  let q : Polynomial ℝ := X * (Polynomial.derivative σ - τ)
  have hrel : ∀ x ∈ Set.Ioo (0 : ℝ) 1, σ.eval x = q.eval x * Real.log (1 / x) := by
    intro x hx
    have h := heq x hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hmul : σ.eval x = x * ((Polynomial.derivative σ).eval x - τ.eval x) * Real.log (1 / x) := by
      have h1 : σ.eval x * (1 / x) = ((Polynomial.derivative σ).eval x - τ.eval x) * Real.log (1 / x) := by
        rw [neg_div] at h
        linarith
      calc σ.eval x = x * (σ.eval x * (1 / x)) := by field_simp [hx_ne]
        _ = x * (((Polynomial.derivative σ).eval x - τ.eval x) * Real.log (1 / x)) := by rw [h1]
        _ = _ := by ring
    simpa [q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X] using hmul
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hσ0 : σ = 0 := by
      by_contra hσ
      obtain ⟨x₀, hx₀, hfx₀⟩ := exists_eval_ne_zero_Ioo hσ
      have := hrel x₀ hx₀
      rw [hq0, Polynomial.eval_zero, zero_mul] at this
      exact hfx₀ this
    subst hσ0
    dsimp only [q] at hq0
    simp only [Polynomial.derivative_zero, zero_sub, mul_neg, neg_eq_zero] at hq0
    have hτ0 : τ = 0 := (mul_eq_zero.mp hq0).resolve_left Polynomial.X_ne_zero
    rcases hne with h | h
    · exact h rfl
    · exact h hτ0
  obtain ⟨m, r, hr0, hq_fac⟩ := poly_factor_X_pow hq_ne
  -- Show σ is divisible by X^m (i.e. all coeffs of σ below m vanish)
  have hσ_dvd : X ^ m ∣ σ := by
    have hcoeff0 : ∀ k < m, σ.coeff k = 0 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        -- Write σ = X^k * s_k where s_k.eval 0 = σ.coeff k
        have hsum_k : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            σ.eval x = x ^ k * (∑ j ∈ Finset.range (σ.natDegree + 1 - k), σ.coeff (j + k) * x ^ j) := by
          intro x _
          rw [Polynomial.eval_eq_sum_range]
          by_cases hkn : k ≤ σ.natDegree
          · have hsplit : Finset.range (σ.natDegree + 1) =
                Finset.range k ∪ (Finset.range (σ.natDegree + 1 - k)).image (· + k) := by
              ext j
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
              constructor
              · intro hj
                by_cases hjk : j < k
                · exact Or.inl hjk
                · exact Or.inr ⟨j - k, by omega, by omega⟩
              · rintro (hj | ⟨a, ha, rfl⟩) <;> omega
            have hdisj : Disjoint (Finset.range k) ((Finset.range (σ.natDegree + 1 - k)).image (· + k)) := by
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              rw [Finset.mem_range] at hj1
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj2
              omega
            rw [hsplit, Finset.sum_union hdisj]
            have hzero1 : ∑ j ∈ Finset.range k, σ.coeff j * x ^ j = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjlt : j < k := Finset.mem_range.mp hj
              rw [ih j hjlt (by omega), zero_mul]
            rw [hzero1, zero_add, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_add]; ring
          · have hzero : σ.natDegree + 1 - k = 0 := by omega
            rw [hzero, Finset.range_zero, Finset.sum_empty, mul_zero]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjlt : j < k := by rw [Finset.mem_range] at hj; omega
            rw [ih j hjlt (by omega), zero_mul]
        -- Let x → 0+ in (σ.eval x) / x^k = x^(m - k) * r.eval x * Real.log (1 / x)
        let fL : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (σ.natDegree + 1 - k), σ.coeff (j + k) * x ^ j
        let fR : ℝ → ℝ := fun x => x ^ (m - k) * r.eval x * Real.log (1 / x)
        have hEq_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, fL x = fR x := by
          intro x hx
          have h1 := hrel x hx
          rw [hsum_k x hx, hq_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
          have hxpow : x ^ m = x ^ k * x ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
          rw [hxpow] at h1
          have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx.1.ne'
          exact mul_left_cancel₀ hxk_ne (by dsimp only [fL, fR]; linarith)
        have hL_tend : Tendsto fL (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ.coeff k)) := by
          have hcont : Continuous fL := continuous_finsetSum _ fun j _ =>
            continuous_const.mul (continuous_pow j)
          have hval : fL 0 = σ.coeff k := by
            dsimp only [fL]
            by_cases hkn : k ≤ σ.natDegree
            · rw [Finset.sum_eq_single 0]
              · simp
              · intro j _ hj; simp [zero_pow hj]
              · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
            · have hz : σ.natDegree + 1 - k = 0 := by omega
              rw [hz, Finset.range_zero, Finset.sum_empty]
              exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          rw [← hval]
          exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hR_tend : Tendsto fR (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hm1 : m - k = (m - k - 1) + 1 := by omega
          have hpowlog : Tendsto (fun x : ℝ => x ^ (m - k) * Real.log (1 / x))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have h := (tendsto_pow_mul_log_zero_right (m - k - 1)).neg
            rw [neg_zero] at h
            refine h.congr fun x => ?_
            rw [log_one_div_eq_neg_log]
            conv_rhs => rw [hm1]
            ring
          have hr_tend : Tendsto (fun x : ℝ => r.eval x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (r.eval 0)) :=
            r.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hmul := hpowlog.mul hr_tend
          rw [zero_mul] at hmul
          refine hmul.congr fun x => ?_
          dsimp only [fR]; ring
        have hR_tend' : Tendsto fL (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          refine hR_tend.congr' ?_
          have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
            Ioo_mem_nhdsGT zero_lt_one
          filter_upwards [hmem] with x hx
          exact (hEq_Ioo x hx).symm
        exact tendsto_nhds_unique hL_tend hR_tend'
    rw [Polynomial.X_pow_dvd_iff]
    exact hcoeff0
  obtain ⟨s, hσ_fac⟩ := hσ_dvd
  -- Now cancel x^m on (0, 1): s.eval x = r.eval x * Real.log (1 / x)
  have hsr : ∀ x ∈ Set.Ioo (0 : ℝ) 1, s.eval x = r.eval x * Real.log (1 / x) := by
    intro x hx
    have h := hrel x hx
    rw [hσ_fac, hq_fac, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    have hxm_ne : x ^ m ≠ 0 := pow_ne_zero m hx.1.ne'
    exact mul_left_cancel₀ hxm_ne (by linarith)
  -- Use continuity at 0 of s.eval and r.eval with x = exp(-M)
  have hcont_s : ContinuousAt (fun x : ℝ => s.eval x) 0 := s.continuous.continuousAt
  have hcont_r : ContinuousAt (fun x : ℝ => r.eval x) 0 := r.continuous.continuousAt
  have hnhds_s : {x : ℝ | |s.eval x - s.eval 0| < 1} ∈ nhds (0 : ℝ) :=
    hcont_s.eventually (Metric.ball_mem_nhds (s.eval 0) zero_lt_one)
  have hr_pos : 0 < |r.eval 0| := abs_pos.mpr hr0
  have hnhds_r : {x : ℝ | |r.eval x - r.eval 0| < |r.eval 0| / 2} ∈ nhds (0 : ℝ) :=
    hcont_r.eventually (Metric.ball_mem_nhds (r.eval 0) (half_pos hr_pos))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds_s hnhds_r)
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  let M : ℝ := max (max 1 (Real.log (2 / δ'))) (2 * (|s.eval 0| + 1) / |r.eval 0| + 1)
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_log : Real.log (2 / δ') ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_big : 2 * (|s.eval 0| + 1) / |r.eval 0| + 1 ≤ M := le_max_right _ _
  let x : ℝ := Real.exp (-M)
  have hx0 : 0 < x := Real.exp_pos (-M)
  have hx_lt_δ' : x < δ' := by
    have h1 : 2 / δ' ≤ Real.exp M := by
      rw [← Real.exp_log (div_pos two_pos hδ')]
      exact Real.exp_le_exp.mpr hM_log
    have h2 : Real.exp (-M) ≤ δ' / 2 := by
      rw [Real.exp_neg]
      have hpos1 : 0 < 2 / δ' := div_pos two_pos hδ'
      have hinv := inv_anti₀ hpos1 h1
      simpa [inv_div] using hinv
    linarith
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, lt_of_lt_of_le hx_lt_δ' (min_le_right _ _)⟩
  have hx_ball : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact lt_of_lt_of_le hx_lt_δ' (min_le_left _ _)
  obtain ⟨hs_close, hr_close⟩ := hball hx_ball
  simp only [Set.mem_ofPred_eq] at hs_close hr_close
  have hs_bound : |s.eval x| ≤ |s.eval 0| + 1 := by
    have htri := abs_sub_abs_le_abs_sub (s.eval x) (s.eval 0)
    linarith
  have hr_bound : |r.eval 0| / 2 ≤ |r.eval x| := by
    have htri := abs_sub_abs_le_abs_sub (r.eval 0) (r.eval x)
    rw [abs_sub_comm] at htri
    linarith
  have hlog_x : Real.log (1 / x) = M := by
    rw [log_one_div_eq_neg_log]
    simp [x]
  have heq_abs : |s.eval x| = |r.eval x| * M := by
    have h := hsr x hx_Ioo
    rw [h, hlog_x, abs_mul, abs_of_pos (by linarith : 0 < M)]
  have hcontra : |s.eval 0| + 1 < |r.eval x| * M := by
    have h1 : |r.eval 0| / 2 * M ≤ |r.eval x| * M :=
      mul_le_mul_of_nonneg_right hr_bound (by linarith)
    have h2 : |s.eval 0| + 1 < |r.eval 0| / 2 * M := by
      have : |r.eval 0| / 2 * (2 * (|s.eval 0| + 1) / |r.eval 0| + 1) =
          |s.eval 0| + 1 + |r.eval 0| / 2 := by
        field_simp [hr_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left hM_big (half_pos hr_pos).le
      linarith
    linarith
  linarith

/-! ### Part 9: Assembly -/

private theorem main_proved : type_of% @OMA.S_mo_182628_c2.main := by
  refine ⟨⟨fun k => ⟨integrableOn_pow_log k, integral_pow_log k⟩,
    fun f => ⟨logInner_self_nonneg f, logInner_self_eq_zero_iff f⟩,
    hankel_posDef⟩,
    ⟨pSeq, pSeq_orthonormal, pSeq_unique, aSeq, bSeq, bSeq_pos, recurrence_zero, recurrence_succ,
      recurrence_unique, hankelDet_succ_formula, bSeq_sq_hankel, aSeq_hankel, christoffel_darboux,
      pSeq_zero_explicit, pSeq_one_explicit, pSeq_two_explicit,
      explicit_ab_values.1, explicit_ab_values.2.1, explicit_ab_values.2.2.1,
      explicit_ab_values.2.2.2.1, explicit_ab_values.2.2.2.2.1, explicit_ab_values.2.2.2.2.2,
      strict_coeff_bounds.1, strict_coeff_bounds.2.1, strict_coeff_bounds.2.2,
      pSeq_roots_spec, pSeq_eval_zero_sign, pSeq_interlacing⟩,
    no_pearson_equation⟩

end OMAProof_mo_182628_c2

theorem OMA.solution : type_of% @OMA.S_mo_182628_c2.main :=
  OMAProof_mo_182628_c2.main_proved
