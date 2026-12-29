import OMAStatements.S_mo_485603_c2

namespace OMA.P_mo_485603_c2

open MeasureTheory InnerProductSpace Metric Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Differentiation under the integral sign, with uniformly compact support. -/
lemma param {n : ℕ} (F F' : ℝ → E n → ℝ) (B : ℝ) (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ t y, HasDerivAt (fun s => F s y) (F' t y) t)
    (h0 : ∀ t y, B < ‖y‖ → F t y = 0) (h0' : ∀ t y, B < ‖y‖ → F' t y = 0) (t0 : ℝ) :
    HasDerivAt (fun t => ∫ y, F t y) (∫ y, F' t0 y) t0 := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t0 1).prod
    (isCompact_closedBall (0 : E n) B)).exists_bound_of_continuousOn hF'.continuousOn
  have cF : ∀ t, Continuous (F t) := fun t => hF.comp (Continuous.prodMk_right t)
  have cF' : ∀ t, Continuous (F' t) := fun t => hF'.comp (Continuous.prodMk_right t)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (E n)))
    (F := F) (F' := F') (x₀ := t0) (s := ball t0 1)
    (bound := (closedBall (0 : E n) B).indicator (fun _ => C))
    (ball_mem_nhds t0 one_pos)
    (Filter.Eventually.of_forall fun t => (cF t).aestronglyMeasurable)
    ((cF t0).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : E n) B) (fun y hy => h0 t0 y (by
        simpa using hy))))
    (cF' t0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y t ht => by
      by_cases hy : y ∈ closedBall (0 : E n) B
      · rw [Set.indicator_of_mem hy]
        exact hC (t, y) ⟨ball_subset_closedBall ht, hy⟩
      · rw [Set.indicator_of_notMem hy, h0' t y (by simpa using hy)]
        simp)
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall (0 : E n) B).measure_lt_top.ne))
    (Filter.Eventually.of_forall fun y t _ => hd t y)
  exact key.2

/-- Integration by parts against a compactly supported function. -/
lemma ibp {n : ℕ} (u φ : E n → ℝ) (B : ℝ) (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ y, B < ‖y‖ → φ y = 0) (v : E n) :
    ∫ y, u y * fderiv ℝ φ y v = - ∫ y, fderiv ℝ u y v * φ y := by
  have hs : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall (0 : E n) B)
    (fun y hy => h0 y (by simpa using hy))
  have hs' : HasCompactSupport (fun y => fderiv ℝ φ y v) := hs.fderiv_apply (𝕜 := ℝ) v
  have cu' : Continuous (fun y => fderiv ℝ u y v) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have cφ' : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (cu'.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact (hu.continuous.mul cφ').integrable_of_hasCompactSupport hs'.mul_left
  · exact (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact fun y _ => (hu.differentiable (by norm_num)) y
  · exact fun y _ => (hφ.differentiable (by norm_num)) y

/-- A radial kernel `K` with a potential `Ψ`: `∇Ψ(y) = -2 K(y) y`. -/
lemma kernel (n : ℕ) (hn : 1 ≤ n) : ∃ K Ψ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) K ∧ ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
    (∀ y, 2 < ‖y‖ → K y = 0) ∧ (∀ y, 2 < ‖y‖ → Ψ y = 0) ∧
    (∀ y v, fderiv ℝ Ψ y v = -2 * K y * inner ℝ y v) ∧ (∀ y, K (-y) = K y) ∧ 0 < ∫ y, K y := by
  set h : ℝ → ℝ := fun s => Real.smoothTransition (2 - s) with hh
  have ch : ContDiff ℝ (⊤ : ℕ∞) h :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have ch' : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := by
    have : ContDiff ℝ ((⊤ : ℕ∞) + 1) h := by simpa using ch
    exact ((contDiff_succ_iff_deriv).1 this).2.2
  have hd : Differentiable ℝ h := ch.differentiable (by simp)
  have hz : ∀ s, 2 < s → h s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hz' : ∀ s, 2 < s → deriv h s = 0 := by
    intro s hs
    have : h =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hs] with t ht using hz t ht
    rw [this.deriv_eq]; simp
  have anti : Antitone h := fun a b hab => Real.smoothTransition.monotone (by linarith)
  have cn : ContDiff ℝ (⊤ : ℕ∞) (fun y : E n => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have cK : ContDiff ℝ (⊤ : ℕ∞) (fun y : E n => -deriv h (‖y‖ ^ 2)) := (ch'.comp cn).neg
  have big : ∀ y : E n, 2 < ‖y‖ → 2 < ‖y‖ ^ 2 := fun y hy => by nlinarith
  have kz : ∀ y : E n, 2 < ‖y‖ → -deriv h (‖y‖ ^ 2) = 0 := fun y hy => by
    rw [hz' _ (big y hy)]; simp
  refine ⟨fun y => -deriv h (‖y‖ ^ 2), fun y => h (‖y‖ ^ 2), cK, ch.comp cn, kz,
    fun y hy => hz _ (big y hy), ?_, fun y => by simp, ?_⟩
  · intro y v
    have h1 : HasFDerivAt (fun y : E n => ‖y‖ ^ 2) (2 • (innerSL ℝ y)) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have h2 := (hd (‖y‖ ^ 2)).hasDerivAt.comp_hasFDerivAt y h1
    have h3 : fderiv ℝ (fun y : E n => h (‖y‖ ^ 2)) y = deriv h (‖y‖ ^ 2) • (2 • (innerSL ℝ y)) :=
      h2.fderiv
    rw [h3]
    simp
    ring
  · obtain ⟨s, hs, hs'⟩ := exists_deriv_eq_slope h (show (1 : ℝ) < 2 by norm_num)
      hd.continuous.continuousOn hd.differentiableOn
    have h1 : h 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : h 2 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [h1, h2] at hs'
    let e : E n := EuclideanSpace.single ⟨0, hn⟩ (Real.sqrt s)
    have he : ‖e‖ ^ 2 = s := by
      simp only [e, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (by linarith [hs.1])
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero cK.continuous
      (HasCompactSupport.intro (isCompact_closedBall (0 : E n) 2)
        (fun y hy => kz y (by simpa using hy)))
      (fun y => ?_) (x := e) ?_
    · have : deriv h (‖y‖ ^ 2) ≤ 0 := anti.deriv_nonpos
      simpa using this
    · rw [he, hs']; norm_num

/-- The mean value property for the kernel `K`. -/
def MV {n : ℕ} (K f : E n → ℝ) : Prop :=
  ∀ (x : E n) (R : ℝ), ∫ y, f (x + R • y) * K y = (∫ y, K y) * f x

lemma fderiv_scale {n : ℕ} (u : E n → ℝ) (hu : Differentiable ℝ u) (x : E n) (R : ℝ) (y v : E n) :
    fderiv ℝ (fun y => u (x + R • y)) y v = R * fderiv ℝ u (x + R • y) v := by
  have h1 : HasFDerivAt (fun y : E n => x + R • y) (R • ContinuousLinearMap.id ℝ (E n)) y :=
    ((hasFDerivAt_id y).const_smul R).const_add x
  have h2 := (hu (x + R • y)).hasFDerivAt.comp y h1
  have h3 : fderiv ℝ (fun y => u (x + R • y)) y
    = (fderiv ℝ u (x + R • y)).comp (R • ContinuousLinearMap.id ℝ (E n)) := h2.fderiv
  rw [h3]; simp

lemma harmonic_mv {n : ℕ} (K Ψ : E n → ℝ) (cK : ContDiff ℝ (⊤ : ℕ∞) K)
    (cΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (K0 : ∀ y, 2 < ‖y‖ → K y = 0) (Ψ0 : ∀ y, 2 < ‖y‖ → Ψ y = 0)
    (hKΨ : ∀ y v, fderiv ℝ Ψ y v = -2 * K y * inner ℝ y v) (f : E n → ℝ)
    (hf : HarmonicOnNhd f Set.univ) : MV K f := by
  have cf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun x => (hf x trivial).1
  have lap : ∀ x, ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) = 0 := by
    intro x
    have h1 : Laplacian.laplacian f x = 0 := (hf x trivial).2.self_of_nhds
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)] at h1
    simpa [iteratedFDeriv_two_apply] using h1
  have cf1 : ContDiff ℝ 1 (fderiv ℝ f) := cf.fderiv_right (by norm_num)
  have cfd : Continuous (fderiv ℝ f) := cf1.continuous
  have df : Differentiable ℝ f := cf.differentiable (by norm_num)
  intro x
  have hder : ∀ R : ℝ, HasDerivAt (fun R : ℝ => ∫ y, f (x + R • y) * K y)
      (∫ y, fderiv ℝ f (x + R • y) y * K y) R := by
    intro R
    refine param (fun R y => f (x + R • y) * K y)
      (fun R y => fderiv ℝ f (x + R • y) y * K y) 2 ?_ ?_ ?_ ?_ ?_ R
    · have := cf.continuous
      have := cK.continuous
      simp only [Function.uncurry_def]
      fun_prop
    · have := cK.continuous
      simp only [Function.uncurry_def]
      exact ((cfd.comp (by fun_prop)).clm_apply continuous_snd).mul (by fun_prop)
    · intro t y
      have h1 : HasDerivAt (fun t : ℝ => x + t • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add x
      exact ((df (x + t • y)).hasFDerivAt.comp_hasDerivAt t h1).mul_const (K y)
    · intro t y hy; simp [K0 y hy]
    · intro t y hy; simp [K0 y hy]
  have hzero : ∀ R : ℝ, ∫ y, fderiv ℝ f (x + R • y) y * K y = 0 := by
    intro R
    let e : Fin n → E n := fun i => EuclideanSpace.single i 1
    have cu : ∀ i, ContDiff ℝ 1 (fun z => fderiv ℝ f z (e i)) := fun i =>
      cf1.clm_apply contDiff_const
    have cu' : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ f (x + R • y) (e i)) := fun i =>
      (cu i).comp (contDiff_const.add (contDiff_id.const_smul R))
    have hdec : ∀ y : E n, y = ∑ i, y i • e i := by
      intro y
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    have hpt : ∀ y, fderiv ℝ f (x + R • y) y * K y
        = ∑ i, (-(1 / 2 : ℝ)) * (fderiv ℝ f (x + R • y) (e i) * fderiv ℝ Ψ y (e i)) := by
      intro y
      have h1 : fderiv ℝ f (x + R • y) y = ∑ i, y i * fderiv ℝ f (x + R • y) (e i) := by
        have h2 := congrArg (fderiv ℝ f (x + R • y)) (hdec y)
        rw [map_sum] at h2
        rw [h2]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hKΨ]
      have : inner ℝ y (e i) = y i := by simp [e, EuclideanSpace.inner_single_right]
      rw [this]; ring
    have cΨ1 : ContDiff ℝ 1 Ψ := cΨ.of_le (by exact_mod_cast le_top)
    have hsΨ : HasCompactSupport Ψ := HasCompactSupport.intro (isCompact_closedBall (0 : E n) 2)
      (fun y hy => Ψ0 y (by simpa using hy))
    have i1 : ∀ i, Integrable (fun y => (-(1 / 2 : ℝ)) *
        (fderiv ℝ f (x + R • y) (e i) * fderiv ℝ Ψ y (e i))) := by
      intro i
      refine Integrable.const_mul ?_ _
      refine Continuous.integrable_of_hasCompactSupport ((cu' i).continuous.mul
        ((cΨ1.continuous_fderiv (by norm_num)).clm_apply continuous_const)) ?_
      exact (hsΨ.fderiv_apply (𝕜 := ℝ) (e i)).mul_left
    have hsec : ∀ i y, fderiv ℝ (fun y => fderiv ℝ f (x + R • y) (e i)) y (e i)
        = R * fderiv ℝ (fderiv ℝ f) (x + R • y) (e i) (e i) := by
      intro i y
      rw [fderiv_scale (fun z => fderiv ℝ f z (e i)) ((cu i).differentiable (by norm_num))]
      congr 1
      have := ((cf1.differentiable (by norm_num)) (x + R • y)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (e i) (x + R • y))
      rw [this.fderiv]; simp
    have i2 : ∀ i, Integrable (fun y => fderiv ℝ (fun y => fderiv ℝ f (x + R • y) (e i)) y (e i)
        * Ψ y) := by
      intro i
      refine Continuous.integrable_of_hasCompactSupport
        ((((cu' i).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
          cΨ.continuous) hsΨ.mul_left
    calc ∫ y, fderiv ℝ f (x + R • y) y * K y
        = ∑ i, (-(1 / 2 : ℝ)) * ∫ y, fderiv ℝ f (x + R • y) (e i) * fderiv ℝ Ψ y (e i) := by
          rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum _
            (fun i _ => i1 i)]
          exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      _ = ∑ i, (1 / 2 : ℝ) * ∫ y, fderiv ℝ (fun y => fderiv ℝ f (x + R • y) (e i)) y (e i)
            * Ψ y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ibp _ Ψ 2 (cu' i) cΨ1 Ψ0]; ring
      _ = 0 := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => i2 i)]
          have : ∀ y, ∑ i, fderiv ℝ (fun y => fderiv ℝ f (x + R • y) (e i)) y (e i) * Ψ y = 0 := by
            intro y
            rw [← Finset.sum_mul]
            simp only [hsec]
            rw [← Finset.mul_sum, lap]; simp
          simp [this]
  intro R
  have hc := is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun R : ℝ => ∫ y, f (x + R • y) * K y)
    (fun R => (hder R).differentiableAt) (fun R => by rw [(hder R).deriv, hzero R]) R 0
  rw [hc]
  simp only [zero_smul, add_zero]
  rw [integral_const_mul]; ring

lemma mv_smooth {n : ℕ} (K : E n → ℝ) (cK : ContDiff ℝ (⊤ : ℕ∞) K)
    (K0 : ∀ y, 2 < ‖y‖ → K y = 0) (Kev : ∀ y, K (-y) = K y) (Kpos : 0 < ∫ y, K y)
    (f : E n → ℝ) (cf : Continuous f) (hf : MV K f) : ContDiff ℝ (⊤ : ℕ∞) f := by
  have hs : HasCompactSupport K := HasCompactSupport.intro (isCompact_closedBall (0 : E n) 2)
      (fun y hy => K0 y (by simpa using hy))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (convolution K f (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    hs.contDiff_convolution_left _ cK cf.locallyIntegrable
  have h2 : f = fun x => (∫ y, K y)⁻¹ * convolution K f (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    funext x
    have h3 : convolution K f (ContinuousLinearMap.mul ℝ ℝ) volume x = (∫ y, K y) * f x := by
      rw [← hf x 1, convolution_def,
        ← integral_neg_eq_self (fun y => f (x + (1 : ℝ) • y) * K y)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp [Kev, sub_eq_add_neg, mul_comm]
    rw [h3]; field_simp
  rw [h2]
  exact contDiff_const.mul h1

lemma mv_deriv {n : ℕ} (K : E n → ℝ) (cK : ContDiff ℝ (⊤ : ℕ∞) K)
    (K0 : ∀ y, 2 < ‖y‖ → K y = 0) (f : E n → ℝ) (cf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : MV K f)
    (v : E n) : MV K (fun x => fderiv ℝ f x v) := by
  intro x R
  have df : Differentiable ℝ f := cf.differentiable (by simp)
  have cfd : Continuous (fderiv ℝ f) := cf.continuous_fderiv (by simp)
  have line : ∀ (z : E n) (t : ℝ), HasDerivAt (fun t : ℝ => f (z + t • v))
      (fderiv ℝ f (z + t • v) v) t := by
    intro z t
    have h1 : HasDerivAt (fun t : ℝ => z + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    exact (df (z + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  have h1 := param (fun t y => f ((x + R • y) + t • v) * K y)
      (fun t y => fderiv ℝ f ((x + R • y) + t • v) v * K y) 2 (by
        have := cf.continuous
        have := cK.continuous
        simp only [Function.uncurry_def]
        fun_prop) (by
        have := cK.continuous
        simp only [Function.uncurry_def]
        exact ((cfd.comp (by fun_prop)).clm_apply continuous_const).mul (by fun_prop))
      (fun t y => (line (x + R • y) t).mul_const (K y))
      (fun t y hy => by simp [K0 y hy]) (fun t y hy => by simp [K0 y hy]) 0
  have h2 : (fun t : ℝ => ∫ y, f ((x + R • y) + t • v) * K y)
      = fun t : ℝ => (∫ y, K y) * f (x + t • v) := by
    funext t
    rw [← hf (x + t • v) R]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [add_right_comm]
  rw [h2] at h1
  have h3 := (line x 0).const_mul (∫ y, K y)
  have h4 := h1.unique h3
  simpa using h4

lemma mv_grad {n : ℕ} (K : E n → ℝ) (cK : ContDiff ℝ (⊤ : ℕ∞) K)
    (K0 : ∀ y, 2 < ‖y‖ → K y = 0) (Kpos : 0 < ∫ y, K y)
    (f : E n → ℝ) (cf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : MV K f)
    (v : E n) (p C : ℝ) (hp : 0 ≤ p) (hC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ p) :
    ∃ M : ℝ, ∀ x, ∀ R : ℝ, 0 < R → |fderiv ℝ f x v| ≤ M / R * (1 + ‖x‖ + 2 * R) ^ p := by
  have cK1 : ContDiff ℝ 1 K := cK.of_le (by exact_mod_cast le_top)
  have cf1 : ContDiff ℝ 1 f := cf.of_le (by exact_mod_cast le_top)
  have hs : HasCompactSupport K := HasCompactSupport.intro (isCompact_closedBall (0 : E n) 2)
      (fun y hy => K0 y (by simpa using hy))
  have cK' : Continuous (fun y => fderiv ℝ K y v) :=
    (cK1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hK' : ∀ y, 2 < ‖y‖ → fderiv ℝ K y v = 0 := by
    intro y hy
    have : K =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        using K0 z hz
    rw [this.fderiv_eq]; simp
  have C0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have iK' : Integrable (fun y => |fderiv ℝ K y v|) :=
    (cK'.integrable_of_hasCompactSupport (hs.fderiv_apply (𝕜 := ℝ) v)).abs
  set I := ∫ y, |fderiv ℝ K y v| with hI
  set c := ∫ y, K y with hc
  refine ⟨C * I / c, fun x R hR => ?_⟩
  have h1 := mv_deriv K cK K0 f cf hf v x R
  have h2 := ibp (fun y => f (x + R • y)) K 2
    (cf1.comp (contDiff_const.add (contDiff_id.const_smul R))) cK1 K0 v
  simp only [fderiv_scale f (cf1.differentiable (by norm_num)), mul_assoc] at h2
  rw [integral_const_mul, h1] at h2
  have h3 : |∫ y, f (x + R • y) * fderiv ℝ K y v| ≤ C * (1 + ‖x‖ + 2 * R) ^ p * I := by
    rw [hI, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (iK'.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : 2 < ‖y‖
    · simp [hK' y hy]
    · refine mul_le_mul_of_nonneg_right ((hC _).trans ?_) (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ C0
      refine Real.rpow_le_rpow (by positivity) ?_ hp
      have : ‖x + R • y‖ ≤ ‖x‖ + R * ‖y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      nlinarith
  rw [h2, abs_neg, abs_mul, abs_mul, abs_of_pos hR, abs_of_pos Kpos] at h3
  have : C * I / c / R * (1 + ‖x‖ + 2 * R) ^ p = (C * (1 + ‖x‖ + 2 * R) ^ p * I) / (R * c) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  linarith

/-- A radial antiderivative of a polynomial. -/
lemma prim {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : ∃ Q : MvPolynomial (Fin n) ℝ,
    Q.totalDegree ≤ P.totalDegree ∧ ∀ (x : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun t : ℝ => t * MvPolynomial.eval (fun i => t * x i) Q)
        (MvPolynomial.eval (fun i => t * x i) P) t := by
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m / ((∑ i, m i : ℕ) + 1 : ℝ)), ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)
  · intro x t
    have h1 : ∀ s : ℝ, MvPolynomial.eval (fun i => s * x i) P
        = ∑ m ∈ P.support, P.coeff m * (s ^ (∑ i, m i) * ∏ i, x i ^ m i) := by
      intro s
      rw [MvPolynomial.eval_eq']
      simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have h2 : ∀ s : ℝ, s * MvPolynomial.eval (fun i => s * x i)
        (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m / ((∑ i, m i : ℕ) + 1 : ℝ)))
        = ∑ m ∈ P.support, P.coeff m / ((∑ i, m i : ℕ) + 1 : ℝ) * (∏ i, x i ^ m i)
          * s ^ ((∑ i, m i) + 1) := by
      intro s
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [h1 t, funext h2]
    refine HasDerivAt.fun_sum fun m _ => ?_
    have h3 := (hasDerivAt_pow ((∑ i, m i) + 1) t).const_mul
      (P.coeff m / ((∑ i, m i : ℕ) + 1 : ℝ) * (∏ i, x i ^ m i))
    refine h3.congr_deriv ?_
    have : ((∑ i, m i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    push_cast at this ⊢
    field_simp

lemma base {n : ℕ} (hn : 1 ≤ n) (K : E n → ℝ) (cK : ContDiff ℝ (⊤ : ℕ∞) K)
    (K0 : ∀ y, 2 < ‖y‖ → K y = 0) (Kpos : 0 < ∫ y, K y)
    (f : E n → ℝ) (cf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : MV K f)
    (p C : ℝ) (hp : p < 0) (hC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ p) : ∀ x, f x = 0 := by
  have C0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hC' : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ (0 : ℝ) := fun x => (hC x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [norm_nonneg x]) hp.le) C0)
  have hd : ∀ x, fderiv ℝ f x = 0 := by
    intro x
    ext v
    obtain ⟨M, hM⟩ := mv_grad K cK K0 Kpos f cf hf v 0 C le_rfl hC'
    have h1 : Filter.Tendsto (fun R : ℝ => M / R) Filter.atTop (𝓝 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
    have h2 : |fderiv ℝ f x v| ≤ 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with R hR
      simpa using hM x R hR
    simpa using h2
  have hconst := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (cf.differentiable (by simp)) hd
  intro x
  let e : E n := EuclideanSpace.single ⟨0, hn⟩ 1
  have h1 : Filter.Tendsto (fun R : ℝ => C * (1 + R) ^ p) Filter.atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := -p) (by linarith)).comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
    simpa [Function.comp_def] using this.const_mul C
  have h2 : |f x| ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with R hR
    have h3 := hC (R • e)
    rw [hconst (R • e) x] at h3
    simpa [norm_smul, e, abs_of_pos hR] using h3
  simpa using h2

lemma poly {n : ℕ} (hn : 1 ≤ n) (K : E n → ℝ) (cK : ContDiff ℝ (⊤ : ℕ∞) K)
    (K0 : ∀ y, 2 < ‖y‖ → K y = 0) (Kpos : 0 < ∫ y, K y) (m : ℕ) :
    ∀ (p C : ℝ) (f : E n → ℝ), p < m → ContDiff ℝ (⊤ : ℕ∞) f → MV K f →
      (∀ x, |f x| ≤ C * (1 + ‖x‖) ^ p) →
      ∃ P : MvPolynomial (Fin n) ℝ, (P ≠ 0 → (P.totalDegree : ℝ) ≤ p) ∧
        ∀ x, f x = MvPolynomial.eval (fun i => x i) P := by
  induction m with
  | zero =>
    intro p C f hp cf hf hC
    exact ⟨0, by simp, by simpa using base hn K cK K0 Kpos f cf hf p C (by simpa using hp) hC⟩
  | succ m ih =>
    intro p C f hp cf hf hC
    rcases lt_or_ge p 0 with hp0 | hp0
    · exact ⟨0, by simp, by simpa using base hn K cK K0 Kpos f cf hf p C hp0 hC⟩
    let e : Fin n → E n := fun i => EuclideanSpace.single i 1
    have hi : ∀ i, ∃ P : MvPolynomial (Fin n) ℝ, (P ≠ 0 → (P.totalDegree : ℝ) ≤ p - 1) ∧
        ∀ x, fderiv ℝ f x (e i) = MvPolynomial.eval (fun i => x i) P := by
      intro i
      obtain ⟨M, hM⟩ := mv_grad K cK K0 Kpos f cf hf (e i) p C hp0 hC
      refine ih (p - 1) (M * 3 ^ p) (fun x => fderiv ℝ f x (e i)) (by push_cast at hp; linarith)
        ?_ (mv_deriv K cK K0 f cf hf (e i)) ?_
      · exact (cf.fderiv_right (by simp)).clm_apply contDiff_const
      · intro x
        have hx : 0 < 1 + ‖x‖ := by positivity
        refine (hM x (1 + ‖x‖) hx).trans (le_of_eq ?_)
        rw [show 1 + ‖x‖ + 2 * (1 + ‖x‖) = 3 * (1 + ‖x‖) by ring,
          Real.mul_rpow (by norm_num) hx.le, Real.rpow_sub_one hx.ne']
        ring
    choose P hP hPe using hi
    choose Q hQ hQe using fun i => prim (P i)
    let T : MvPolynomial (Fin n) ℝ := MvPolynomial.C (f 0) +
      ∑ i, if P i = 0 then 0 else MvPolynomial.X i * Q i
    refine ⟨T, fun _ => ?_, fun x => ?_⟩
    · have h1 : T.totalDegree ≤ ⌊p⌋₊ := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
        split_ifs with h
        · simp
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X]
          refine Nat.le_floor ?_
          have h2 := hP i h
          have h3 : ((Q i).totalDegree : ℝ) ≤ (P i).totalDegree := by exact_mod_cast hQ i
          push_cast
          linarith
      exact (Nat.cast_le.2 h1).trans (Nat.floor_le hp0)
    · have df : Differentiable ℝ f := cf.differentiable (by simp)
      have hdec : x = ∑ i, x i • e i := by
        ext j
        simp [e, Finset.sum_apply, Pi.single_apply]
      have g1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (t • x))
          (∑ i, x i * MvPolynomial.eval (fun j => t * x j) (P i)) t := by
        intro t
        have h1 : HasDerivAt (fun t : ℝ => t • x) x t := by
          simpa using (hasDerivAt_id t).smul_const x
        have h2 := (df (t • x)).hasFDerivAt.comp_hasDerivAt t h1
        have h3 : fderiv ℝ f (t • x) x
            = ∑ i, x i * MvPolynomial.eval (fun j => t * x j) (P i) := by
          have h4 : fderiv ℝ f (t • x) x = fderiv ℝ f (t • x) (∑ i, x i • e i) := by
            rw [← hdec]
          rw [h4, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hPe]
          simp
        rw [← h3]
        exact h2
      have g2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ∑ i, x i *
          (if P i = 0 then 0 else t * MvPolynomial.eval (fun j => t * x j) (Q i)))
          (∑ i, x i * MvPolynomial.eval (fun j => t * x j) (P i)) t := by
        intro t
        refine HasDerivAt.fun_sum fun i _ => ?_
        refine HasDerivAt.const_mul _ ?_
        split_ifs with h
        · rw [h]; simpa using hasDerivAt_const t (0 : ℝ)
        · exact hQe i (fun j => x j) t
      have g3 := fun t => (g1 t).sub (g2 t)
      have hc := is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun t => (g3 t).differentiableAt)
        (fun t => by rw [(g3 t).deriv, sub_self]) 1 0
      simp only [Pi.sub_apply, one_smul, zero_smul, one_mul, zero_mul, ite_self, mul_zero,
        Finset.sum_const_zero, sub_zero] at hc
      have : MvPolynomial.eval (fun i => x i) T = f 0 + ∑ i, x i *
          (if P i = 0 then 0 else MvPolynomial.eval (fun j => x j) (Q i)) := by
        simp only [T, map_add, MvPolynomial.eval_C, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [this]
      linarith

lemma growth {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (p : ℝ) (hP : (P.totalDegree : ℝ) ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E n, |c * MvPolynomial.eval (fun i => x i) P| ≤ (1 + ‖x‖) ^ p := by
  set A : ℝ := ∑ m ∈ P.support, |P.coeff m| with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : ∀ x : E n, |MvPolynomial.eval (fun i => x i) P| ≤ A * (1 + ‖x‖) ^ p := by
    intro x
    have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [MvPolynomial.eval_eq', hA, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Finset.abs_prod]
    calc ∏ i, |x i ^ m i| ≤ ∏ i, (1 + ‖x‖) ^ m i := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
          rw [abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
          have := PiLp.norm_apply_le x i
          rw [Real.norm_eq_abs] at this
          linarith
      _ = (1 + ‖x‖) ^ ((∑ i, m i : ℕ) : ℝ) := by
          rw [Finset.prod_pow_eq_pow_sum, Real.rpow_natCast]
      _ ≤ (1 + ‖x‖) ^ p := by
          refine Real.rpow_le_rpow_of_exponent_le hx (le_trans ?_ hP)
          have := MvPolynomial.le_totalDegree hm
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          exact_mod_cast this
  refine ⟨1 / (A + 1), by positivity, fun x => ?_⟩
  have h0 : 0 ≤ (1 + ‖x‖) ^ p := by positivity
  rw [abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith [key x]

end OMA.P_mo_485603_c2

open InnerProductSpace OMA.P_mo_485603_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_485603_c2.main := by
  intro n hn p hp
  have part1 : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, OMA.S_mo_485603_c2.HarmonicWithGrowth n p f →
      ∃ P : MvPolynomial (Fin n) ℝ, (P.totalDegree : ℝ) ≤ p ∧
        ∀ x, f x = MvPolynomial.eval (fun i => x i) P := by
    rintro f ⟨hf, hb⟩
    obtain ⟨K, Ψ, cK, cΨ, K0, Ψ0, hKΨ, Kev, Kpos⟩ := kernel n hn
    have hmv := harmonic_mv K Ψ cK cΨ K0 Ψ0 hKΨ f hf
    have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x trivial).1.continuousAt
    obtain ⟨m, hm⟩ := exists_nat_gt p
    obtain ⟨P, hP, hPe⟩ := poly hn K cK K0 Kpos m p 1 f hm
      (mv_smooth K cK K0 Kev Kpos f cf hmv) hmv (by simpa using hb)
    refine ⟨P, ?_, hPe⟩
    by_cases h : P = 0
    · simp [h, hp.le]
    · exact hP h
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro P hP hh
    obtain ⟨c, hc, hb⟩ := growth P p hP
    refine ⟨c, hc, ?_, hb⟩
    have := hh.const_smul (c := c)
    exact this
  · intro H
    by_contra hp1
    push Not at hp1
    let i0 : Fin n := ⟨0, hn⟩
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i0
    have hL : HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin n) => x i0) Set.univ := by
      intro x _
      have h2 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x i0) = fun _ => L := by
        funext z
        exact L.fderiv
      refine ⟨L.contDiff.contDiffAt, Filter.Eventually.of_forall fun z => ?_⟩
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
      simp [iteratedFDeriv_two_apply, h2]
    have hg : ∀ x : EuclideanSpace ℝ (Fin n), |x i0| ≤ (1 + ‖x‖) ^ p := by
      intro x
      have h1 := PiLp.norm_apply_le x i0
      rw [Real.norm_eq_abs] at h1
      calc |x i0| ≤ (1 + ‖x‖) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ (1 + ‖x‖) ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hp1
    obtain ⟨a, ha⟩ := H (fun x => x i0) ⟨hL, hg⟩
    have h1 : (0 : ℝ) = a := by simpa using ha 0
    have h2 : (1 : ℝ) = a := by simpa using ha (EuclideanSpace.single i0 1)
    linarith
  · intro hp1 f hf
    obtain ⟨P, hP, hPe⟩ := part1 f hf
    have h0 : P.totalDegree = 0 := by
      have : (P.totalDegree : ℝ) < 1 := by linarith
      have : P.totalDegree < 1 := by exact_mod_cast this
      omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    refine ⟨P.coeff 0, fun x => ?_⟩
    rw [hPe, h0]
    simp
