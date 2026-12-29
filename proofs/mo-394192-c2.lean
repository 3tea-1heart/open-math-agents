import OMAStatements.S_mo_394192_c2
namespace OMA.P_mo_394192_c2
open MeasureTheory Set Metric Filter Topology

lemma param {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : E → ℝ) (hρ : Continuous ρ) (hs : HasCompactSupport ρ) (K : P → E → F)
    (K' : P → E → P →L[ℝ] F) (hK : Continuous (Function.uncurry K))
    (hK' : Continuous (Function.uncurry K')) (hd : ∀ q y, HasFDerivAt (fun q => K q y) (K' q y) q)
    (q0 : P) : HasFDerivAt (fun q => ∫ y, ρ y • K q y) (∫ y, ρ y • K' q0 y) q0 := by
  have hc : IsCompact (closedBall q0 1 ×ˢ tsupport ρ) :=
    (isCompact_closedBall q0 1).prod hs
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hK'.continuousOn
  have hKq : ∀ q, Continuous (K q) := fun q => hK.comp (Continuous.prodMk_right q)
  have hKq' : ∀ q, Continuous (K' q) := fun q => hK'.comp (Continuous.prodMk_right q)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := fun q y => ρ y • K q y)
    (F' := fun q y => ρ y • K' q y) (bound := fun y => ‖ρ y‖ * B)
    (closedBall_mem_nhds q0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun q => (hρ.smul (hKq q)).aestronglyMeasurable
  · exact (hρ.smul (hKq q0)).integrable_of_hasCompactSupport hs.smul_right
  · exact (hρ.smul (hKq' q0)).aestronglyMeasurable
  · refine Eventually.of_forall fun y q hq => ?_
    rw [norm_smul]
    by_cases hy : y ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB (q, y) ⟨hq, hy⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy]; simp
  · exact (hρ.norm.mul continuous_const).integrable_of_hasCompactSupport hs.norm.mul_right
  · exact Eventually.of_forall fun y q _ => (hd q y).const_smul (ρ y)

/-- the radial kernel -/
lemma exists_kernel (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ (Ψ σ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ HasCompactSupport Ψ ∧ ContDiff ℝ (⊤ : ℕ∞) σ ∧
      HasCompactSupport σ ∧
      (∀ y v, fderiv ℝ Ψ y v = - (σ y * inner ℝ y v)) ∧ (∀ y, 0 ≤ σ y) ∧ (∃ y, σ y ≠ 0) ∧
      (∀ y, 1 < ‖y‖ → σ y = 0) := by
  have hT : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hT' : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) := by
    have := (contDiff_infty_iff_deriv (𝕜 := ℝ)).1 hT
    exact this.2
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => 1 - ‖y‖ ^ 2) := contDiff_const.sub (contDiff_norm_sq ℝ)
  set Ψ : E → ℝ := fun y => Real.smoothTransition (1 - ‖y‖ ^ 2) with hΨ
  set σ : E → ℝ := fun y => 2 * deriv Real.smoothTransition (1 - ‖y‖ ^ 2) with hσ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) Ψ := hT.comp hq
  have h2 : ContDiff ℝ (⊤ : ℕ∞) σ := contDiff_const.mul (hT'.comp hq)
  have hz : ∀ s : ℝ, s < 0 → deriv Real.smoothTransition s = 0 := by
    intro s hs
    have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    rw [this.deriv_eq]; simp
  have hneg : ∀ y : E, 1 < ‖y‖ → 1 - ‖y‖ ^ 2 < 0 := fun y hy => by nlinarith
  have h3 : HasCompactSupport Ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:E) 1) fun y hy => ?_
    have : 1 < ‖y‖ := by simpa using hy
    exact Real.smoothTransition.zero_of_nonpos (hneg y this).le
  have h5 : ∀ y, 1 < ‖y‖ → σ y = 0 := fun y hy => by simp [hσ, hz _ (hneg y hy)]
  have h4 : HasCompactSupport σ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:E) 1) fun y hy => ?_
    exact h5 y (by simpa using hy)
  have h6 : ∀ y v, fderiv ℝ Ψ y v = - (σ y * inner ℝ y v) := by
    intro y v
    have hd : HasFDerivAt (fun y : E => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ y)) y := by
      simpa using ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1)
    have ht : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 - ‖y‖ ^ 2))
      (1 - ‖y‖ ^ 2) := (hT.differentiable (by simp) _).hasDerivAt
    have := ht.comp_hasFDerivAt y hd
    have e : fderiv ℝ Ψ y = _ := this.fderiv
    rw [e]; simp [hσ]; ring
  refine ⟨Ψ, σ, h1, h3, h2, h4, h6, ?_, ?_, h5⟩
  · intro y
    have : 0 ≤ deriv Real.smoothTransition (1 - ‖y‖ ^ 2) := Real.smoothTransition.monotone.deriv_nonneg
    simp only [hσ]; linarith
  · by_contra hcon
    push Not at hcon
    have hc := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (h1.differentiable (by simp))
      (fun y => by ext v; rw [h6]; simp [hcon])
    obtain ⟨w, hw⟩ := exists_norm_eq E (c := 2) (by norm_num)
    have := hc 0 w
    simp only [hΨ, hw] at this
    rw [Real.smoothTransition.one_of_one_le (by simp), Real.smoothTransition.zero_of_nonpos (by norm_num)] at this
    exact one_ne_zero this

lemma mean_value {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ψ σ : E → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) Ψ) (h2 : HasCompactSupport Ψ)
    (h3 : ContDiff ℝ (⊤ : ℕ∞) σ) (h4 : HasCompactSupport σ)
    (h5 : ∀ y v, fderiv ℝ Ψ y v = - (σ y * inner ℝ y v))
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (hΔ : ∀ x, Laplacian.laplacian u x = 0) (x : E) (r : ℝ) :
    ∫ y, σ y • u (x + r • y) = (∫ y, σ y) * u x := by
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hcu : Continuous (fderiv ℝ u) := hu1.continuous
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ∫ y, σ y • u (x + r • y)) 0 r := by
    intro r
    have hp := param (P := ℝ) σ h3.continuous h4 (fun r y => u (x + r • y))
      (fun r y => (fderiv ℝ u (x + r • y)).comp (ContinuousLinearMap.toSpanSingleton ℝ y))
      (by have := hdu.continuous; simp only [Function.uncurry_def]; fun_prop)
      (by
        simp only [Function.uncurry_def]
        refine Continuous.clm_comp (by fun_prop) ?_
        exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.comp continuous_snd)
      (by
        intro q y
        have h := (hdu (x + q • y)).hasFDerivAt
        have h' : HasFDerivAt (fun q : ℝ => x + q • y) (ContinuousLinearMap.toSpanSingleton ℝ y) q := by
          have := ((ContinuousLinearMap.toSpanSingleton ℝ y).hasFDerivAt (x := q)).const_add x
          simpa using this
        exact h.comp q h') r
    have hp' := hp.hasDerivAt
    suffices h0 : (∫ y, σ y • (fderiv ℝ u (x + r • y)).comp (ContinuousLinearMap.toSpanSingleton ℝ y)) 1 = 0 by
      rw [h0] at hp'; exact hp'
    set b := stdOrthonormalBasis ℝ E
    rw [ContinuousLinearMap.integral_apply]
    · have key : ∀ y : E, (σ y • (fderiv ℝ u (x + r • y)).comp (ContinuousLinearMap.toSpanSingleton ℝ y)) 1
          = - ∑ i, fderiv ℝ u (x + r • y) (b i) * fderiv ℝ Ψ y (b i) := by
        intro y
        have hy : fderiv ℝ u (x + r • y) y = ∑ i, inner ℝ y (b i) * fderiv ℝ u (x + r • y) (b i) := by
          have e := congrArg (fderiv ℝ u (x + r • y)) (b.sum_repr' y)
          rw [← e, map_sum]
          exact Finset.sum_congr rfl fun i _ => by simp [real_inner_comm]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul, hy, h5, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [key]
      have hg : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ u (x + r • y) (b i)) := fun i => by
        have : ContDiff ℝ 1 (fun y => fderiv ℝ u (x + r • y)) := hu1.comp (by fun_prop)
        exact this.clm_apply contDiff_const
      have hΨ' : ∀ i, Continuous (fun y => fderiv ℝ Ψ y (b i)) := fun i => by
        have := h1.continuous_fderiv (by simp)
        fun_prop
      have hΨs : ∀ i, HasCompactSupport (fun y => fderiv ℝ Ψ y (b i)) := fun i => h2.fderiv_apply (𝕜 := ℝ) _
      have hg' : ∀ i, Continuous (fun y => fderiv ℝ (fun y => fderiv ℝ u (x + r • y) (b i)) y (b i)) := fun i => by
        have := (hg i).continuous_fderiv (by simp)
        fun_prop
      have hgv : ∀ i y, fderiv ℝ (fun y => fderiv ℝ u (x + r • y) (b i)) y (b i)
          = r * iteratedFDeriv ℝ 2 u (x + r • y) ![b i, b i] := by
        intro i y
        rw [iteratedFDeriv_two_apply]
        have h' : HasFDerivAt (fun y : E => x + r • y) (r • ContinuousLinearMap.id ℝ E) y :=
          ((hasFDerivAt_id y).const_smul r).const_add x
        have h'' := ((hu1.differentiable (by simp) (x + r • y)).hasFDerivAt.comp y h').clm_apply
          (hasFDerivAt_const (b i) y)
        have e : fderiv ℝ (fun y => fderiv ℝ u (x + r • y) (b i)) y = _ := h''.fderiv
        rw [e]; simp
      have hI1 : ∀ i, Integrable (fun y => fderiv ℝ u (x + r • y) (b i) * fderiv ℝ Ψ y (b i)) := fun i =>
        ((hg i).continuous.mul (hΨ' i)).integrable_of_hasCompactSupport (hΨs i).mul_left
      have hI2 : ∀ i, Integrable (fun y => fderiv ℝ (fun y => fderiv ℝ u (x + r • y) (b i)) y (b i) * Ψ y) :=
        fun i => ((hg' i).mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left
      rw [integral_neg, integral_finsetSum _ (fun i _ => hI1 i)]
      have hibp : ∀ i, ∫ y, fderiv ℝ u (x + r • y) (b i) * fderiv ℝ Ψ y (b i)
          = - ∫ y, fderiv ℝ (fun y => fderiv ℝ u (x + r • y) (b i)) y (b i) * Ψ y := fun i =>
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI2 i) (hI1 i)
          (((hg i).continuous.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left)
          (fun y _ => (hg i).differentiable (by simp) y) (fun y _ => h1.differentiable (by simp) y)
      simp only [hibp, Finset.sum_neg_distrib, neg_neg]
      rw [← integral_finsetSum _ (fun i _ => hI2 i)]
      have hz : ∀ y, ∑ i, fderiv ℝ (fun y => fderiv ℝ u (x + r • y) (b i)) y (b i) * Ψ y = 0 := by
        intro y
        have := hΔ (x + r • y)
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b] at this
        simp only at this
        simp only [hgv]
        rw [← Finset.sum_mul, ← Finset.mul_sum, this]; simp
      simp [hz]
    · refine Continuous.integrable_of_hasCompactSupport ?_ h4.smul_right
      refine h3.continuous.smul (Continuous.clm_comp (by fun_prop) ?_)
      exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous
  have hconst := is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
  rw [hconst]
  simp [integral_mul_const]

/-- smooth functions with the mean value property for the kernel `σ` -/
def MV {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : E → ℝ) (u : E → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ (x : E) (r : ℝ), ∫ y, σ y • u (x + r • y) = (∫ y, σ y) • u x

lemma MV.of_harmonic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ψ σ : E → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) Ψ) (h2 : HasCompactSupport Ψ)
    (h3 : ContDiff ℝ (⊤ : ℕ∞) σ) (h4 : HasCompactSupport σ)
    (h5 : ∀ y v, fderiv ℝ Ψ y v = - (σ y * inner ℝ y v)) (hI : 0 < ∫ y, σ y)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (hΔ : ∀ x, Laplacian.laplacian u x = 0) : MV σ u := by
  have hm := mean_value Ψ σ h1 h2 h3 h4 h5 u hu hΔ
  refine ⟨?_, fun x r => by simpa using hm x r⟩
  have hc := h4.contDiff_convolution_left (𝕜 := ℝ) (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) h3
    (hu.continuous.locallyIntegrable (μ := volume))
  have e : u = fun x => (∫ y, σ y)⁻¹ * (convolution σ u (ContinuousLinearMap.lsmul ℝ ℝ) volume) x := by
    ext x
    have := hm x (-1)
    have e2 : (convolution σ u (ContinuousLinearMap.lsmul ℝ ℝ) volume) x = ∫ y, σ y • u (x + (-1:ℝ) • y) := by
      simp [convolution, sub_eq_add_neg]
    rw [e2, this]; field_simp
  rw [e]
  exact contDiff_const.mul hc

lemma MV.fderiv {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {σ : E → ℝ} (h3 : ContDiff ℝ (⊤ : ℕ∞) σ) (h4 : HasCompactSupport σ)
    {u : E → F} (hu : MV σ u) : MV σ (fderiv ℝ u) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (_root_.fderiv ℝ u) := hu.1.fderiv_right (by simp)
  refine ⟨h1, fun x r => ?_⟩
  have hdu : Differentiable ℝ u := hu.1.differentiable (by simp)
  have hp := param (P := E) σ h3.continuous h4 (fun x y => u (x + r • y))
      (fun x y => _root_.fderiv ℝ u (x + r • y))
      (by have := hdu.continuous; simp only [Function.uncurry_def]; fun_prop)
      (by have := h1.continuous; simp only [Function.uncurry_def]; fun_prop)
      (by
        intro q y
        have h := (hdu (q + r • y)).hasFDerivAt
        have h' := h.comp q ((hasFDerivAt_id q).add_const (r • y))
        simpa [Function.comp_def] using h') x
  have h2 := ((hdu x).hasFDerivAt).const_smul (∫ y, σ y)
  have e : (fun x => ∫ y, σ y • u (x + r • y)) = fun x => (∫ y, σ y) • u x := by
    ext x; exact hu.2 x r
  rw [e] at hp
  exact hp.unique h2

lemma MV.grad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : E → ℝ} (h3 : ContDiff ℝ (⊤ : ℕ∞) σ) (h4 : HasCompactSupport σ)
    (h5 : ∀ y, 1 < ‖y‖ → σ y = 0) (hI : 0 < ∫ y, σ y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F), MV σ u →
      ∀ (x : E) (r T : ℝ), 0 < r → (∀ z, ‖z - x‖ ≤ 2 * r → ‖u z‖ ≤ T) →
        ‖_root_.fderiv ℝ u x‖ ≤ C / r * T := by
  obtain ⟨L, hL⟩ := h3.lipschitzWith_of_hasCompactSupport h4 (by simp)
  set V := volume.real (closedBall (0:E) 2) with hV
  refine ⟨(∫ y, σ y)⁻¹ * (L * V), by positivity, ?_⟩
  intro F _ _ u hu x r T hr hT
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT x (by simp; positivity))
  have hcu := hu.1.continuous
  have hcσ := h3.continuous
  refine ((hu.1.differentiable (by simp) x).hasFDerivAt).le_of_lip' (by positivity) ?_
  filter_upwards [closedBall_mem_nhds x hr] with x' hx'
  have hw : ‖x' - x‖ ≤ r := by simpa [dist_eq_norm] using hx'
  have hint : ∀ a b : E, Integrable (fun y => σ (y - a) • u (b + r • y)) := fun a b => by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (h4.comp_homeomorph (Homeomorph.subRight a)).smul_right
  have e1 : (∫ y, σ y) • (u x' - u x)
      = ∫ y, (σ (y - r⁻¹ • (x' - x)) - σ y) • u (x + r • y) := by
    rw [smul_sub, ← hu.2 x' r, ← hu.2 x r,
      ← integral_sub_right_eq_self (fun y => σ y • u (x' + r • y)) (r⁻¹ • (x' - x))]
    have : ∀ y, x' + r • (y - r⁻¹ • (x' - x)) = x + r • y := fun y => by
      rw [smul_sub, smul_inv_smul₀ hr.ne']; abel
    simp only [this, sub_smul]
    rw [integral_sub (hint _ _) (by simpa using hint 0 x)]
  have hw2 : ‖r⁻¹ • (x' - x)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr]; simpa using hw
  have e2 : ∫ y, (σ (y - r⁻¹ • (x' - x)) - σ y) • u (x + r • y)
      = ∫ y in closedBall (0:E) 2, (σ (y - r⁻¹ • (x' - x)) - σ y) • u (x + r • y) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hy' : 2 < ‖y‖ := by simpa using hy
    have := norm_sub_norm_le y (r⁻¹ • (x' - x))
    rw [h5 y (by linarith), h5 _ (by linarith)]; simp
  have e3 : ‖∫ y in closedBall (0:E) 2, (σ (y - r⁻¹ • (x' - x)) - σ y) • u (x + r • y)‖
      ≤ (L * (r⁻¹ * ‖x' - x‖) * T) * V := by
    apply norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    intro y hy
    have hy' : ‖y‖ ≤ 2 := by simpa using hy
    rw [norm_smul]
    refine mul_le_mul ?_ (hT _ ?_) (norm_nonneg _) (by positivity)
    · have := hL.dist_le_mul (y - r⁻¹ • (x' - x)) y
      rw [dist_eq_norm, dist_eq_norm] at this
      refine this.trans (le_of_eq ?_)
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
  rw [← e2, ← e1, norm_smul, Real.norm_of_nonneg hI.le] at e3
  calc ‖u x' - u x‖ = (∫ y, σ y)⁻¹ * ((∫ y, σ y) * ‖u x' - u x‖) := by field_simp
    _ ≤ (∫ y, σ y)⁻¹ * ((L * (r⁻¹ * ‖x' - x‖) * T) * V) := by gcongr
    _ = _ := by ring

lemma MV.iter {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : E → ℝ} (h3 : ContDiff ℝ (⊤ : ℕ∞) σ) (h4 : HasCompactSupport σ)
    {C : ℝ} (H : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F), MV σ u →
      ∀ (x : E) (r T : ℝ), 0 < r → (∀ z, ‖z - x‖ ≤ 2 * r → ‖u z‖ ≤ T) →
        ‖_root_.fderiv ℝ u x‖ ≤ C / r * T) (k : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F), MV σ u →
      ∀ (x : E) (r T : ℝ), 0 < r → (∀ z, ‖z - x‖ ≤ 2 * r * k → ‖u z‖ ≤ T) →
        ‖iteratedFDeriv ℝ k u x‖ ≤ (C / r) ^ k * T := by
  induction k with
  | zero => intro F _ _ u hu x r T hr hT; simpa using hT x (by simp)
  | succ k ih =>
    intro F _ _ u hu x r T hr hT
    rw [← norm_iteratedFDeriv_fderiv, pow_succ, mul_assoc]
    refine ih _ _ (hu.fderiv h3 h4) x r _ hr fun z hz => H F u hu z r T hr fun w hw => hT w ?_
    calc ‖w - x‖ ≤ ‖w - z‖ + ‖z - x‖ := by simpa using norm_add_le (w - z) (z - x)
      _ ≤ 2 * r + 2 * r * k := by gcongr
      _ = _ := by push_cast; ring

/-- super-geometric derivative bounds -/
lemma deriv_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (hΔ : ∀ x, Laplacian.laplacian u x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ (R ε : ℝ), 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ x, ‖x‖ ≤ R → ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k u x‖ ≤ T * ε ^ k * k.factorial := by
  borelize E
  obtain ⟨Ψ, σ, h1, h2, h3, h4, h5, h6, ⟨y0, h7⟩, h8⟩ := exists_kernel E
  have hI : 0 < ∫ y, σ y := by
    refine h3.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero h4 h6 h7
  have hm := MV.of_harmonic Ψ σ h1 h2 h3 h4 h5 hI u hu hΔ
  obtain ⟨C, hC, H⟩ := MV.grad h3 h4 h8 hI
  refine ⟨hm.1, fun R ε hε => ?_⟩
  -- radius `D` so large that `2 C e / D ≤ ε`
  set D : ℝ := 2 * (C + 1) * Real.exp 1 / ε with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0:E) (R + D)).exists_bound_of_continuousOn hu.continuous.continuousOn
  refine ⟨max T 0, le_max_right _ _, fun x hx k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Or.inl (hT x (by simpa using by linarith))
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have := MV.iter h3 h4 H k ℝ u hm x (D / (2 * k)) (max T 0) (by positivity) (fun z hz => by
    refine (hT z ?_).trans (le_max_left _ _)
    have e : 2 * (D / (2 * k)) * k = D := by field_simp
    rw [e] at hz
    have := norm_add_le (z - x) x
    simp only [sub_add_cancel] at this
    simpa using by linarith)
  refine this.trans ?_
  have h9 : (k:ℝ) ^ k ≤ Real.exp 1 ^ k * k.factorial := by
    have := Real.pow_div_factorial_le_exp k hk'.le k
    rw [div_le_iff₀ (by positivity)] at this
    rwa [← Real.exp_nat_mul, mul_one]
  have h10 : C / (D / (2 * k)) ≤ (ε / Real.exp 1) * k := by
    have : C / (D / (2 * k)) = (C / (C + 1)) * ((ε / Real.exp 1) * k) := by
      rw [hD]; field_simp
    rw [this]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  calc (C / (D / (2 * k))) ^ k * max T 0 ≤ ((ε / Real.exp 1) * k) ^ k * max T 0 := by gcongr
    _ = (ε / Real.exp 1) ^ k * (k:ℝ) ^ k * max T 0 := by rw [mul_pow]
    _ ≤ (ε / Real.exp 1) ^ k * (Real.exp 1 ^ k * k.factorial) * max T 0 := by gcongr
    _ = _ := by rw [div_pow]; field_simp

lemma iter_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p v : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => u (p + t • v))
      = fun t => iteratedFDeriv ℝ k u (p + t • v) (fun _ => v) := by
  induction k with
  | zero => ext t; simp
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih, iteratedFDeriv_succ_apply_left]
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) (p + t • v) :=
      (hu.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) _
    have h2 : HasDerivAt (fun t : ℝ => p + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    have h3 := h1.hasFDerivAt.comp_hasDerivAt t h2
    have h4 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (fun _ => v)).hasFDerivAt).comp_hasDerivAt t h3
    exact h4.deriv

lemma taylor_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hb : ∀ (R ε : ℝ), 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ x, ‖x‖ ≤ R → ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k u x‖ ≤ T * ε ^ k * k.factorial) (p v : E) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u p (fun _ => v))) (u (p + v)) := by
  set ε : ℝ := 1 / (4 * (‖v‖ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεv : ε * ‖v‖ ≤ 1 / 4 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨T, hT0, hT⟩ := hb (‖p‖ + ‖v‖) ε hε0
  have hv : ∀ x, ‖x‖ ≤ ‖p‖ + ‖v‖ → ∀ k : ℕ, ‖iteratedFDeriv ℝ k u x (fun _ => v)‖
      ≤ T * (1 / 4) ^ k * k.factorial := by
    intro x hx k
    refine ((iteratedFDeriv ℝ k u x).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ (T * ε ^ k * k.factorial) * ‖v‖ ^ k := by gcongr; exact hT x hx k
      _ = T * (ε * ‖v‖) ^ k * k.factorial := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have hs : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u p (fun _ => v))) := by
    refine Summable.of_norm_bounded (g := fun k => T * (1 / 4 : ℝ) ^ k)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left T) fun k => ?_
    rw [norm_mul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    exact (hv p (by simp) k).trans (le_of_eq (by ring))
  rw [hs.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  set g : ℝ → ℝ := fun t => u (p + t • v) with hg
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := hu.comp (by fun_prop)
  have hun : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hiw : ∀ k : ℕ, ∀ t ∈ Icc (0:ℝ) 1, iteratedDerivWithin k g (Icc 0 1) t
      = iteratedFDeriv ℝ k u (p + t • v) (fun _ => v) := by
    intro k t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hun
      ((hgs.of_le (by exact_mod_cast le_top)).contDiffAt) ht, hg, iter_line u hu]
  have hrem : ∀ N : ℕ, ‖u (p + v) - ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u p (fun _ => v))‖ ≤ T * (1 / 2) ^ (N + 1) := by
    intro N
    have h := taylor_mean_remainder_bound (f := g) (a := 0) (b := 1) (x := 1) (n := N)
      (C := T * (1 / 4) ^ (N + 1) * (N + 1).factorial) zero_le_one
      ((hgs.of_le (by exact_mod_cast le_top)).contDiffOn) (by simp) (by
        intro y hy
        rw [hiw _ y hy]
        refine hv _ ((norm_add_le _ _).trans ?_) _
        rw [norm_smul, Real.norm_of_nonneg hy.1]
        have := mul_le_of_le_one_left (norm_nonneg v) hy.2
        linarith)
    rw [taylor_within_apply] at h
    have e : ∑ k ∈ Finset.range (N + 1), (((k.factorial : ℝ)⁻¹ * (1 - 0) ^ k) •
        iteratedDerivWithin k g (Icc 0 1) 0) = ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u p (fun _ => v)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hiw k 0 (by simp)]; simp
    rw [e] at h
    have e2 : g 1 = u (p + v) := by simp [hg]
    rw [e2] at h
    refine h.trans ?_
    have h2 : ((N:ℝ) + 1) ≤ 2 ^ (N + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le
    have h3 : T * (1 / 4) ^ (N + 1) * (N + 1).factorial * (1 - 0) ^ (N + 1) / N.factorial
        = T * ((1 / 4) ^ (N + 1) * (N + 1)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; simp
    rw [h3]
    gcongr
    calc (1 / 4 : ℝ) ^ (N + 1) * (N + 1) ≤ (1 / 4) ^ (N + 1) * 2 ^ (N + 1) := by gcongr
      _ = _ := by rw [← mul_pow]; norm_num
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => T * (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul T
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim
  rw [norm_sub_rev]; exact hrem N

/-- holomorphic extension along a holomorphic curve -/
lemma ext_curve {n : ℕ} (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ x, Laplacian.laplacian u x = 0) (p : EuclideanSpace ℝ (Fin n)) (U : Set ℂ)
    (hU : IsOpen U) (Γ : Fin n → ℂ → ℂ) (hΓ : ∀ j, DifferentiableOn ℂ (Γ j) U)
    (hB : ∀ j, ∀ z ∈ U, ‖Γ j z‖ ≤ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ j, Γ j z = (v j : ℂ)) → G z = (u (p + v) : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨hus, hb⟩ := deriv_bound u hu hΔ
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨T, hT0, hT⟩ := hb ‖p‖ (1 / (2 * n)) (by positivity)
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun j => EuclideanSpace.single j 1 with he
  set a : (k : ℕ) → (Fin k → Fin n) → ℝ := fun k i =>
    (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u p (fun l => e (i l)) with ha
  have ha' : ∀ k i, ‖a k i‖ ≤ T * (1 / (2 * n)) ^ k := by
    intro k i
    rw [ha]; simp only
    rw [norm_mul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine ((iteratedFDeriv ℝ k u p).le_opNorm _).trans ?_
    have : ∏ l, ‖e (i l)‖ = 1 := by simp [he]
    rw [this, mul_one]
    exact (hT p le_rfl k).trans (le_of_eq (by ring))
  set F : ℕ → ℂ → ℂ := fun k z => ∑ i : Fin k → Fin n, (a k i : ℂ) * ∏ l, Γ (i l) z with hF
  refine ⟨fun z => ∑' k, F k z, ?_, ?_⟩
  · refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k => T * (1 / 2 : ℝ) ^ k)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left T) ?_ hU ?_
    · intro k
      refine DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.const_mul ?_ _)
      exact DifferentiableOn.fun_finsetProd fun l _ => hΓ (i l)
    · intro k z hz
      calc ‖F k z‖ ≤ ∑ i : Fin k → Fin n, T * (1 / (2 * n)) ^ k := by
            refine norm_sum_le_of_le _ fun i _ => ?_
            rw [norm_mul, Complex.norm_real, norm_prod]
            calc _ ≤ T * (1 / (2 * n)) ^ k * 1 := by
                  refine mul_le_mul (ha' k i) ?_ (by positivity) (by positivity)
                  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ => hB _ z hz
              _ = _ := mul_one _
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            rw [mul_left_comm, ← mul_pow]
            congr 2; field_simp
  · intro z hz v hv
    have hsum := taylor_sum u hus hb p v
    simp only
    rw [← hsum.tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    have hv' : v = ∑ j, v j • e j := by
      ext j
      simp [he, Finset.sum_apply, Pi.single_apply]
    have : iteratedFDeriv ℝ k u p (fun _ => v)
        = ∑ i : Fin k → Fin n, (∏ l, v (i l)) * iteratedFDeriv ℝ k u p (fun l => e (i l)) := by
      conv_lhs => rw [hv']
      rw [ContinuousMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    rw [this, hF]; simp only [hv, ha]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- a real analytic function of one variable extends holomorphically -/
lemma cplx (c : ℝ → ℝ) (hc : AnalyticAt ℝ c 0) : ∃ C : ℂ → ℂ, AnalyticAt ℂ C 0 ∧
    ∀ᶠ t : ℝ in 𝓝 0, C t = (c t : ℂ) := by
  obtain ⟨q, r, hq⟩ := hc
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq.r_pos
  have hδ0' : (0:ℝ) < δ := by exact_mod_cast hδ0
  obtain ⟨K, hK0, hK⟩ := q.norm_mul_pow_le_of_lt_radius (hδ.trans_le hq.r_le)
  have hco : ∀ k, ‖q.coeff k‖ * (δ:ℝ) ^ k ≤ K := fun k => by
    refine le_trans ?_ (hK k)
    gcongr
    refine ((q k).le_opNorm _).trans ?_
    simp
  refine ⟨fun z => ∑' k, (q.coeff k : ℂ) * z ^ k, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (fun z : ℂ => ∑' k, (q.coeff k : ℂ) * z ^ k) (ball 0 (δ / 2)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k => K * (1 / 2 : ℝ) ^ k)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K) ?_ isOpen_ball ?_
      · intro k; fun_prop
      · intro k z hz
        have hz' : ‖z‖ ≤ δ * (1 / 2) := by
          have := mem_ball_zero_iff.1 hz
          linarith
        rw [norm_mul, norm_pow, Complex.norm_real]
        calc _ ≤ ‖q.coeff k‖ * (δ * (1 / 2)) ^ k := by gcongr
          _ = (‖q.coeff k‖ * δ ^ k) * (1 / 2) ^ k := by rw [mul_pow]; ring
          _ ≤ _ := by gcongr; exact hco k
    exact hd.analyticAt (ball_mem_nhds _ (by positivity))
  · filter_upwards [ball_mem_nhds (0:ℝ) hδ0'] with t ht
    have ht' : t ∈ Metric.eball (0:ℝ) r := by
      refine Metric.eball_subset_eball hδ.le ?_
      rw [Metric.eball_coe]; exact ht
    have := (hq.hasSum ht').tsum_eq
    rw [zero_add] at this
    rw [← this, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp [mul_comm]

lemma harm_spec {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u univ) :
    ContDiff ℝ 2 u ∧ ∀ x, Laplacian.laplacian u x = 0 :=
  ⟨contDiff_iff_contDiffAt.2 fun x => (hu x (mem_univ x)).1, fun x => (hu x (mem_univ x)).2.self_of_nhds⟩

/-- a set that contains a nonconstant analytic arc carries an analytic function that no harmonic
function on the whole space matches -/
lemma no_match {n : ℕ} (hn : 2 ≤ n) (M : Set (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : AnalyticAt ℝ γ 0)
    (hM : ∀ᶠ t in 𝓝 0, γ t ∈ M) (hne : ∀ᶠ t in 𝓝[≠] 0, γ t ≠ γ 0) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, AnalyticOnNhd ℝ f univ ∧
      ∀ u, InnerProductSpace.HarmonicOnNhd u univ → ¬ EqOn u f M := by
  set p := γ 0 with hp
  have hcoord : ∀ j, AnalyticAt ℝ (fun t => γ t j - p j) 0 := fun j => by
    have h1 : AnalyticAt ℝ (fun t => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (γ t)) 0 :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).analyticAt _).comp hγ
    exact h1.sub analyticAt_const
  choose Γ hΓa hΓr using fun j => cplx _ (hcoord j)
  have hΓ0 : ∀ j, Γ j 0 = 0 := fun j => by
    have := (hΓr j).self_of_nhds
    simpa [hp] using this
  -- a common disc
  have ev1 : ∀ᶠ z in 𝓝 (0:ℂ), ∀ j, AnalyticAt ℂ (Γ j) z :=
    eventually_all.2 fun j => (hΓa j).eventually_analyticAt
  have ev2 : ∀ᶠ z in 𝓝 (0:ℂ), ∀ j, ‖Γ j z‖ ≤ 1 := eventually_all.2 fun j => by
    have := (hΓa j).continuousAt.norm
    have h1 : ‖Γ j 0‖ < 1 := by simp [hΓ0]
    exact (this.eventually_lt_const h1).mono fun _ h => h.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  set U := ball (0:ℂ) δ with hU
  have h0U : (0:ℂ) ∈ U := mem_ball_self hδ
  set h : ℂ → ℂ := fun z => ∑ j, (Γ j z) ^ 2 with hh
  have hhU : AnalyticOnNhd ℂ h U := fun z hz =>
    Finset.analyticAt_fun_sum _ fun j _ => ((hball z hz).1 j).pow 2
  have hh0 : h 0 = 0 := by simp [hh, hΓ0]
  have hΓr' : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, Γ j t = ((γ t j - p j : ℝ) : ℂ) := eventually_all.2 hΓr
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 ((0:ℝ):ℂ)) := Complex.continuous_ofReal.tendsto 0
      exact (by simpa using this : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  -- `h` is not constant near `0`
  have hopen : 𝓝 (h 0) ≤ map h (𝓝 0) := by
    refine (hhU 0 h0U).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
    have h1 := htend.eventually (hc.filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (hne.and (hΓr'.filter_mono nhdsWithin_le_nhds))).exists
    rw [hh0, hh] at ht1
    simp only [ht3] at ht1
    have ht1' : ∑ j, (γ t j - p j) ^ 2 = 0 := by exact_mod_cast ht1
    apply ht2
    ext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (γ t j - p j))).1 ht1' j (Finset.mem_univ _)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  have himg : h '' U ∈ 𝓝 (0:ℂ) := by
    rw [← hh0]
    exact hopen (image_mem_map (isOpen_ball.mem_nhds h0U))
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.1 himg
  obtain ⟨z0, hz0, hz0'⟩ : ((-(η / 2) : ℝ) : ℂ) ∈ h '' U := by
    apply hηs
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  set ε := η / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ε + ∑ j, (x j - p j) ^ 2 := fun x => by positivity
  refine ⟨fun x => (ε + ∑ j, (x j - p j) ^ 2)⁻¹, ?_, ?_⟩
  · intro x _
    refine AnalyticAt.inv ?_ (hpos x).ne'
    refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
    exact (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).analyticAt x).sub
      analyticAt_const).pow 2
  · intro u hu heq
    obtain ⟨hu2, hΔ⟩ := harm_spec hu
    obtain ⟨G, hG, hGv⟩ := ext_curve hn u hu2 hΔ p U isOpen_ball Γ
      (fun j z hz => ((hball z hz).1 j).differentiableAt.differentiableWithinAt)
      (fun j z hz => (hball z hz).2 j)
    have hGa : AnalyticOnNhd ℂ G U := hG.analyticOnNhd isOpen_ball
    have h1 : AnalyticOnNhd ℂ (fun z => G z * (ε + h z)) U :=
      hGa.mul (analyticOnNhd_const.add hhU)
    have h2 : AnalyticOnNhd ℂ (fun _ : ℂ => (1:ℂ)) U := analyticOnNhd_const
    have hfr : ∃ᶠ z in 𝓝[≠] (0:ℂ), (fun z => G z * (ε + h z)) z = (fun _ => 1) z := by
      refine htend.frequently (Eventually.frequently ?_)
      have hUt : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t:ℂ) ∈ U :=
        htend.eventually (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0U))
      filter_upwards [hUt, hΓr'.filter_mono nhdsWithin_le_nhds, hM.filter_mono nhdsWithin_le_nhds]
        with t ht1 ht2 ht3
      have e1 := hGv t ht1 (γ t - p) (fun j => by simpa using ht2 j)
      rw [add_sub_cancel, heq ht3] at e1
      have e2 : h t = ((∑ j, (γ t j - p j) ^ 2 : ℝ) : ℂ) := by
        rw [hh]; simp only [ht2]; push_cast; rfl
      rw [e1, e2, ← Complex.ofReal_add, ← Complex.ofReal_mul, inv_mul_cancel₀ (hpos _).ne']
      simp
    have := h1.eqOn_of_preconnected_of_frequently_eq h2 (convex_ball _ _).isPreconnected h0U hfr hz0
    simp only [hz0'] at this
    simp at this

open OMA.S_mo_394192_c2

lemma pos_dim {n d : ℕ} (hn : 2 ≤ n) (M : Set (EuclideanSpace ℝ (Fin n))) (hne : M.Nonempty)
    (hM : IsAnalyticSubmanifold d M) (hd : 0 < d) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, AnalyticOnNhd ℝ f univ ∧
      ∀ u, InnerProductSpace.HarmonicOnNhd u univ → ¬ EqOn u f M := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨Φ, hps, hΦ, hΦs, hsl⟩ := hM.2 p hp
  set w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1 with hw
  set l : ℝ → EuclideanSpace ℝ (Fin n) := fun t => Φ p + t • w with hl
  have hlc : Continuous l := by fun_prop
  have hl0 : l 0 = Φ p := by simp [hl]
  have hlt : ∀ᶠ t in 𝓝 0, l t ∈ Φ.target :=
    hlc.continuousAt.eventually_mem (by rw [hl0]; exact Φ.open_target.mem_nhds (Φ.map_source hps))
  refine no_match hn M (fun t => Φ.symm (l t)) ?_ ?_ ?_
  · refine AnalyticAt.comp (hΦs _ (by rw [hl0]; exact Φ.map_source hps)) ?_
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  · filter_upwards [hlt] with t ht
    refine (hsl _ (Φ.map_target ht)).2 fun i hi => ?_
    rw [Φ.right_inv ht]
    have h1 := (hsl p hps).1 hp i hi
    have h2 : i ≠ ⟨0, by omega⟩ := fun h => by rw [h] at hi; simp at hi; omega
    simp [hl, h1, hw, h2]
  · filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0 h
    have h1 := congrArg Φ h
    rw [Φ.right_inv ht, Φ.right_inv (by rw [hl0]; exact Φ.map_source hps)] at h1
    have h2 : t • w = 0 := by simpa [hl] using h1
    have h3 : w ≠ 0 := by simp [hw]
    exact ht0 ((smul_eq_zero.1 h2).resolve_right h3)

lemma zero_dim_finite {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) (hc : IsCompact M)
    (hM : IsAnalyticSubmanifold 0 M) : M.Finite := by
  refine hc.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff']
  intro p hp
  obtain ⟨Φ, hps, -, -, hsl⟩ := hM.2 p hp
  refine ⟨Φ.source, Φ.open_source, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxM⟩
    refine Φ.injOn hx hps ?_
    ext i
    rw [(hsl x hx).1 hxM i (Nat.zero_le _), (hsl p hps).1 hp i (Nat.zero_le _)]
  · rintro rfl; exact ⟨hps, hp⟩

/-- the real part of a polynomial of `a + i b`, with `a`, `b` orthonormal, is harmonic -/
lemma harmonic_poly {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)
    (hL : ∑ i, (L (EuclideanSpace.single i 1)) ^ 2 = 0) (P : Polynomial ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun x => (P.eval (L x)).re) univ := by
  have hd : ∀ (Q : Polynomial ℂ) x, HasFDerivAt (fun x => Q.eval (L x)) ((Q.derivative.eval (L x)) • L) x := by
    intro Q x
    have h1 := (Q.hasDerivAt (L x)).comp_hasFDerivAt_of_eq x L.hasFDerivAt rfl
    exact h1
  have hs : ∀ (Q : Polynomial ℂ), ContDiff ℝ 2 (fun x => Q.eval (L x)) := by
    intro Q
    have : ContDiff ℝ 2 (fun z : ℂ => Q.eval z) := by
      have h := Polynomial.contDiff_aeval (𝕜 := ℂ) Q 2
      simp only [Polynomial.coe_aeval_eq_eval] at h
      exact h.restrict_scalars ℝ
    exact this.comp L.contDiff
  have hC : InnerProductSpace.HarmonicOnNhd (fun x => P.eval (L x)) univ := by
    intro x _
    refine ⟨(hs P).contDiffAt, Eventually.of_forall fun x => ?_⟩
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    have e1 : fderiv ℝ (fun x => P.eval (L x)) = fun x => (P.derivative.eval (L x)) • L := by
      ext1 x; exact (hd P x).fderiv
    have : ∀ i, iteratedFDeriv ℝ 2 (fun x => P.eval (L x)) x
        ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i]
        = P.derivative.derivative.eval (L x) * (L (EuclideanSpace.single i 1)) ^ 2 := by
      intro i
      rw [iteratedFDeriv_two_apply, e1, ((hd P.derivative x).smul_const L).fderiv]
      simp; ring
    simp only [this, ← Finset.mul_sum, hL, mul_zero, Pi.zero_apply]
  exact hC.comp_CLM Complex.reCLM

lemma exists_L {n : ℕ} (hn : 2 ≤ n) (M : Set (EuclideanSpace ℝ (Fin n))) (hf : M.Finite) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ, ∑ i, (L (EuclideanSpace.single i 1)) ^ 2 = 0 ∧ InjOn L M := by
  classical
  have := hf.to_subtype
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun q : {q : M × M // q.1 ≠ q.2} => (q.1.1 : EuclideanSpace ℝ (Fin n)) - q.1.2)
    (fun q => sub_ne_zero.2 fun h => q.2 (Subtype.ext h))
  set a := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (LinearMap.toContinuousLinearMap φ) with ha
  have ha' : ∀ x, inner ℝ a x = φ x := fun x => by simp [ha]
  -- a vector orthogonal to `a` of the same length
  obtain ⟨b, hb1, hb2⟩ : ∃ b : EuclideanSpace ℝ (Fin n), inner ℝ a b = 0 ∧ ‖b‖ = ‖a‖ := by
    have hr : 0 < Module.finrank ℝ (ℝ ∙ a)ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
      have h2 := finrank_span_le_card (R := ℝ) ({a} : Set (EuclideanSpace ℝ (Fin n)))
      rw [Set.toFinset_singleton, Finset.card_singleton] at h2
      rw [finrank_euclideanSpace_fin] at h1
      omega
    have := Module.nontrivial_of_finrank_pos hr
    obtain ⟨c, hc⟩ := exists_norm_eq (ℝ ∙ a)ᗮ (norm_nonneg a)
    exact ⟨c, Submodule.mem_orthogonal_singleton_iff_inner_right.1 c.2, by simpa using hc⟩
  refine ⟨Complex.ofRealCLM.comp (innerSL ℝ a) + Complex.I • Complex.ofRealCLM.comp (innerSL ℝ b), ?_, ?_⟩
  · have e : ∀ i, (Complex.ofRealCLM.comp (innerSL ℝ a) + Complex.I • Complex.ofRealCLM.comp (innerSL ℝ b))
        (EuclideanSpace.single i 1) = (a i : ℂ) + Complex.I * b i := fun i => by
      simp [EuclideanSpace.inner_single_right]
    simp only [e]
    have h1 : ∑ i, (a i) ^ 2 = ∑ i, (b i) ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hb2]
    have h2 : ∑ i, a i * b i = 0 := by
      rw [← hb1, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    have h3 : ∀ i, ((a i : ℂ) + Complex.I * b i) ^ 2
        = (((a i) ^ 2 - (b i) ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((a i * b i : ℝ) : ℂ) := fun i => by
      push_cast
      linear_combination (b i : ℂ) ^ 2 * Complex.I_sq
    simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, h2,
      Finset.sum_sub_distrib, h1]
    simp
  · intro x hx y hy hxy
    by_contra hne
    apply hφ ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hne (congrArg Subtype.val h)⟩
    have := congrArg Complex.re hxy
    simp at this
    rw [map_sub, ← ha', ← ha', this, sub_self]

lemma finite_match {n : ℕ} (hn : 2 ≤ n) (M : Set (EuclideanSpace ℝ (Fin n))) (hf : M.Finite)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ u, InnerProductSpace.HarmonicOnNhd u univ ∧ EqOn u f M := by
  classical
  obtain ⟨L, hL, hi⟩ := exists_L hn M hf
  refine ⟨_, harmonic_poly L hL (Lagrange.interpolate hf.toFinset L (fun x => (f x : ℂ))), ?_⟩
  intro x hx
  simp only
  rw [Lagrange.eval_interpolate_at_node _ (by simpa using hi) (by simpa using hx)]
  simp

end OMA.P_mo_394192_c2

theorem OMA.solution : type_of% @OMA.S_mo_394192_c2.main := by
  intro n d hn M hne hc hM
  constructor
  · intro H
    by_contra hd
    obtain ⟨f, hf, hno⟩ := OMA.P_mo_394192_c2.pos_dim hn M hne hM (Nat.pos_of_ne_zero hd)
    obtain ⟨u, hu, he⟩ := H f hf
    exact hno u hu he
  · rintro rfl f _
    exact OMA.P_mo_394192_c2.finite_match hn M (OMA.P_mo_394192_c2.zero_dim_finite M hc hM) f
