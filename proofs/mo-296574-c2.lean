import OMAStatements.S_mo_296574_c2

namespace OMA.P_mo_296574_c2

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Real
open OMA.S_mo_296574_c2

/-- Mean value inequality on one circle. -/
lemma circ {g : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hg : DifferentiableOn ℂ g (closedBall c R)) :
    ENNReal.ofReal (2 * π) * ‖g c‖ₑ ≤ ∫⁻ θ in Ioo (-π) π, ‖g (circleMap c r θ)‖ₑ := by
  have h1 : DiffContOnCl ℂ g (ball c |r|) := by
    rw [abs_of_pos hr]
    exact (hg.mono (closedBall_subset_closedBall hrR)).diffContOnCl_ball subset_rfl
  have h2 := h1.circleAverage
  rw [Real.circleAverage_def] at h2
  have hper : Function.Periodic (fun θ => g (circleMap c r θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap c r θ]
  have h3 : ∫ θ in (0:ℝ)..2 * π, g (circleMap c r θ) = ∫ θ in (-π)..π, g (circleMap c r θ) := by
    have := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add] at this
    rw [this]
    congr 1
    ring
  rw [h3] at h2
  have h4 : (2 * π) • g c = ∫ θ in (-π)..π, g (circleMap c r θ) := by
    rw [← h2, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have h5 : ENNReal.ofReal (2 * π) * ‖g c‖ₑ = ‖(2 * π) • g c‖ₑ := by
    rw [enorm_smul, Real.enorm_of_nonneg (by positivity)]
  rw [h5, h4, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  exact enorm_integral_le_lintegral_enorm _

/-- Mean value inequality on a disc. -/
lemma disc {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall c R)) :
    ENNReal.ofReal (R / 2) * (ENNReal.ofReal (2 * π) * ENNReal.ofReal (R / 2)) * ‖g c‖ₑ
      ≤ ∫⁻ z in closedBall c R, ‖g z‖ₑ := by
  have hpol : ∀ p : ℝ × ℝ, c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
    push_cast
    rfl
  have hmem : ∀ p ∈ Ioo (R / 2) R ×ˢ Ioo (-π) π, circleMap c p.1 p.2 ∈ closedBall c R := by
    rintro ⟨r, θ⟩ ⟨⟨h1, h2⟩, -⟩
    simp only at h1 h2
    have : 0 < r := by linarith
    simp [circleMap, abs_of_pos this, h2.le]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖g (circleMap c p.1 p.2)‖ₑ)
      (Ioo (R / 2) R ×ˢ Ioo (-π) π) := by
    refine (hg.continuousOn.comp (t := closedBall c R) ?_ hmem).enorm
    refine Continuous.continuousOn ?_
    unfold circleMap
    fun_prop
  calc _ = ∫⁻ r in Ioo (R / 2) R, ENNReal.ofReal (R / 2) * (ENNReal.ofReal (2 * π) * ‖g c‖ₑ) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        have : R - R / 2 = R / 2 := by ring
        rw [this]
        ring
    _ ≤ ∫⁻ r in Ioo (R / 2) R, ENNReal.ofReal (R / 2) *
          ∫⁻ θ in Ioo (-π) π, ‖g (circleMap c r θ)‖ₑ := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        gcongr
        exact circ (by linarith [hr.1]) hr.2.le hg
    _ = ∫⁻ p in Ioo (R / 2) R ×ˢ Ioo (-π) π,
          ENNReal.ofReal (R / 2) * ‖g (circleMap c p.1 p.2)‖ₑ := by
        rw [Measure.volume_eq_prod, setLIntegral_prod]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        · exact (hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).const_mul _
    _ ≤ ∫⁻ p in Ioo (R / 2) R ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 •
          (closedBall c R).indicator (fun z => ‖g z‖ₑ) (c + Complex.polarCoord.symm p) := by
        refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
        rw [hpol, indicator_of_mem (hmem p hp), smul_eq_mul]
        gcongr
        exact hp.1.1.le
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          (closedBall c R).indicator (fun z => ‖g z‖ₑ) (c + Complex.polarCoord.symm p) := by
        refine lintegral_mono_set ?_
        rw [polarCoord_target]
        exact prod_mono (fun r hr => lt_trans (by positivity) hr.1) subset_rfl
    _ = ∫⁻ z, (closedBall c R).indicator (fun z => ‖g z‖ₑ) (c + z) :=
        Complex.lintegral_comp_polarCoord_symm
          (fun z => (closedBall c R).indicator (fun z => ‖g z‖ₑ) (c + z))
    _ = _ := by
        rw [lintegral_add_left_eq_self, lintegral_indicator measurableSet_closedBall]

abbrev H : Set ℂ := {z : ℂ | 0 < z.im}

lemma rect_sub {x₁ x₂ y₁ y₂ : ℝ} (h : 0 < y₁) : Icc x₁ x₂ ×ℂ Icc y₁ y₂ ⊆ H := by
  intro z hz
  exact lt_of_lt_of_le h hz.2.1

lemma rect_compact (x₁ x₂ y₁ y₂ : ℝ) : IsCompact (Icc x₁ x₂ ×ℂ Icc y₁ y₂) :=
  isCompact_Icc.reProdIm isCompact_Icc

lemma point {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g H) {x₁ x₂ y₁ y₂ : ℝ} (h : 0 < y₁)
    {z : ℂ} (hz : z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂) :
    ENNReal.ofReal (y₁ / 2 / 2) * (ENNReal.ofReal (2 * π) * ENNReal.ofReal (y₁ / 2 / 2)) * ‖g z‖ₑ
      ≤ areaNorm 1 g (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ - y₁ / 2) (y₂ + y₁ / 2) := by
  have hsub : closedBall z (y₁ / 2) ⊆
      Icc (x₁ - y₁ / 2) (x₂ + y₁ / 2) ×ℂ Icc (y₁ - y₁ / 2) (y₂ + y₁ / 2) := by
    intro w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (w - z)).trans hw)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans hw)
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    obtain ⟨⟨a, b⟩, c, d⟩ := hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine (disc (by positivity) (hg.mono (hsub.trans (rect_sub (by linarith))))).trans ?_
  rw [areaNorm, eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_mono_set hsub

/-- `N` is bounded by the supremum on the rectangle, and bounds the area `L^1` norm. -/
structure Good (N : (ℂ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℝ≥0∞) : Prop where
  up : ∀ x₁ x₂ y₁ y₂ : ℝ, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (g : ℂ → ℂ) (M : ℝ≥0∞),
    (∀ z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂, ‖g z‖ₑ ≤ M) → N g x₁ x₂ y₁ y₂ ≤ M * K
  low : ∀ x₁ x₂ y₁ y₂ : ℝ, 0 < y₁ → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g H →
    areaNorm 1 g x₁ x₂ y₁ y₂ ≤ N g x₁ x₂ y₁ y₂ * K

lemma transfer {N N' : (ℂ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℝ≥0∞} (hN : Good N) (hN' : Good N')
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) H)
    (hf : DifferentiableOn ℂ f H) (hc : ConvergesLoc N F f) : ConvergesLoc N' F f := by
  intro x₁ x₂ y₁ y₂ hx hy hy'
  obtain ⟨K, hK, h1⟩ := hN'.up x₁ x₂ y₁ y₂
  obtain ⟨L, hL, h2⟩ := hN.low (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ - y₁ / 2) (y₂ + y₁ / 2)
    (by linarith)
  have h3 := hc (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ - y₁ / 2) (y₂ + y₁ / 2)
    (by linarith) (by linarith) (by linarith)
  set C : ℝ≥0∞ :=
    ENNReal.ofReal (y₁ / 2 / 2) * (ENNReal.ofReal (2 * π) * ENNReal.ofReal (y₁ / 2 / 2)) with hC
  have hC0 : C ≠ 0 := by
    have : 0 < y₁ / 2 / 2 := by positivity
    simp [hC, this, Real.pi_pos]
  have hCt : C ≠ ⊤ := by
    simp [hC, ENNReal.mul_eq_top]
  have h4 : Tendsto (fun n => N (F n - f) (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ - y₁ / 2) (y₂ + y₁ / 2)
      * (L * C⁻¹ * K)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := L * C⁻¹ * K) h3
      (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hL (ENNReal.inv_ne_top.2 hC0)) hK))
    rwa [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le) ?_
  intro n
  have hd : DifferentiableOn ℂ (F n - f) H := (hF n).sub hf
  refine (h1 _ (N (F n - f) (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ - y₁ / 2) (y₂ + y₁ / 2) * L * C⁻¹)
    fun z hz => ?_).trans (le_of_eq (by ring))
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hC0) (Or.inl hCt), mul_comm]
  exact (point hd hy hz).trans (h2 _ hd)

lemma expo_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) {m : ℝ≥0∞} (hm : m ≠ ⊤) :
    m ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
  refine ENNReal.rpow_ne_top_of_nonneg ?_ hm
  rcases eq_or_ne p ⊤ with rfl | h
  · simp
  · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
    have := div_le_one_of_le₀ this (by positivity)
    simpa using this

lemma good_area {p : ℝ≥0∞} (hp : 1 ≤ p) : Good (areaNorm p) where
  up x₁ x₂ y₁ y₂ := by
    refine ⟨volume (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ^ p.toReal⁻¹,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (rect_compact _ _ _ _).measure_lt_top.ne,
      fun g M h => ?_⟩
    have := eLpNorm_le_of_ae_enorm_bound (p := p) (f := g) (C := M)
      (ae_restrict_of_forall_mem (μ := volume) (rect_compact x₁ x₂ y₁ y₂).measurableSet h)
    simpa [areaNorm] using this
  low x₁ x₂ y₁ y₂ hy := by
    refine ⟨_, expo_ne_top hp
      ((rect_compact x₁ x₂ y₁ y₂).measure_lt_top (μ := volume)).ne, fun g hg => ?_⟩
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      ((hg.continuousOn.mono (rect_sub (x₁ := x₁) (x₂ := x₂) (y₂ := y₂) hy)).aestronglyMeasurable
        (μ := volume) (rect_compact _ _ _ _).measurableSet)
    simpa only [areaNorm, Measure.restrict_apply_univ] using this

lemma area_one {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g H) {x₁ x₂ y₁ y₂ : ℝ} (hy : 0 < y₁) :
    areaNorm 1 g x₁ x₂ y₁ y₂ = ∫⁻ y in Icc y₁ y₂, ∫⁻ x in Icc x₁ x₂,
      ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ := by
  have hm : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * Complex.I := by
    intro p
    apply Complex.ext <;> simp
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' (Icc x₁ x₂ ×ℂ Icc y₁ y₂)
      = Icc x₁ x₂ ×ˢ Icc y₁ y₂ := by
    ext p
    simp only [mem_preimage, Complex.mem_reProdIm, hm, mem_prod]
    simp
  rw [areaNorm, eLpNorm_one_eq_lintegral_enorm,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding, hpre, Measure.volume_eq_prod,
    setLIntegral_prod_symm]
  · simp only [hm]
  · refine ContinuousOn.aemeasurable ?_ (measurableSet_Icc.prod measurableSet_Icc)
    refine (hg.continuousOn.comp (t := H) ?_ ?_).enorm
    · have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I := by fun_prop
      exact hc.continuousOn.congr fun p _ => hm p
    · intro p hp
      have : 0 < p.2 := lt_of_lt_of_le hy hp.2.1
      simpa [hm] using this

lemma good_hardy {p : ℝ≥0∞} (hp : 1 ≤ p) : Good (hardyNorm p) where
  up x₁ x₂ y₁ y₂ := by
    refine ⟨volume (Icc x₁ x₂) ^ p.toReal⁻¹,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) isCompact_Icc.measure_lt_top.ne,
      fun g M h => ?_⟩
    refine iSup₂_le fun y hy => ?_
    have := eLpNorm_le_of_ae_enorm_bound (p := p) (C := M)
      (f := fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I))
      (ae_restrict_of_forall_mem (μ := volume) (s := Icc x₁ x₂) measurableSet_Icc
        fun x hx => h _ (by simpa [Complex.mem_reProdIm] using ⟨hx, hy⟩))
    simpa using this
  low x₁ x₂ y₁ y₂ hy := by
    refine ⟨volume (Icc x₁ x₂) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) * volume (Icc y₁ y₂),
      ENNReal.mul_ne_top (expo_ne_top hp isCompact_Icc.measure_lt_top.ne)
        isCompact_Icc.measure_lt_top.ne, fun g hg => ?_⟩
    rw [area_one hg hy, ← mul_assoc, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun y hyy => ?_
    have hc : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    have hs : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc x₁ x₂) := by
      refine hg.continuousOn.comp (t := H) hc.continuousOn fun x _ => ?_
      have : 0 < y := lt_of_lt_of_le hy hyy.1
      simpa using this
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      (hs.aestronglyMeasurable (μ := volume) measurableSet_Icc)
    rw [Measure.restrict_apply_univ, eLpNorm_one_eq_lintegral_enorm] at this
    refine this.trans ?_
    gcongr
    exact le_iSup₂ (f := fun y (_ : y ∈ Icc y₁ y₂) => eLpNorm
      (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) p (volume.restrict (Icc x₁ x₂))) y hyy

end OMA.P_mo_296574_c2

open OMA.P_mo_296574_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_296574_c2.main := by
  intro p q hp hq F f hF hf
  exact ⟨transfer (good_hardy hp) (good_hardy hq) hF hf,
    transfer (good_area hp) (good_area hq) hF hf⟩
