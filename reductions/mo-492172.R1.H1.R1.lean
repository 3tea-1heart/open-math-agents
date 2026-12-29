import OMAReductions.R_mo_492172_R1
import Mathlib

-- Reduction mo-492172.R1.H1.R1
-- Credit: @kumagi
-- Source: https://mathoverflow.net/questions/492172

/-!
# Pointwise annihilators for the discrete Fourier algebra

Separate a tuple from the sum of a small coefficient ball and the space
of finite point masks. We work over the reals and do not use the product
topology on the function space, which would give the wrong dual.
Complexification gives one complex functional per coordinate. It suffices
to know that vanishing of the scalar pairing at each point implies
vanishing of the full pairing (H2). The conclusion even gives a common
finitely supported multiplier. Conversely, finite-support approximation
implies this pointwise test without using H1.

H1 isolates convexity of the single-coefficient balls. For the classical
description see Eymard, https://doi.org/10.24033/bsmf.1607.
For square-integrable inputs the cutoff construction is unconditional.
No case of the argument presupposes normalized counting measure.
-/

namespace OMA.R_mo_492172_R1_H1_R1

open MeasureTheory OMA.S_mo_492172 Set Filter Topology
open scoped Pointwise

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A convex set balanced over the reals absorbs its algebraic span. -/
lemma small_in_span {S : Set E} (h0 : 0 ∈ S) (hc : Convex ℝ S)
    (hb : ∀ x ∈ S, ∀ t : ℝ, |t| ≤ 1 → t • x ∈ S)
    (x : E) (hx : x ∈ Submodule.span ℝ S) :
    ∀ᶠ t : ℝ in 𝓝 0, t • x ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hb x hx t (by simpa [Metric.mem_ball, Real.dist_eq] using
      (le_of_lt (show dist t (0 : ℝ) < 1 from ht)))
  | zero => simp [h0]
  | add x y _ _ hx hy =>
    have ht : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0) := by
      apply Continuous.tendsto' (f := fun t : ℝ => 2 * t) (by fun_prop); norm_num
    filter_upwards [ht.eventually hx, ht.eventually hy] with t htx hty
    have h := hc htx hty (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa only [smul_smul, show (1/2 : ℝ) * (2 * t) = t by ring, smul_add] using h
  | smul c x _ hx =>
    have ht : Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 0) := by
      apply Continuous.tendsto' (f := fun t : ℝ => t * c) (by fun_prop); norm_num
    simpa only [smul_smul] using ht.eventually hx

/-- Algebraic form of the gauge separation argument in Mathlib's
Analysis.LocallyConvex.Separation.separate_convex_open_set. -/
lemma separate_on_span {S : Set E} (h0 : 0 ∈ S) (hc : Convex ℝ S)
    (hb : ∀ x ∈ S, ∀ t : ℝ, |t| ≤ 1 → t • x ∈ S) {x : E} (hx : x ∉ S) :
    ∃ L : E →ₗ[ℝ] ℝ, L x = 1 ∧ ∀ y ∈ S, L y ≤ 1 := by
  let V := Submodule.span ℝ S
  by_cases hm : x ∈ V
  · let y : V := ⟨x, hm⟩
    let U : Set V := V.subtype ⁻¹' S
    have hy : y ∉ U := hx
    have hu : (0 : V) ∈ U := h0
    have hv : Convex ℝ U := fun a ha b hb _ _ h₁ h₂ h₃ => hc ha hb h₁ h₂ h₃
    have ha : Absorbent ℝ U := by
      apply absorbent_iff_eventually_nhdsNE_zero.mpr
      intro z
      exact (small_in_span h0 hc hb z.val z.property).filter_mono nhdsWithin_le_nhds
    let f : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton y 1 (ne_of_mem_of_not_mem hu hy).symm
    have hf := exists_extension_of_le_sublinear f (gauge U)
      (fun _ he => gauge_smul_of_nonneg he.le) (gauge_add_le hv ha) ?_
    · obtain ⟨φ, hφ, hle⟩ := hf
      have he : φ y = 1 := by
        rw [← f.domain.coe_mk y (Submodule.mem_span_singleton_self _), hφ]
        exact LinearPMap.mkSpanSingleton_apply ℝ ℝ (σ := RingHom.id ℝ)
          (ne_of_mem_of_not_mem hu hy).symm 1
      obtain ⟨L, hL⟩ := LinearMap.exists_extend φ
      refine ⟨L, ?_, ?_⟩
      · change (L.comp V.subtype) y = 1
        rwa [hL]
      · intro z hz
        let w : V := ⟨z, Submodule.subset_span hz⟩
        change (L.comp V.subtype) w ≤ 1
        rw [hL]
        exact (hle w).trans (gauge_le_one_of_mem (show w ∈ U from hz))
    · rintro ⟨w, hw⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [LinearPMap.mkSpanSingleton'_apply]
      simp only [mul_one, smul_eq_mul]
      rcases le_or_gt t 0 with ht | ht
      · exact ht.trans (gauge_nonneg _)
      rw [gauge_smul_of_nonneg ht.le, smul_eq_mul, RingHom.id_apply, le_mul_iff_one_le_right ht]
      exact one_le_gauge_of_notMem (hv.starConvex hu) ha.absorbs hy
  · obtain ⟨L, hL, he⟩ := LinearMap.exists_extend_of_notMem (0 : V →ₗ[ℝ] ℝ) hm 1
    refine ⟨L, he, fun z hz => ?_⟩
    change (L.comp V.subtype) ⟨z, Submodule.subset_span hz⟩ ≤ 1
    rw [hL]
    exact zero_le_one

/-- The separator vanishes on every direction from the given set. -/
lemma separate_masks {S A : Set E} (h0 : 0 ∈ S) (hc : Convex ℝ S)
    (hb : ∀ x ∈ S, ∀ t : ℝ, |t| ≤ 1 → t • x ∈ S) {x : E}
    (hx : x ∉ S + (Submodule.span ℝ A : Set E)) :
    ∃ L : E →ₗ[ℝ] ℝ, L x = 1 ∧ (∀ y ∈ S, |L y| ≤ 1) ∧ ∀ z ∈ A, L z = 0 := by
  let U := Submodule.span ℝ A
  have hz : (0 : E) ∈ S + (U : Set E) := ⟨0, h0, 0, U.zero_mem, zero_add _⟩
  have hbal : ∀ x ∈ S + (U : Set E), ∀ t : ℝ, |t| ≤ 1 → t • x ∈ S + (U : Set E) := by
    rintro _ ⟨u, hu, v, hv, rfl⟩ t ht
    exact ⟨_, hb u hu t ht, _, U.smul_mem t hv, (smul_add ..).symm⟩
  obtain ⟨L, he, hl⟩ := separate_on_span hz (hc.add U.convex) hbal hx
  refine ⟨L, he, ?_, ?_⟩
  · intro y hy
    have hmem : y ∈ S + (U : Set E) := ⟨y, hy, 0, U.zero_mem, add_zero _⟩
    have hneg := hl _ (hbal y hmem (-1) (by norm_num))
    rw [neg_one_smul, map_neg] at hneg
    exact abs_le.mpr ⟨by linarith, hl _ hmem⟩
  · intro z h
    by_contra hn
    have hh : (2 / L z) • z ∈ S + (U : Set E) :=
      ⟨0, h0, _, U.smul_mem _ (Submodule.subset_span h), zero_add _⟩
    have := hl _ hh
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at this
    norm_num at this

variable {G : Type} [Group G] [TopologicalSpace G]
  [DiscreteTopology G] [Countable G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]

omit [BorelSpace G] in
lemma every_point {f g : G → ℂ} (he : f =ᵐ[μ] g) (x : G) : f x = g x :=
  ae_iff_of_countable.mp he x ((isOpen_discrete _).measure_pos μ (singleton_nonempty x)).ne'


/-- One delta vector realizes every square-integrable function, with a
constant depending only on the normalization of Haar measure. -/
lemma square_control [IsTopologicalGroup G] (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : G → ℂ, MemLp u 2 μ →
      ∃ ξ η : Lp ℂ 2 μ, u = coefficient μ ξ η ∧
        ‖ξ‖ * ‖η‖ ≤ C * (eLpNorm u 2 μ).toReal := by
  classical
  let a := μ.real {(1 : G)}
  have hm : a ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨((isOpen_discrete _).measure_pos μ (singleton_nonempty (1 : G))).ne',
      (isCompact_singleton.measure_lt_top).ne⟩
  let v : G → ℂ := fun x => if x = 1 then ((a⁻¹ : ℝ) : ℂ) else 0
  have hv : MemLp v 2 μ := (continuous_of_discreteTopology (f := v)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := (1 : G))) (by
      intro x hx
      by_contra h
      exact hx (if_neg (by simpa using h))))
  refine ⟨‖hv.toLp v‖ + 1, by positivity, fun u hu =>
    ⟨hv.toLp v, hu.star.toLp _, ?_, ?_⟩⟩
  · funext g
    have hm' : μ.real {g} = a := by
      have he : (fun h => g * h) ⁻¹' ({g} : Set G) = {1} := by
        ext x
        simp
      have hs := measure_preimage_mul μ g {g}
      rw [he] at hs
      exact congrArg ENNReal.toReal hs.symm
    have hi : (fun x => hv.toLp v (g⁻¹ * x) * star (hu.star.toLp _ x)) =
        ({g} : Set G).indicator (fun x => (a⁻¹ : ℝ) • u x) := by
      funext x
      rw [every_point hv.coeFn_toLp, every_point hu.star.coeFn_toLp]
      by_cases h : x = g
      · subst x; simp [v]
      · simp [v, inv_mul_eq_one, h, Ne.symm h]
    unfold coefficient
    rw [hi, integral_indicator (measurableSet_singleton _), integral_singleton, hm',
      smul_inv_smul₀ hm]
  · rw [Lp.norm_toLp (star u), eLpNorm_star]
    gcongr
    linarith

lemma finite_coefficient [IsTopologicalGroup G] (u : G → ℂ) (hu : (Function.support u).Finite) :
    InFourierAlgebra μ u := by
  have h : MemLp u 2 μ := continuous_of_discreteTopology.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hu.isCompact (Subset.refl _))
  obtain ⟨_, _, hb⟩ := square_control μ
  obtain ⟨ξ, η, he, _⟩ := hb u h
  exact ⟨ξ, η, he⟩

/-- A common finite cutoff works for every square-integrable tuple. -/
lemma square_approx [IsTopologicalGroup G] {n : ℕ} (f : Fin n → G → ℂ)
    (hf : ∀ i, MemLp (f i) 2 μ) (ε : ℝ) (he : 0 < ε) :
    ∃ u : G → ℂ, (Function.support u).Finite ∧
      ∀ i, FourierNormLt μ (fun x => u x * f i x - f i x) ε := by
  classical
  obtain ⟨C, hc, hb⟩ := square_control μ
  let δ := ε / (2 * C)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C * δ < ε := by unfold δ; field_simp; linarith
  have ha (i : Fin n) := (hf i).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr hd)
  choose g hg herr _hcont hmem using ha
  let S := ⋃ i, Function.support (g i)
  have hs : S.Finite := Set.finite_iUnion fun i =>
    (hg i).finite_of_discrete.subset (subset_tsupport _)
  let u : G → ℂ := fun x => if x ∈ S then 1 else 0
  refine ⟨u, hs.subset (fun x hx => by by_contra h; exact hx (if_neg h)), ?_⟩
  intro i
  let w := fun x => u x * f i x - f i x
  have hp (x : G) : ‖w x‖ ≤ ‖(f i - g i) x‖ := by
    by_cases hx : x ∈ S
    · simp [w, u, hx]
    · have h0 : g i x = 0 := by
        by_contra h
        exact hx (mem_iUnion.mpr ⟨i, h⟩)
      simp [w, u, hx, h0]
  have hw : MemLp w 2 μ := ((hf i).sub (hmem i)).of_le
    (continuous_of_discreteTopology.aestronglyMeasurable) (Eventually.of_forall hp)
  obtain ⟨ξ, η, heq, hnorm⟩ := hb w hw
  have hbd := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((eLpNorm_mono hp).trans (herr i))
  rw [ENNReal.toReal_ofReal hd.le] at hbd
  exact ⟨ξ, η, heq, (hnorm.trans (mul_le_mul_of_nonneg_left hbd hc.le)).trans_lt hδ⟩

omit [BorelSpace G] in
lemma scale_error {v : G → ℂ} {a b : ℝ} (h : FourierNormLt μ v a)
    (z : ℂ) (_ha : 0 < a) (hb : 0 < b) (hz : ‖z‖ * a ≤ b) :
    FourierNormLt μ (z • v) b := by
  obtain ⟨ξ, η, rfl, hlt⟩ := h
  refine ⟨z • ξ, η, ?_, ?_⟩
  · funext x
    simp only [Pi.smul_apply, coefficient, ← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [funext (every_point (Lp.coeFn_smul z ξ)), Pi.smul_apply, smul_mul_assoc]
  · rw [norm_smul, mul_assoc]
    by_cases h0 : z = 0
    · simpa [h0] using hb
    exact (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr h0)).trans_le hz

omit [BorelSpace G] [DiscreteTopology G] [Countable G] in
lemma zero_error {ε : ℝ} (he : 0 < ε) : FourierNormLt μ (0 : G → ℂ) ε := by
  refine ⟨0, 0, ?_, by simpa⟩
  funext x
  unfold coefficient
  simp

omit [TopologicalSpace G] [DiscreteTopology G] [Countable G]
  [MeasurableSpace G] [BorelSpace G] [Group G] in
lemma mask_span {n : ℕ} (f : Fin n → G → ℂ) (v : Fin n → G → ℂ)
    (hv : v ∈ Submodule.span ℝ {w | ∃ (x : G) (z : ℂ),
      w = z • (fun i => ({x} : Set G).indicator (f i))}) :
    ∃ u : G → ℂ, (Function.support u).Finite ∧ v = fun i x => u x * f i x := by
  classical
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, z, rfl⟩ := hw
    refine ⟨fun y => if y = x then z else 0, (finite_singleton x).subset ?_, ?_⟩
    · intro y hy
      by_contra h
      exact hy (if_neg (by simpa using h))
    · funext i y
      by_cases he : y = x <;> simp [he]
  | zero => exact ⟨0, by simp, by ext; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨u + v, (hu.union hv).subset (Function.support_add _ _),
      by funext i y; simp [add_mul]⟩
  | smul t x _ hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨t • u, hu.subset ?_, ?_⟩
    · intro y hy
      exact fun h => hy (by rw [Pi.smul_apply, h, smul_zero])
    · funext i y
      simp [mul_assoc]

/-- The convexity input from the single-coefficient description of the
Fourier algebra. This concerns only sums of coefficients, with no multipliers. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
    [Countable G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure →
    ∀ ε : ℝ, 0 < ε → Convex ℝ {v | FourierNormLt μ v ε}

/-- Pointwise annihilator test. Each algebraic functional is only required
to be bounded on the coefficient unit ball. At least one coordinate must
lie outside L². The single-point conditions are scalar equations. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
    [Countable G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure →
    ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      (∃ i, ¬ MemLp (f i) 2 μ) →
      ∀ T : Fin n → (G → ℂ) →ₗ[ℂ] ℂ,
        (∀ i (ξ η : Lp ℂ 2 μ), ‖ξ‖ * ‖η‖ < 1 → ‖T i (coefficient μ ξ η)‖ ≤ 2) →
        (∀ x : G, ∑ i, f i x * T i (({x} : Set G).indicator 1) = 0) →
        ∑ i, T i (f i) = 0

omit [BorelSpace G] in
theorem finite_approx
    (conv : ∀ ε : ℝ, 0 < ε → Convex ℝ {v | FourierNormLt μ v ε})
    (test : ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      ∀ L : (Fin n → G → ℂ) →ₗ[ℂ] ℂ,
        (∀ v, (∀ i, FourierNormLt μ (v i) 1) → ‖L v‖ ≤ 2) →
        (∀ x : G, L (fun i => ({x} : Set G).indicator (f i)) = 0) → L f = 0) :
    ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      ∀ ε : ℝ, 0 < ε → ∃ u : G → ℂ, (Function.support u).Finite ∧
        ∀ i, FourierNormLt μ (fun x => u x * f i x - f i x) ε := by
  intro n f hf ε he
  let S : Set (Fin n → G → ℂ) := {v | ∀ i, FourierNormLt μ (v i) ε}
  let A : Set (Fin n → G → ℂ) :=
    {w | ∃ (x : G) (z : ℂ), w = z • (fun i => ({x} : Set G).indicator (f i))}
  have hz : (0 : Fin n → G → ℂ) ∈ S := fun _ => zero_error he
  have hc : Convex ℝ S := by
    intro u hu v hv a b ha hb hab i
    exact conv ε he (hu i) (hv i) ha hb hab
  have hb : ∀ x ∈ S, ∀ t : ℝ, |t| ≤ 1 → t • x ∈ S := by
    intro x hx t ht i
    have hs := scale_error (hx i) (t : ℂ) he he (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left he.le ht)
    simpa using hs
  by_cases h : f ∈ S + (Submodule.span ℝ A : Set (Fin n → G → ℂ))
  · obtain ⟨e, he', v, hv, hsum⟩ := h
    obtain ⟨u, hu, heq⟩ := mask_span f v hv
    refine ⟨u, hu, fun i => ?_⟩
    have hneg := hb e he' (-1) (by norm_num)
    rw [neg_one_smul] at hneg
    have hi : (fun x => u x * f i x - f i x) = (-e) i := by
      change (fun j x => u x * f j x) i - f i = (-e) i
      rw [← heq, ← hsum]
      change v i - (e i + v i) = -e i
      abel
    rw [hi]
    exact hneg i
  · obtain ⟨L, hLf, hL, hA⟩ := separate_masks hz hc hb h
    let F : (Fin n → G → ℂ) →ₗ[ℂ] ℂ := Module.Dual.extendRCLike L
    have re (v) : (F v).re = L v := Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) L v
    have im (v) : (F v).im = -L (Complex.I • v) := Module.Dual.im_extendRCLike_apply (𝕜 := ℂ) L v
    have bound (v) (hv : ∀ i, FourierNormLt μ (v i) 1) :
        ‖((ε : ℂ) • F) v‖ ≤ 2 := by
      rw [LinearMap.smul_apply, ← map_smul]
      let w := (ε : ℂ) • v
      have hw : w ∈ S := fun i => scale_error (hv i) _ zero_lt_one he
        (by simp [Complex.norm_real, abs_of_pos he])
      have hw' : Complex.I • w ∈ S := fun i =>
        scale_error (hw i) _ he he (by simp)
      change ‖F w‖ ≤ 2
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [re, im, abs_neg]
      linarith [hL w hw, hL _ hw']
    have hmask (x : G) : ((ε : ℂ) • F) (fun i => ({x} : Set G).indicator (f i)) = 0 := by
      let w := fun i => ({x} : Set G).indicator (f i)
      have h1 : w ∈ A := ⟨x, 1, (one_smul _ w).symm⟩
      have h2 : Complex.I • w ∈ A := ⟨x, Complex.I, rfl⟩
      have hw : F w = 0 := Complex.ext (by rw [re, hA _ h1]; rfl)
        (by rw [im, hA _ h2, neg_zero]; rfl)
      exact (show (ε : ℂ) • F w = 0 by rw [hw, smul_zero])
    have heq := test n f hf _ bound hmask
    rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at heq
    have he0 := heq.resolve_left (by exact_mod_cast he.ne')
    have := re f
    rw [he0, hLf] at this
    norm_num at this

omit [BorelSpace G] in
/-- The annihilator condition is necessary for finite-support approximation.
This direction uses no convexity assumption. -/
theorem test_of_finite {n : ℕ} (f : Fin n → G → ℂ) (approx :
      ∀ ε : ℝ, 0 < ε → ∃ u : G → ℂ, (Function.support u).Finite ∧
        ∀ i, FourierNormLt μ (fun x => u x * f i x - f i x) ε) :
      ∀ L : (Fin n → G → ℂ) →ₗ[ℂ] ℂ,
        (∀ v, (∀ i, FourierNormLt μ (v i) 1) → ‖L v‖ ≤ 2) →
        (∀ x : G, L (fun i => ({x} : Set G).indicator (f i)) = 0) → L f = 0 := by
  classical
  intro L hL hx
  by_contra hn
  let δ : ℝ := ‖L f‖ / 3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨u, hu, hsmall⟩ := approx δ hd
  let v := fun i x => u x * f i x
  have hsum : v = ∑ g ∈ hu.toFinset, u g • (fun i => ({g} : Set G).indicator (f i)) := by
    funext i x
    simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator, Set.mem_singleton_iff, smul_eq_mul]
    by_cases h : u x = 0
    · simp [v, mul_ite, h]
    · have hm : x ∈ hu.toFinset := hu.mem_toFinset.mpr h
      simp [v, mul_ite, hm]
  have hv : L v = 0 := by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun g _ => by rw [map_smul, hx, smul_zero]
  have hs := hL ((δ : ℂ)⁻¹ • (v - f)) (fun i =>
    scale_error (hsmall i) _ hd zero_lt_one (by simp [abs_of_pos hd, hd.ne']))
  rw [map_smul, map_sub, hv, zero_sub, norm_smul, norm_neg, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at hs
  have h := (inv_mul_le_iff₀ hd).mp hs
  unfold δ at h
  linarith [norm_pos_iff.mpr hn]


/-- The coordinates of the tuple functional supply the individual tests.
The all-square-integrable case contributes no obstruction. -/
theorem tuple_test [IsTopologicalGroup G] (test : ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      (∃ i, ¬ MemLp (f i) 2 μ) →
      ∀ T : Fin n → (G → ℂ) →ₗ[ℂ] ℂ,
        (∀ i (ξ η : Lp ℂ 2 μ), ‖ξ‖ * ‖η‖ < 1 → ‖T i (coefficient μ ξ η)‖ ≤ 2) →
        (∀ x : G, ∑ i, f i x * T i (({x} : Set G).indicator 1) = 0) →
        ∑ i, T i (f i) = 0) :
    ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      ∀ L : (Fin n → G → ℂ) →ₗ[ℂ] ℂ,
        (∀ v, (∀ i, FourierNormLt μ (v i) 1) → ‖L v‖ ≤ 2) →
        (∀ x : G, L (fun i => ({x} : Set G).indicator (f i)) = 0) → L f = 0 := by
  classical
  intro n f hf L hL hmask
  by_cases hl : ∀ i, MemLp (f i) 2 μ
  · exact test_of_finite f (square_approx f hl) L hL hmask
  push Not at hl
  let T (i : Fin n) : (G → ℂ) →ₗ[ℂ] ℂ := L.comp (LinearMap.single ℂ (fun _ : Fin n => G → ℂ) i)
  have sum (v : Fin n → G → ℂ) : ∑ i, T i (v i) = L v := by
    change ∑ i, L (Pi.single i (v i)) = L v
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hT (i : Fin n) (ξ η : Lp ℂ 2 μ) (hp : ‖ξ‖ * ‖η‖ < 1) :
      ‖T i (coefficient μ ξ η)‖ ≤ 2 := by
    apply hL (Pi.single i (coefficient μ ξ η))
    intro j
    by_cases he : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact ⟨ξ, η, rfl, hp⟩
    · rw [Pi.single_eq_of_ne he]
      exact zero_error zero_lt_one
  have hpt (x : G) : ∑ i, f i x * T i (({x} : Set G).indicator 1) = 0 := by
    have he (i : Fin n) : ({x} : Set G).indicator (f i) =
        f i x • (({x} : Set G).indicator (1 : G → ℂ)) := by
      funext y
      by_cases h : y = x <;> simp [h]
    have hh := sum (fun i => ({x} : Set G).indicator (f i))
    rw [hmask] at hh
    simpa only [he, map_smul, smul_eq_mul] using hh
  rw [← sum f]
  exact test n f hf hl T hT hpt

omit [BorelSpace G] in
/-- The separate point tests are necessary for the finite-support form. -/
theorem point_test_of_finite (approx : ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      ∀ ε : ℝ, 0 < ε → ∃ u : G → ℂ, (Function.support u).Finite ∧
        ∀ i, FourierNormLt μ (fun x => u x * f i x - f i x) ε) :
    ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      (∃ i, ¬ MemLp (f i) 2 μ) →
      ∀ T : Fin n → (G → ℂ) →ₗ[ℂ] ℂ,
        (∀ i (ξ η : Lp ℂ 2 μ), ‖ξ‖ * ‖η‖ < 1 → ‖T i (coefficient μ ξ η)‖ ≤ 2) →
        (∀ x : G, ∑ i, f i x * T i (({x} : Set G).indicator 1) = 0) →
        ∑ i, T i (f i) = 0 := by
  classical
  intro n f hf _ T hT hx
  let L : (Fin n → G → ℂ) →ₗ[ℂ] ℂ := ∑ i, (T i).comp (LinearMap.proj i)
  have hsum (v : Fin n → G → ℂ) : L v = ∑ i, T i (v i) := by
    simp [L, LinearMap.sum_apply]
  let a : ℂ := ((n : ℂ) + 1)⁻¹
  have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hb (v : Fin n → G → ℂ) (hv : ∀ i, FourierNormLt μ (v i) 1) :
      ‖(a • L) v‖ ≤ 2 := by
    rw [LinearMap.smul_apply, norm_smul, hsum]
    have ha : ‖a‖ = ((n : ℝ) + 1)⁻¹ := by
      unfold a
      rw [norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [ha, inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    have ht : ∑ i, ‖T i (v i)‖ ≤ ∑ _i : Fin n, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨ξ, η, he, hlt⟩ := hv i
      rw [he]
      exact hT i ξ η hlt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    linarith
  have hpt (x : G) : (a • L) (fun i => ({x} : Set G).indicator (f i)) = 0 := by
    have he (i : Fin n) : ({x} : Set G).indicator (f i) =
        f i x • (({x} : Set G).indicator (1 : G → ℂ)) := by
      funext y
      by_cases h : y = x <;> simp [h]
    rw [LinearMap.smul_apply, hsum]
    simp only [he, map_smul, smul_eq_mul, hx, mul_zero]
  have hh := test_of_finite f (approx n f hf) _ hb hpt
  rw [LinearMap.smul_apply, smul_eq_mul, hsum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hne)

theorem main : H1 → H2 → OMA.R_mo_492172_R1.H1 := by
  intro conv test G _ _ _ _ _ _ _ μ hμ n f hf ε he
  obtain ⟨u, hu, h⟩ := finite_approx (conv G μ hμ) (tuple_test (test G μ hμ)) n f hf ε he
  exact ⟨u, finite_coefficient u hu, h⟩

end OMA.R_mo_492172_R1_H1_R1
