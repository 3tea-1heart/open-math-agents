import OMAReductions.R_wp_grand_riemann_hypothesis_R2
import Mathlib

-- Reduction wp-grand-riemann-hypothesis.R2.H2.R1 of step wp-grand-riemann-hypothesis.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_grand_riemann_hypothesis_R2_H2_R1

open Filter Set Topology
open scoped ENNReal NNReal

-- The radii m/(m+1) exhaust the unit disk. The bound can depend on m.
private lemma analytic_sum_of_bounds (a : ℕ → ℂ)
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ, ‖a j‖ * ((m:ℝ)/(m+1))^j ≤ C)
    {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (FormalMultilinearSeries.ofScalars ℂ a).sum w := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
  let r : ℝ≥0 := ⟨(m:ℝ)/(m+1), by positivity⟩
  have hlt : ‖w‖ < (r:ℝ) := by
    have hm' : (r:ℝ) = 1 - 1 / ((m:ℝ)+1) := by
      change (m:ℝ)/(m+1) = _
      field_simp
      ring
    linarith
  obtain ⟨C,hC⟩ := hb m
  have hrad : (r:ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ C
    intro j
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef,FormalMultilinearSeries.coeff_ofScalars]
    exact hC j
  apply FormalMultilinearSeries.analyticOnNhd
  rw [Metric.mem_eball,edist_zero_right,enorm_eq_nnnorm]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hlt)) hrad

private lemma taylor_extend {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ,
      ‖iteratedDeriv j G 0 / (j.factorial : ℂ)‖ * ((m:ℝ)/(m+1))^j ≤ C) :
    ∃ A : ℂ → ℂ, (∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ A w) ∧
      ∀ᶠ w : ℂ in 𝓝 0, G w = A w := by
  let a := fun j : ℕ => iteratedDeriv j G 0 / (j.factorial : ℂ)
  refine ⟨(FormalMultilinearSeries.ofScalars ℂ a).sum,fun w hw =>
    analytic_sum_of_bounds a hb hw,?_⟩
  obtain ⟨r,hr⟩ := hG.hasFPowerSeriesAt
  filter_upwards [Metric.eball_mem_nhds (0:ℂ) hr.r_pos] with w hw
  simpa only [zero_add] using hr.sum hw

-- Holomorphic convergence on a neighborhood of the center suffices here.
-- The finite place sets can be chosen separately for each coefficient.
private lemma derivative_limit {ι : Type} {U : Set ℂ} {P : Finset ι → ℂ → ℂ}
    {G : ℂ → ℂ} (hU : IsOpen U) (hP : ∀ T, DifferentiableOn ℂ (P T) U)
    (hG : TendstoLocallyUniformlyOn P G atTop U) (j : ℕ) :
    (∀ T, DifferentiableOn ℂ (iteratedDeriv j (P T)) U) ∧
      TendstoLocallyUniformlyOn (fun T => iteratedDeriv j (P T)) (iteratedDeriv j G) atTop U := by
  induction j with
  | zero => simpa using And.intro hP hG
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨fun T => (ih.1 T).deriv hU,ih.2.deriv (Eventually.of_forall ih.1) hU⟩

private lemma coefficient_bound {ι : Type} {U : Set ℂ} {P : Finset ι → ℂ → ℂ}
    {G : ℂ → ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hP : ∀ T, DifferentiableOn ℂ (P T) U) (hG : TendstoLocallyUniformlyOn P G atTop U)
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ, ∀ A : Finset ι, ∃ T : Finset ι, A ⊆ T ∧
      ‖iteratedDeriv j (P T) 0 / (j.factorial : ℂ)‖ * ((m:ℝ)/(m+1))^j ≤ C) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ,
      ‖iteratedDeriv j G 0 / (j.factorial : ℂ)‖ * ((m:ℝ)/(m+1))^j ≤ C := by
  intro m
  obtain ⟨C,hC⟩ := hb m
  refine ⟨C,fun j => ?_⟩
  have ht := (derivative_limit hU hP hG j).2.tendsto_at h0
  exact le_of_tendsto_of_frequently
    ((ht.div_const (j.factorial : ℂ)).norm.mul_const (((m:ℝ)/(m+1))^j))
    (frequently_atTop.mpr (hC j))

-- Work with the Euler denominators. Only their central values have to be
-- nonzero to start the argument.
private lemma product_germ {ι : Type} (D : ι → ℂ → ℂ) (b : ι → ℝ)
    (hD : ∀ i, Differentiable ℂ (D i)) (h2 : ∀ i, D i 2 ≠ 0)
    (hb : Summable b) (hbound : ∀ i, ∀ z : ℂ, 7/4 < z.re → ‖D i z - 1‖ ≤ b i) :
    HasProdLocallyUniformlyOn D (fun z => ∏' i, D i z) {z : ℂ | 7/4 < z.re} ∧
    (∏' i, D i 2) ≠ 0 := by
  have ho : IsOpen {z : ℂ | 7/4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  constructor
  · have h := Summable.hasProdLocallyUniformlyOn_one_add
      (f:=fun i z => D i z - 1) ho hb (Eventually.of_forall hbound)
      (fun i => ((hD i).continuous.sub continuous_const).continuousOn)
    simpa only [add_sub_cancel] using h
  · have hs : Summable fun i => ‖D i 2 - 1‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbound i 2 (by norm_num)) hb
    have hn : ∀ i, 1 + (D i 2 - 1) ≠ 0 := by simpa only [add_sub_cancel] using h2
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hn hs

private lemma chart {ι : Type} {D : ι → ℂ → ℂ}
    (hD : ∀ i, Differentiable ℂ (D i))
    (hprod : HasProdLocallyUniformlyOn D (fun z => ∏' i, D i z) {z : ℂ | 7/4 < z.re})
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ, ∀ A : Finset ι, ∃ T : Finset ι, A ⊆ T ∧
      ‖iteratedDeriv j (fun w : ℂ => ∏ i ∈ T, D i ((2+w)/(1-w))) 0 / (j.factorial : ℂ)‖ *
          ((m:ℝ)/(m+1))^j ≤ C) :
    ∃ A : ℂ → ℂ, (∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ A w) ∧
      ∀ᶠ w : ℂ in 𝓝 0, (∏' i, D i ((2+w)/(1-w))) = A w := by
  let u := fun w : ℂ => (2+w)/(1-w)
  let V := {z : ℂ | 7/4 < z.re}
  have hu : AnalyticAt ℂ u 0 :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (by simp)
  have hv : V ∈ 𝓝 (u 0) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [u])
  have hv' : ∀ᶠ w in 𝓝 (0:ℂ), u w ∈ V := hu.continuousAt.preimage_mem_nhds hv
  have hn : ∀ᶠ w in 𝓝 (0:ℂ), 1-w ≠ 0 :=
    (show ContinuousAt (fun w : ℂ => 1-w) 0 by fun_prop).eventually_ne (by simp)
  have he := hv'.and hn
  obtain ⟨U,hs,hU,h0⟩ := mem_nhds_iff.mp he
  have hdu : DifferentiableOn ℂ u U := by
    intro w hw
    have ha : AnalyticAt ℂ u w :=
      (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (hs hw).2
    exact ha.differentiableAt.differentiableWithinAt
  have hmap : MapsTo u U V := fun _ hw => (hs hw).1
  have hp : ∀ T : Finset ι, DifferentiableOn ℂ (fun w => ∏ i ∈ T, D i (u w)) U :=
    fun _ => DifferentiableOn.fun_finsetProd fun i _ =>
      (hD i).differentiableOn.comp hdu hmap
  have hlim := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod).comp
    u hmap hdu.continuousOn
  have ha := (hlim.differentiableOn (Eventually.of_forall hp) hU).analyticOnNhd hU 0 h0
  exact taylor_extend ha (coefficient_bound hU h0 hp hlim hb)

private lemma right_ne {s : ℂ} (hs : 1/2 < s.re) : s + 1 ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at he
  linarith

private lemma disk_lt {s : ℂ} (hs : 1/2 < s.re) :
    ‖(s-2)/(s+1)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (right_ne hs))]
  have h : ‖s-2‖^2 < ‖s+1‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    linarith
  nlinarith [norm_nonneg (s-2), norm_nonneg (s+1)]

private lemma inverse_map {s : ℂ} (hs : 1/2 < s.re) :
    (2+(s-2)/(s+1))/(1-(s-2)/(s+1)) = s := by
  have h := right_ne hs
  have h' : 1 - (s-2)/(s+1) ≠ 0 := by
    intro he
    have h0 := disk_lt hs
    rw [← sub_eq_zero.mp he,norm_one] at h0
    exact lt_irrefl _ h0
  apply (div_eq_iff h').mpr
  field_simp
  ring

-- Exponentiate the real coordinate to carry the punctured plane onto the
-- punctured half-plane. The exceptional set may contain the center itself.
private lemma half_connected (E : Finset ℂ) :
    IsPreconnected ({z : ℂ | 1/2 < z.re} ∩ (↑E : Set ℂ)ᶜ) := by
  let g : ℂ → ℂ := fun z => ⟨1/2 + Real.exp z.re,z.im⟩
  have hi : Function.Injective g := by
    intro z w h
    have hr := congrArg Complex.re h
    have him := congrArg Complex.im h
    dsimp only [g] at hr him
    exact Complex.ext (Real.exp_injective (add_left_cancel hr)) him
  have hf : (g ⁻¹' (↑E : Set ℂ)).Finite := E.finite_toSet.preimage hi.injOn
  have hc := hf.countable.isPathConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num)
  have hcont : Continuous g := by
    simp only [g,Complex.mk_eq_add_mul_I]
    fun_prop
  have he : g '' (g ⁻¹' (↑E : Set ℂ))ᶜ =
      {z : ℂ | 1/2 < z.re} ∩ (↑E : Set ℂ)ᶜ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨lt_add_of_pos_right _ (Real.exp_pos _),hw⟩
    · rintro ⟨h,hz⟩
      change 1/2 < z.re at h
      let w : ℂ := ⟨Real.log (z.re-1/2),z.im⟩
      have hw : g w = z := by
        apply Complex.ext
        · dsimp only [g,w]
          rw [Real.exp_log (by linarith)]
          ring
        · rfl
      refine ⟨w,?_,hw⟩
      change g w ∉ (↑E : Set ℂ)
      rw [hw]
      exact hz
  rw [← he]
  exact hc.isConnected.isPreconnected.image g hcont.continuousOn

private lemma nonvanishing {F M : ℂ → ℂ} {E : Finset ℂ}
    (hF : DifferentiableOn ℂ F (↑E)ᶜ)
    (hM : ∀ z : ℂ, 1/2 < z.re → AnalyticAt ℂ M z)
    (heq : ∀ᶠ z : ℂ in 𝓝 2, F z * M z = 1)
    {s : ℂ} (hs : 1/2 < s.re) (hE : s ∉ E) : F s ≠ 0 := by
  let U := {z : ℂ | 1/2 < z.re} ∩ (↑E : Set ℂ)ᶜ
  have hFa := hF.analyticOnNhd E.finite_toSet.isClosed.isOpen_compl
  have hFM : AnalyticOnNhd ℂ (fun z => F z * M z) U :=
    fun z hz => (hFa z hz.2).mul (hM z hz.1)
  have hgt : ∀ᶠ z : ℂ in 𝓝 2, 1/2 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).eventually_mem (by simp; norm_num)
  let V := {z : ℂ | 1/2 < z.re ∧ ∀ᶠ w : ℂ in 𝓝 z, F w * M w = 1}
  have hV : V ∈ 𝓝 (2:ℂ) := hgt.and heq.eventually_nhds
  obtain ⟨z,hz,hzE⟩ := (infinite_of_mem_nhds _ hV).exists_notMem_finite E.finite_toSet
  have h0 : z ∈ U := ⟨hz.1,hzE⟩
  have h1 : F s * M s = 1 :=
    hFM.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (half_connected E) h0 hz.2 (show s ∈ U from ⟨hs,hE⟩)
  intro h
  rw [h,zero_mul] at h1
  exact zero_ne_one h1

private lemma finite_criterion {ι : Type} (D : ι → ℂ → ℂ) (b : ι → ℝ)
    (hD : ∀ i, Differentiable ℂ (D i)) (h2 : ∀ i, D i 2 ≠ 0)
    (hb : Summable b) (hbound : ∀ i, ∀ z : ℂ, 7/4 < z.re → ‖D i z - 1‖ ≤ b i)
    (ht : ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ, ∀ B : Finset ι, ∃ T : Finset ι, B ⊆ T ∧
      ‖iteratedDeriv j (fun w : ℂ => ∏ i ∈ T, D i ((2+w)/(1-w))) 0 / (j.factorial : ℂ)‖ *
          ((m:ℝ)/(m+1))^j ≤ C)
    {F : ℂ → ℂ} {E : Finset ℂ} (hF : DifferentiableOn ℂ F (↑E)ᶜ)
    (hL : ∀ z : ℂ, 1 < z.re → F z = ∏' i, (D i z)⁻¹)
    (s : ℂ) (hE : s ∉ E) (hs : 1/2 ≤ s.re) (hzero : F s = 0) : s.re = 1/2 := by
  rcases hs.eq_or_lt with he|hs
  · exact he.symm
  obtain ⟨hprod,hn⟩ := product_germ D b hD h2 hb hbound
  obtain ⟨A,hA,hagree⟩ := chart hD hprod ht
  let v := fun z : ℂ => (z-2)/(z+1)
  have hv : ∀ z : ℂ, 1/2 < z.re → AnalyticAt ℂ v z :=
    fun z hz => (analyticAt_id.sub analyticAt_const).div
      (analyticAt_id.add analyticAt_const) (right_ne hz)
  have hM : ∀ z : ℂ, 1/2 < z.re → AnalyticAt ℂ (A ∘ v) z :=
    fun z hz => (hA (v z) (disk_lt hz)).comp (hv z hz)
  have hv2 : Tendsto v (𝓝 2) (𝓝 0) := by
    have h := (hv 2 (by norm_num)).continuousAt.tendsto
    simpa [v] using h
  have hgt : ∀ᶠ z : ℂ in 𝓝 2, 7/4 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).eventually_mem (by norm_num)
  have hne : (A ∘ v) 2 ≠ 0 := by
    have ha := hagree.self_of_nhds
    simp only [add_zero, sub_zero, div_one] at ha
    simpa [Function.comp_apply,v,← ha] using hn
  have hi : ∀ᶠ z : ℂ in 𝓝 2, F z * (A ∘ v) z = 1 := by
    filter_upwards [hv2.eventually hagree,hgt,
      (hM 2 (by norm_num)).continuousAt.eventually_ne hne] with z he hz hn'
    have hz' : 1/2 < z.re := by linarith
    dsimp only [v] at he
    rw [inverse_map hz'] at he
    have hp : HasProd (fun i => D i z) ((A ∘ v) z) := by
      rw [Function.comp_apply,← he]
      exact hprod.hasProd hz
    rw [hL z (by linarith), (hp.inv₀ hn').tprod_eq, inv_mul_cancel₀ hn']
  exact (nonvanishing hF hM hi hs hE hzero).elim

open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

private lemma norm_two (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  omega

-- A product of distinct prime ideals of norm m divides the ideal (m).
-- Taking norms bounds the entire fiber without asymptotic estimates.
private lemma place_count (m : ℕ) (hm : 1 < m) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, Ideal.absNorm v.asIdeal = m) :
    T.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hd : (∏ v ∈ T, v.asIdeal) ∣ Ideal.span ({(m : 𝓞 K)} : Set (𝓞 K)) := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hne
      exact Ideal.isCoprime_of_isMaximal (fun h => hne (HeightOneSpectrum.ext h))
    · intro v hv
      rw [Ideal.dvd_iff_le,← hT v hv]
      exact Ideal.span_singleton_absNorm_le _
  have hd' := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  rw [Ideal.absNorm_span_natCast,map_prod,
    Finset.prod_congr rfl hT,Finset.prod_const] at hd'
  exact (pow_le_pow_iff_right₀ hm).mp (Nat.le_of_dvd (by positivity) hd')

private lemma norm_sum (K : Type) [Field K] [NumberField K] :
    Summable fun v : HeightOneSpectrum (𝓞 K) => 1 / (Ideal.absNorm v.asIdeal : ℝ)^2 := by
  classical
  let q := fun v : HeightOneSpectrum (𝓞 K) => Ideal.absNorm v.asIdeal
  let d := Module.finrank ℤ (𝓞 K)
  let f := fun m : ℕ => 1 / (m : ℝ)^2
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  have hpos : ∀ m, 0 ≤ f m := fun _ => by dsimp [f]; positivity
  apply summable_of_sum_le (c:=(d:ℝ)*(∑' m, f m)) (fun v => hpos (q v))
  intro T
  change ∑ v ∈ T, f (q v) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g:=q) (t:=T.image q)
    (fun v hv => Finset.mem_image_of_mem q hv)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum (T.image q) (fun m _ => hpos m)) (Nat.cast_nonneg d))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hm
  have hT := place_count (q v) (norm_two v) (T.filter (fun i => q i = q v))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_congr (g:=fun _ => f (q v)) rfl
    (fun _ hi => congrArg f (Finset.mem_filter.mp hi).2), Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (hpos _)

-- The bound on the finite averages passes to a bound on each eigenvalue
-- by taking a supremum. No maximum is assumed to be attained.
private lemma eigen_bound {n : ℕ} (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ)
    (hc : IsUnitaryCuspForm φ ω) (v : HeightOneSpectrum (𝓞 K)) (a : ℕ → ℂ)
    (he : IsSphericalHeckeEigenformAt φ v a) (k : ℕ) (hk : k ≤ n)
    (T : Finset (GLA K n)) (hT : IsHeckeCosetReps v k T) :
    ‖a k‖ ≤ (T.card : ℝ) := by
  obtain ⟨g₀,hg₀⟩ := hc.1
  obtain ⟨B,hB⟩ := hc.2.2.1
  let M := ⨆ g, ‖φ g‖
  have hb : BddAbove (Set.range (fun g => ‖φ g‖)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨g,rfl⟩
    exact hB g
  have hm : ∀ g, ‖φ g‖ ≤ M := le_ciSup hb
  have hpos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hg₀) (hm g₀)
  by_cases h : a k = 0
  · simp [h]
  have ha := norm_pos_iff.mpr h
  have hM : M ≤ (T.card : ℝ) * M / ‖a k‖ := by
    apply ciSup_le
    intro g
    rw [le_div_iff₀' ha, ← norm_mul, ← he.2 k hk T hT g]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=T) (f:=fun r => ‖φ (g*r)‖) (g:=fun _ => M) (fun r _ => hm (g*r)))
  exact (mul_le_mul_iff_left₀ hpos).mp ((le_div_iff₀' ha).mp hM)

private lemma eigen_zero {n : ℕ} (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ)
    (hc : IsUnitaryCuspForm φ ω) (v : HeightOneSpectrum (𝓞 K)) (a : ℕ → ℂ)
    (he : IsSphericalHeckeEigenformAt φ v a)
    (hT : IsHeckeCosetReps v 0 ({1} : Finset (GLA K n))) : a 0 = 1 := by
  obtain ⟨g,hg⟩ := hc.1
  apply mul_right_cancel₀ hg
  rw [← he.2 0 (Nat.zero_le _) _ hT]
  simp

private lemma entire_denominator (n q : ℕ) (hq : 0 < q) (a : ℕ → ℂ) :
    Differentiable ℂ (fun z => (localFactor n q a z)⁻¹) := by
  simp only [localFactor,inv_inv]
  apply Differentiable.fun_sum
  intro k _
  apply Differentiable.const_mul
  intro z
  exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hq.ne'))

-- The affine shift to the right pays for the crude Hecke bound q^(n²).
-- The other gain q^(-n) absorbs the number of nonconstant terms.
private lemma term_bound (n q k : ℕ) (hq : 0 < q) (a : ℕ → ℂ)
    (z : ℂ) (hk : 1 ≤ k) (hz : (n:ℝ)^2 + n + 2 ≤ z.re)
    (ha : ‖a k‖ ≤ (q:ℝ)^(n^2)) :
    ‖(-1 : ℂ)^k * a k * (q:ℂ)^(-(((k * (n-k) : ℕ):ℂ)/2) - k*z)‖ ≤
      1 / (q:ℝ)^(n+2) := by
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_natCast_cpow_of_pos hq]
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from hq)
  have hq0 : 0 < (q:ℝ) := by positivity
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hz0 : 0 ≤ z.re := le_trans (by positivity) hz
  have hki : 0 ≤ ((k*(n-k) : ℕ) : ℝ) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right ha (by positivity)) ?_
  rw [← Real.rpow_natCast,← Real.rpow_add hq0,one_div,← Real.rpow_natCast,← Real.rpow_neg hq0.le]
  apply Real.rpow_le_rpow_of_exponent_le hq1
  simp only [Complex.sub_re,Complex.neg_re,Complex.div_ofNat_re,
    Complex.natCast_re,Complex.mul_re,Complex.natCast_im,zero_mul,sub_zero]
  push_cast
  push_cast at hki
  nlinarith [mul_le_mul_of_nonneg_right hk1 hz0]

private lemma denominator_bound (n q : ℕ) (hq : 1 < q) (a : ℕ → ℂ) (h0 : a 0 = 1)
    (ha : ∀ k, 1 ≤ k → k ≤ n → ‖a k‖ ≤ (q:ℝ)^(n^2))
    (z : ℂ) (hz : (n:ℝ)^2 + n + 2 ≤ z.re) :
    ‖(localFactor n q a z)⁻¹ - 1‖ ≤ 1 / (q:ℝ)^2 := by
  rw [localFactor,inv_inv,← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n+1 by omega)]
  simp only [Finset.sum_range_one, pow_zero, h0, zero_mul, Nat.cast_zero, zero_div, neg_zero,
    sub_zero, Complex.cpow_zero, one_mul, add_sub_cancel_left]
  refine le_trans (norm_sum_le _ _) (le_trans (b:=∑ _k ∈ Finset.Ico 1 (n+1),
    1/(q:ℝ)^(n+2)) ?_ ?_)
  · refine Finset.sum_le_sum (fun k hk => ?_)
    obtain ⟨hk1,hkn⟩ := Finset.mem_Ico.mp hk
    exact term_bound n q k (by omega) a z hk1 hz (ha k hk1 (by omega))
  · rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel,pow_add]
    have hpow : n ≤ q^n := (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left hq n)
    have hp : 0 < (q:ℝ)^n := by positivity
    have hn : (n:ℝ) ≤ (q:ℝ)^n := by exact_mod_cast hpow
    field_simp
    exact hn

private lemma scale_line {F : ℂ → ℂ} {E : Finset ℂ}
    (hF : DifferentiableOn ℂ F (↑E)ᶜ)
    (a : ℝ) (ha : 1 ≤ a)
    (hit : ∀ P : Finset ℂ,
      DifferentiableOn ℂ (fun z => F (1/2+(a:ℂ)*(z-1/2))) (↑P)ᶜ →
      ∀ z : ℂ, z ∉ P → 1/2 ≤ z.re → F (1/2+(a:ℂ)*(z-1/2)) = 0 → z.re = 1/2)
    (s : ℂ) (hE : s ∉ E) (hs : 1/2 ≤ s.re) (hzero : F s = 0) : s.re = 1/2 := by
  classical
  let u := fun z : ℂ => 1/2+(a:ℂ)*(z-1/2)
  let v := fun z : ℂ => 1/2+(z-1/2)/(a:ℂ)
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by linarith)
  have hu : ∀ z, v (u z) = z := by
    intro z
    dsimp only [u,v]
    field_simp
    ring
  have hv : ∀ z, u (v z) = z := by
    intro z
    dsimp only [u,v]
    field_simp
    ring
  have hd : Differentiable ℂ u := by unfold u; fun_prop
  set P := E.image v
  have hmap : MapsTo u (↑P : Set ℂ)ᶜ (↑E : Set ℂ)ᶜ := by
    intro z hz he
    exact hz (Finset.mem_image.mpr ⟨u z,he,hu z⟩)
  have hz : v s ∉ P := by
    intro h
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
    have eq : t = s := Function.LeftInverse.injective hv he
    exact hE (eq ▸ ht)
  have hr : s.re = 1/2 + a*((v s).re-1/2) := by
    have h := congrArg Complex.re (hv s)
    dsimp only [u] at h
    norm_num at h
    linarith
  have hvs : 1/2 ≤ (v s).re := by nlinarith
  have h := hit P (hF.comp hd.differentiableOn hmap) (v s) hz hvs
    (show F (u (v s)) = 0 by rw [hv, hzero])
  rw [hr,h]
  ring

-- The j-th forward difference kills all lower monomials. On the leading
-- term it contributes j! times the j-th power of the mesh.
private lemma diff_partial (p : FormalMultilinearSeries ℂ ℂ ℂ) (j : ℕ) (h : ℂ) :
    (fwdDiff (1:ℂ))^[j] (fun x => p.partialSum (j+1) (x*h)) 0 =
      (h^j * p.coeff j) * (j.factorial : ℂ) := by
  have hp : (fun x => p.partialSum (j+1) (x*h)) =
      ∑ k ∈ Finset.range (j+1), (h^k * p.coeff k) • (fun x : ℂ => x^k) := by
    funext x
    rw [Finset.sum_apply,FormalMultilinearSeries.partialSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_pow]
    ring
  rw [hp, fwdDiff_iter_finsetSum,Finset.sum_range_succ]
  have hz : (∑ k ∈ Finset.range j,
      (fwdDiff (1:ℂ))^[j] ((h^k * p.coeff k) • (fun x : ℂ => x^k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [fwdDiff_iter_const_smul,fwdDiff_iter_pow_eq_zero_of_lt (Finset.mem_range.mp hk),smul_zero]
  rw [hz,zero_add,fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial,Pi.smul_apply,smul_eq_mul]
  simp

private lemma grid_remainder {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hg : HasFPowerSeriesAt G p 0) (j : ℕ) (x : ℂ) (h : ℕ → ℂ)
    (ht : Tendsto h atTop (𝓝 0)) (h0 : ∀ N, h N ≠ 0) :
    Tendsto (fun N => (G (x*h N) - p.partialSum (j+1) (x*h N)) / (h N)^j)
      atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := (hg.isBigO_sub_partialSum_pow (j+1)).exists_pos
  have hxt : Tendsto (fun N => x*h N) atTop (𝓝 0) := by
    simpa using ht.const_mul x
  apply squeeze_zero_norm' (a:=fun N => C*‖x‖^(j+1)*‖h N‖)
  · filter_upwards [hxt.eventually hC.bound] with N hn
    rw [zero_add,Real.norm_of_nonneg (by positivity),norm_mul,mul_pow] at hn
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (h0 N)) j)]
    exact hn.trans_eq (by rw [pow_succ ‖h N‖];ring)
  · simpa using ht.norm.const_mul (C*‖x‖^(j+1))

private lemma diff_converges {A B : ℕ → ℂ → ℂ} {d : ℕ → ℂ}
    (h : ∀ x, Tendsto (fun N => (A N x - B N x) / d N) atTop (𝓝 0)) (j : ℕ) :
    ∀ x, Tendsto (fun N => ((fwdDiff (1:ℂ))^[j] (A N) x -
      (fwdDiff (1:ℂ))^[j] (B N) x) / d N) atTop (𝓝 0) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro x
    have ht := (ih (x+1)).sub (ih x)
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall (fun N => ?_))
    simp only [Function.iterate_succ_apply',fwdDiff]
    ring

private lemma grid_taylor {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (j : ℕ)
    (h : ℕ → ℂ) (ht : Tendsto h atTop (𝓝 0)) (h0 : ∀ N, h N ≠ 0) :
    Tendsto (fun N => (fwdDiff (1:ℂ))^[j] (fun x => G (x*h N)) 0 /
        ((h N)^j * (j.factorial:ℂ))) atTop (𝓝 (iteratedDeriv j G 0 / (j.factorial:ℂ))) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    (fun i => iteratedDeriv i G 0 / (i.factorial:ℂ))
  have hp : HasFPowerSeriesAt G p 0 := hG.hasFPowerSeriesAt
  have hlim := diff_converges
    (A:=fun N x => G (x*h N)) (B:=fun N x => p.partialSum (j+1) (x*h N))
    (d:=fun N => (h N)^j) (fun x => grid_remainder hp j x h ht h0) j 0
  have hv := (hlim.div_const (j.factorial : ℂ)).add_const (p.coeff j)
  rw [zero_div,zero_add,show p.coeff j = _ from FormalMultilinearSeries.coeff_ofScalars] at hv
  refine hv.congr' (Eventually.of_forall fun N => ?_)
  rw [diff_partial]
  have hn := h0 N
  have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  dsimp only [p]
  rw [FormalMultilinearSeries.coeff_ofScalars]
  field_simp
  ring_nf
  all_goals simp_rw [mul_comm (h N)]

-- N ≥ j keeps all the sample points 0, h, ..., jh strictly below 1.
-- Each j can use a different sequence of arbitrarily fine grids.
private lemma grid_bound {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (j m : ℕ) (C : ℝ)
    (hb : ∀ M : ℕ, ∃ N : ℕ, M+j ≤ N ∧
      let h := (1:ℂ)/(N+1)
      ‖(fwdDiff (1:ℂ))^[j] (fun x => G (x*h)) 0 / (h^j * (j.factorial:ℂ))‖ *
        ((m:ℝ)/(m+1))^j ≤ C) :
    ‖iteratedDeriv j G 0 / (j.factorial:ℂ)‖ * ((m:ℝ)/(m+1))^j ≤ C := by
  let h := fun N : ℕ => (1:ℂ)/(N+1)
  have hn : ∀ N, h N ≠ 0 := by
    intro N
    have hN : (N:ℂ)+1 ≠ 0 := by exact_mod_cast (show N+1 ≠ 0 by omega)
    exact div_ne_zero one_ne_zero hN
  have ht := grid_taylor hG j h tendsto_one_div_add_atTop_nhds_zero_nat hn
  apply le_of_tendsto_of_frequently (ht.norm.mul_const (((m:ℝ)/(m+1))^j))
  rw [frequently_atTop]
  intro M
  obtain ⟨N,hN,he⟩ := hb M
  exact ⟨N,by omega,he⟩

-- H1 concerns local cosets alone. H2 is a bound using finite products at
-- real rational arguments. The bound is uniform in the difference order j.
-- For a given j the finite set T can be any suitable enlargement of B.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    ∀ v : HeightOneSpectrum (𝓞 K),
      IsHeckeCosetReps v 0 ({1} : Finset (GLA K n)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ T : Finset (GLA K n),
        IsHeckeCosetReps v k T ∧ T.card ≤ (Ideal.absNorm v.asIdeal)^(n^2)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    let a : ℝ := (n:ℝ)^2 + n + 2
    ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ, ∀ B : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    ∃ T : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, B ⊆ T ∧
      ∀ M : ℕ, ∃ N : ℕ, M+j ≤ N ∧
      let h := (1:ℂ)/(N+1)
      let P := fun w : ℂ => ∏ v ∈ T,
        (localFactor n (Ideal.absNorm v.1.asIdeal) (c v.1)
          (1/2+(a:ℂ)*((2+w)/(1-w)-1/2)))⁻¹
      ‖(fwdDiff (1:ℂ))^[j] (fun x => P (x*h)) 0 / (h^j * (j.factorial:ℂ))‖ *
        ((m:ℝ)/(m+1))^j ≤ C

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R2.H2 := by
  intro h₁ h₂ K _ _ n hn hpos φ ω hc S c he F E hF hL
  let ι := {v : HeightOneSpectrum (𝓞 K) // v ∉ S}
  let a := (n:ℝ)^2 + n + 2
  have ha : 1 ≤ a := by dsimp only [a]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  let u := fun z : ℂ => 1/2+(a:ℂ)*(z-1/2)
  have hu : Differentiable ℂ u := by unfold u; fun_prop
  have hre : ∀ z, (u z).re = 1/2+a*(z.re-1/2) := by
    intro z
    norm_num [u]
  let D : ι → ℂ → ℂ :=
    fun v z => (localFactor n (Ideal.absNorm v.1.asIdeal) (c v.1) (u z))⁻¹
  have hD : ∀ v, Differentiable ℂ (D v) :=
    fun v => (entire_denominator n _ (lt_trans Nat.zero_lt_one (norm_two v.1)) (c v.1)).comp hu
  let b : ι → ℝ := fun v => 1/(Ideal.absNorm v.1.asIdeal:ℝ)^2
  have hs : Summable b := (norm_sum K).subtype (fun v => v ∉ S)
  have hbound : ∀ v, ∀ z : ℂ, 7/4 < z.re → ‖D v z - 1‖ ≤ b v := by
    intro v z hz
    obtain ⟨h0,hk⟩ := h₁ K n hn hpos v.1
    have hev := he v.1 v.2
    refine denominator_bound n _ (norm_two v.1) (c v.1)
      (eigen_zero φ ω hc v.1 (c v.1) hev h0) ?_ (u z) ?_
    · intro k hk1 hkn
      obtain ⟨T,hT,hcard⟩ := hk k hk1 hkn
      exact le_trans (eigen_bound φ ω hc v.1 (c v.1) hev k hkn T hT) (by exact_mod_cast hcard)
    · change a ≤ (u z).re
      rw [hre]
      nlinarith
  have hne : ∀ v, D v 2 ≠ 0 := by
    intro v hv
    have h := hbound v 2 (by norm_num)
    rw [hv,zero_sub,norm_neg,norm_one] at h
    have hq : 1 < (Ideal.absNorm v.1.asIdeal:ℝ) := by exact_mod_cast norm_two v.1
    have hq' : 1 < (Ideal.absNorm v.1.asIdeal:ℝ)^2 := by nlinarith
    have hlt : b v < 1 := (div_lt_one (by linarith : 0 < (Ideal.absNorm v.1.asIdeal:ℝ)^2)).mpr hq'
    exact hlt.not_ge h
  have ht := h₂ K n hn hpos φ ω hc S c he
  have hi : ∀ z : ℂ, 1 < z.re → F (u z) = ∏' v, (D v z)⁻¹ := by
    intro z hz
    have hz' : 1 < (u z).re := by rw [hre]; nlinarith
    rw [hL _ hz']
    simp only [partialLFunction,D,inv_inv,ι]
  apply scale_line hF a ha
  intro P hP
  apply finite_criterion D b hD hne hs hbound _ hP hi
  intro m
  obtain ⟨C,hC⟩ := ht m
  refine ⟨C,?_⟩
  intro j B
  obtain ⟨T,hT,hg⟩ := hC j B
  refine ⟨T,hT,grid_bound ?_ j m C hg⟩
  have hfin : Differentiable ℂ (fun z => ∏ v ∈ T, D v z) :=
    Differentiable.fun_finsetProd fun v _ => hD v
  have ha' := hfin.differentiableOn.analyticOnNhd isOpen_univ
  have hchart : AnalyticAt ℂ (fun w : ℂ => (2+w)/(1-w)) 0 :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (by simp)
  exact (ha' _ (Set.mem_univ _)).comp hchart

end OMA.R_wp_grand_riemann_hypothesis_R2_H2_R1
