import OMAStatements.S_mo_393272

/-!
# The weighted homogeneous negative Sobolev norm on the real line

Source: Titouan Vayer, https://mathoverflow.net/questions/393272 (CC BY-SA 4.0).
Related weighted CDF formulas: Y. Mroueh, C.-L. Li, T. Sercu, A. Raj and
Y. Cheng, https://arxiv.org/abs/1711.04894. For the negative Sobolev
interpretation see Y. Mroueh, https://arxiv.org/abs/1805.06441.
Formalization: @thomasharvey94.

We use the ordinary signed-measure pairing and all locally absolutely continuous
potentials on ℝ of weighted derivative energy at most one. The tail formula
below applies to compactly supported equal-mass measures. Translation of dipoles
rules out a scalar ordinary Fourier multiplier for every positive continuous
nonconstant density. These statements concern dimension one.
-/

namespace OMA.S_mo_393272
open MeasureTheory Set Filter
open scoped Topology

theorem representer_optimum (ρ g : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) (hρ : ∀ x, 0≤ρ x) (hg : Integrable g)
    (hG : Integrable (fun x => ρ x*g x*g x))
    (hr : ∀ h : ℝ → ℝ, (∀ a b, AbsolutelyContinuousOnInterval h a b) →
      Integrable (fun x => ρ x*(deriv h x)^2) →
      Integrable (fun x => ρ x*g x*deriv h x) ∧ L h=∫ x, ρ x*g x*deriv h x) :
    IsGreatest (sobolevValues ρ L) (∫ x, ρ x*g x*g x) := by
  set C := ∫ x, ρ x*g x*g x with hC
  have hC0 : 0≤C := integral_nonneg fun x =>
    (mul_nonneg (hρ x) (mul_self_nonneg (g x))).trans_eq (mul_assoc _ _ _).symm
  constructor
  · obtain ⟨k,hk⟩ : ∃ k, k^2=C⁻¹ := ⟨_,Real.sq_sqrt (inv_nonneg.2 hC0)⟩
    let f x := ∫ t in (0:ℝ)..x, k*g t
    have hv := hg.const_mul k
    have hac a b : AbsolutelyContinuousOnInterval f a b := by
      have e : (fun x => f a+∫ t in a..x, k*g t)=f := funext fun x =>
        intervalIntegral.integral_add_adjacent_intervals hv.intervalIntegrable hv.intervalIntegrable
      rw [← e]
      exact (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hv.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hae : ∀ᵐ x, deriv f x=k*g x := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hv.locallyIntegrable] with x hx using (hx 0).deriv
    have e1 : (fun x => ρ x*(deriv f x)^2)=ᵐ[volume]fun x => k^2*(ρ x*g x*g x) := by
      filter_upwards [hae] with x hx; rw [hx]; ring
    have e2 : (fun x => ρ x*g x*deriv f x)=ᵐ[volume]fun x => k*(ρ x*g x*g x) := by
      filter_upwards [hae] with x hx; rw [hx]; ring
    have hI := (hG.const_mul (k^2)).congr e1.symm
    refine ⟨f,hac,hI,?_,?_⟩
    · rw [integral_congr_ae e1,integral_const_mul,← hC,hk]
      exact inv_mul_le_one
    · rw [(hr f hac hI).2,integral_congr_ae e2,integral_const_mul,← hC,mul_pow,hk,sq,← mul_assoc,inv_mul_mul_self]
  · rintro z ⟨h,hac,hI,hE,rfl⟩
    obtain ⟨hP,ha⟩ := hr h hac hI
    have := discrim_le_zero (a:=C) (b:=-2*∫ x, ρ x*g x*deriv h x) (c:=1) fun t => by
      have : 0≤∫ x, (t^2*(ρ x*g x*g x)-2*t*(ρ x*g x*deriv h x)+ρ x*(deriv h x)^2) :=
        integral_nonneg fun x => (mul_nonneg (hρ x) (sq_nonneg (t*g x-deriv h x))).trans_eq (by ring)
      rw [integral_add,integral_sub,integral_const_mul,integral_const_mul,← hC] at this
      · linarith
      all_goals fun_prop
    rw [ha]
    unfold discrim at this
    linarith

theorem tail_identity (μ : Measure ℝ) [IsFiniteMeasure μ] {a b:ℝ} (hab:a≤b)
    (hs : ∀ᵐ x ∂μ,x∈Icc a b) (h : ℝ → ℝ) (hac : ∀ x y, AbsolutelyContinuousOnInterval h x y) :
    IntegrableOn (fun t => μ.real (Ici t)*deriv h t) (Ioc a b) ∧
    (∫ x, h x ∂μ)-μ.real univ*h a=∫ t in Ioc a b, μ.real (Ici t)*deriv h t := by
  let m := volume.restrict (Ioc a b)
  let F := {z : ℝ×ℝ | z.1≤z.2}.indicator (fun z => deriv h z.1)
  have hi : Integrable F (m.prod μ) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hac a b).intervalIntegrable_deriv).comp_fst μ).indicator
      (measurableSet_le measurable_fst measurable_snd)
  have overX t : (∫ x, F (t,x) ∂μ)=μ.real (Ici t)*deriv h t := integral_indicator_const (deriv h t) (measurableSet_Ici (a:=t))
  have overT x (hx : x∈Icc a b) : (∫ t, F (t,x) ∂m)=h x-h a := by
    rw [← (hac a x).integral_deriv_eq_sub,intervalIntegral.integral_of_le hx.1]
    refine (setIntegral_indicator (measurableSet_Iic (a:=x))).trans ?_
    rw [Ioc_inter_Iic,min_eq_right hx.2]
  have hh : Integrable h μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hs,← uIcc_of_le hab]
    exact (hac a b).continuousOn.integrableOn_uIcc
  refine ⟨hi.integral_prod_left.congr (.of_forall overX),?_⟩
  have e : (∫ x, ∫ t, F (t,x) ∂m ∂μ)=∫ x, h x-h a ∂μ := integral_congr_ae (hs.mono overT)
  rw [integral_sub hh (integrable_const _),integral_const,smul_eq_mul,
    ← integral_integral_swap (f:=fun t x => F (t,x)) hi] at e
  simp only [overX] at e
  exact e.symm

theorem measure_pair_optimum (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b:ℝ} (hab:a≤b) (hμ : ∀ᵐ x ∂μ,x∈Icc a b) (hν : ∀ᵐ x ∂ν,x∈Icc a b)
    (hm : μ.real univ=ν.real univ) (ρ k : ℝ→ℝ) (hρ : ∀ x,0≤ρ x)
    (hk : IntervalIntegrable k volume a b) (hrec : ∀ x ∈ Ioc a b, ρ x*k x=1) :
    IsGreatest (sobolevValues ρ (fun h => (∫ x,h x ∂μ)-∫ x,h x ∂ν))
      (∫ t in a..b, (tailDiff μ ν t)^2*k t) := by
  have hJ : Measurable (tailDiff μ ν) :=
    (Antitone.measurable fun s t h => measureReal_mono (Ici_subset_Ici.2 h)).sub
      (Antitone.measurable fun s t h => measureReal_mono (Ici_subset_Ici.2 h))
  have hbound t : ‖tailDiff μ ν t‖≤μ.real univ+ν.real univ := norm_sub_le_of_le
    ((Real.norm_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (subset_univ _)))
    ((Real.norm_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (subset_univ _)))
  let g := (Ioc a b).indicator fun t => tailDiff μ ν t*k t
  have hg : Integrable g := IntegrableOn.integrable_indicator
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hk).bdd_mul hJ.aestronglyMeasurable
      (.of_forall hbound)) measurableSet_Ioc
  have key (u : ℝ→ℝ) : (fun t => ρ t*g t*u t)=(Ioc a b).indicator fun t => tailDiff μ ν t*u t := by
    funext t
    by_cases ht : t∈Ioc a b
    · simp only [g,indicator_of_mem ht]; linear_combination tailDiff μ ν t*u t*hrec t ht
    · simp [g,ht]
  have hei : Integrable (fun t => ρ t*g t*g t) :=
    key g ▸ (hg.bdd_mul hJ.aestronglyMeasurable (.of_forall hbound)).indicator measurableSet_Ioc
  have hv : (∫ t in a..b, (tailDiff μ ν t)^2*k t)=∫ t, ρ t*g t*g t := by
    rw [key,integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [g,indicator_of_mem ht]; ring
  rw [hv]
  refine representer_optimum ρ g _ hρ hg hei fun h hac _ => ?_
  obtain ⟨h1,e1⟩ := tail_identity μ hab hμ h hac
  obtain ⟨h2,e2⟩ := tail_identity ν hab hν h hac
  rw [key]
  simp only [tailDiff,sub_mul]
  refine ⟨(h1.sub h2).integrable_indicator measurableSet_Ioc,?_⟩
  rw [integral_indicator measurableSet_Ioc,integral_sub h1 h2]
  linear_combination e1-e2+h a*hm

theorem dipole_formula (ρ k : ℝ → ℝ) {a b:ℝ} (hab:a<b) (hρ : ∀ x,0≤ρ x)
    (hk : IntervalIntegrable k volume a b) (hrec : ∀ x ∈ Ioc a b, ρ x*k x=1) :
    squaredDual ρ (fun h => h b-h a)=∫ x in a..b, k x := by
  have := (measure_pair_optimum (.dirac b) (.dirac a) hab.le (by simp [hab.le]) (by simp [hab.le])
    (by simp) ρ k hρ hk hrec).csSup_eq
  simp only [integral_dirac] at this
  refine this.trans (intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_))
  rw [uIoc_of_le hab.le] at ht
  simp [tailDiff,measureReal_def,ht.2,ht.1.not_ge]

theorem continuous_dipole (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : ∀ x,0<ρ x) {a b:ℝ}
    (hab:a<b) : squaredDual ρ (fun h => h b-h a)=∫ x in a..b, (ρ x)⁻¹ :=
  dipole_formula ρ _ hab (fun x => (hp x).le) ((hc.inv₀ fun x => (hp x).ne').intervalIntegrable _ _)
    fun x _ => mul_inv_cancel₀ (hp x).ne'

theorem interval_weight (l r a b:ℝ) (hl:l≤a) (hab:a<b) (hr:b≤r) :
    squaredDual ((Icc l r).indicator (fun _ => (1:ℝ))) (fun h => h b-h a)=b-a := by
  rw [dipole_formula _ 1 hab (indicator_nonneg fun _ _ => zero_le_one) intervalIntegrable_const
    fun x hx => by simp [Icc_subset_Icc hl hr (Ioc_subset_Icc_self hx)] ]
  simp

theorem translation_rigidity (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : ∀ x,0<ρ x) :
    DipoleInvariant ρ ↔ ∀ x, ρ x=ρ 1 := by
  constructor
  · intro hi x
    have hk : Continuous fun t => (ρ t)⁻¹ := hc.inv₀ fun t => (hp t).ne'
    have ht {f : ℝ→ℝ} (hf : Continuous f) := (hf.integral_hasStrictDerivAt 0 1).hasDerivAt
    have he : (fun b => ∫ t in (0:ℝ)..b, (ρ (t+(x-1)))⁻¹)=ᶠ[𝓝 1]fun b => ∫ t in (0:ℝ)..b, (ρ t)⁻¹ := by
      filter_upwards [Ioi_mem_nhds one_pos] with b hb
      rw [intervalIntegral.integral_comp_add_right fun t => (ρ t)⁻¹,
        ← continuous_dipole ρ hc hp (add_lt_add_left hb _),hi 0 b _ hb,continuous_dipole ρ hc hp hb]
    simpa using (ht (hk.comp (continuous_add_const (x-1)))).unique ((ht hk).congr_of_eventuallyEq he)
  · intro hr a b c hab
    rw [continuous_dipole ρ hc hp (add_lt_add_left hab c),continuous_dipole ρ hc hp hab]
    simp [hr]

theorem fourier_diagonal_requires_constant (ρ w : ℝ→ℝ) (hc : Continuous ρ) (hp : ∀ x,0<ρ x)
    (hw : ∀ a b : ℝ, a<b → squaredDual ρ (fun h => h b-h a)=
      ∫ ξ, w ξ*‖character b ξ-character a ξ‖^2) : ∀ x, ρ x=ρ 1 := by
  refine (translation_rigidity ρ hc hp).mp fun a b c hab => ?_
  rw [hw _ _ (add_lt_add_left hab c),hw _ _ hab]
  congr with ξ
  have e x : character (x+c) ξ=character c ξ*character x ξ := by
    simp only [character,← Complex.exp_add]; push_cast; ring_nf
  rw [e,e,← mul_sub,norm_mul]
  simp [character,Complex.norm_exp]

theorem gaussian_example {c:ℝ} (hc:0<c) :
    (∀ a b:ℝ, a<b → squaredDual (gaussianWeight c) (fun h => h b-h a)=
      ∫ x in a..b, Real.exp (x^2/2)/c) ∧
    ¬∃ w : ℝ→ℝ, ∀ a b : ℝ, a<b → squaredDual (gaussianWeight c) (fun h => h b-h a)=
      ∫ ξ, w ξ*‖character b ξ-character a ξ‖^2 := by
  have hcont : Continuous (gaussianWeight c) := by unfold gaussianWeight;fun_prop
  have hpos x : 0<gaussianWeight c x := mul_pos hc (Real.exp_pos _)
  constructor
  · intro a b hab
    simp [continuous_dipole _ hcont hpos hab,gaussianWeight,←Real.exp_neg,div_eq_inv_mul,mul_comm]
  · rintro ⟨w,hw⟩
    have h := fourier_diagonal_requires_constant _ w hcont hpos hw 0
    norm_num [gaussianWeight,hc.ne'] at h

end OMA.S_mo_393272

theorem OMA.solution : type_of% @OMA.S_mo_393272.main := by
  exact ⟨OMA.S_mo_393272.measure_pair_optimum, OMA.S_mo_393272.interval_weight,
    OMA.S_mo_393272.translation_rigidity, OMA.S_mo_393272.fourier_diagonal_requires_constant,
    OMA.S_mo_393272.gaussian_example⟩
