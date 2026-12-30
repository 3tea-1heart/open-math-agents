import OMAStatements.S_mo_75496_c2

open MeasureTheory
open scoped ENNReal NNReal MatrixGroups

namespace OMA.P_mo_75496_c2
open OMA.S_mo_75496_c2 Filter

variable {G : Type} [Group G] [MeasurableSpace G]

lemma meas_sum {F : ℕ → G → ℝ≥0∞} (s : Finset ℕ) (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (∑ i ∈ s, F i) := by
  have : (∑ i ∈ s, F i) = fun x => ∑ i ∈ s, F i x := by ext x; simp
  rw [this]
  exact Finset.measurable_sum _ hF

/-- Boundedness for nonnegative kernels and nonnegative functions. -/
def BE (μ : Measure G) (p : ℝ≥0∞) (F : G → ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ g : G → ℝ≥0∞, Measurable g → eLpNorm g p μ < ∞ → eLpNorm (F ⋆ₘₗ[μ] g) p μ ≤ C * eLpNorm g p μ

lemma ae_fin {μ : Measure G} {p : ℝ≥0∞} (hp : 1 ≤ p) {h : G → ℝ≥0∞} (hh : AEMeasurable h μ)
    (hf : eLpNorm h p μ < ∞) : ∀ᵐ x ∂μ, h x < ∞ := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  by_cases ht : p = ∞
  · subst ht
    rw [eLpNorm_exponent_top] at hf
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := μ)] with x hx
    exact lt_of_le_of_lt (by simpa using hx) hf
  · have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ht).1 hf
    have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 ht
    simp only [enorm_eq_self] at h1
    filter_upwards [ae_lt_top' (hh.pow_const _) h1.ne] with x hx
    by_contra hcon
    have : h x = ∞ := by simpa using hcon
    rw [this, ENNReal.top_rpow_of_pos hpos] at hx
    exact lt_irrefl _ hx

lemma eLpNorm_iSup_le {μ : Measure G} {p : ℝ≥0∞} (hp : 1 ≤ p) {h : ℕ → G → ℝ≥0∞}
    (hh : ∀ n, Measurable (h n)) (hm : Monotone h) {c : ℝ≥0∞} (hc : ∀ n, eLpNorm (h n) p μ ≤ c) :
    eLpNorm (fun x => ⨆ n, h n x) p μ ≤ c := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  by_cases ht : p = ∞
  · subst ht
    simp only [eLpNorm_exponent_top] at hc ⊢
    refine essSup_le_of_ae_le _ ?_
    have : ∀ n, ∀ᵐ x ∂μ, h n x ≤ c := fun n => by
      filter_upwards [ae_le_eLpNormEssSup (f := h n) (μ := μ)] with x hx
      exact (by simpa using hx : h n x ≤ _).trans (hc n)
    filter_upwards [ae_all_iff.2 this] with x hx
    simpa using hx
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 ht
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ht, enorm_eq_self, one_div] at hc ⊢
    rw [ENNReal.rpow_inv_le_iff hpos]
    have e : ∀ x, (⨆ n, h n x) ^ p.toReal = ⨆ n, h n x ^ p.toReal := fun x =>
      (ENNReal.orderIsoRpow p.toReal hpos).map_iSup _
    simp only [e]
    rw [lintegral_iSup (fun n => (hh n).pow_const _)
      (fun i j hij x => ENNReal.rpow_le_rpow (hm hij x) hpos.le)]
    exact iSup_le fun n => (ENNReal.rpow_inv_le_iff hpos).1 (hc n)

section
variable [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant]
  {p : ℝ≥0∞}

lemma qmp (x : G) : Measure.QuasiMeasurePreserving (fun y : G => y⁻¹ * x) μ μ :=
  (quasiMeasurePreserving_mul_right μ x).comp (quasiMeasurePreserving_inv μ)

lemma lconv_mono {F F' g g' : G → ℝ≥0∞} (h : F ≤ᵐ[μ] F') (hg : g ≤ᵐ[μ] g') (x : G) :
    (F ⋆ₘₗ[μ] g) x ≤ (F' ⋆ₘₗ[μ] g') x := by
  simp only [mlconvolution_def]
  refine lintegral_mono_ae ?_
  filter_upwards [h, (qmp (μ := μ) x).ae hg] with y h1 h2
  gcongr

lemma BE.mono {F F' : G → ℝ≥0∞} {C : ℝ≥0} (h : BE μ p F' C) (hF : F ≤ᵐ[μ] F') : BE μ p F C := by
  intro g hg hf
  refine le_trans (eLpNorm_mono_enorm_ae (.of_forall fun x => ?_)) (h g hg hf)
  simpa using lconv_mono hF (EventuallyLE.refl _ g) x

lemma BE.le {F : G → ℝ≥0∞} {C D : ℝ≥0} (h : BE μ p F C) (hF : C ≤ D) : BE μ p F D := by
  intro g hg hf
  refine (h g hg hf).trans ?_
  gcongr

lemma lconv_add {F F' g : G → ℝ≥0∞} (hF : Measurable F) (hg : Measurable g) :
    (F + F') ⋆ₘₗ[μ] g = (F ⋆ₘₗ[μ] g) + (F' ⋆ₘₗ[μ] g) := by
  ext x
  simp only [mlconvolution_def, Pi.add_apply, add_mul]
  exact lintegral_add_left (by fun_prop) _

lemma BE.add (hp : 1 ≤ p) {F F' : G → ℝ≥0∞} {C C' : ℝ≥0} (h : BE μ p F C) (h' : BE μ p F' C')
    (hF : Measurable F) (hF' : Measurable F') : BE μ p (F + F') (C + C') := by
  intro g hg hf
  rw [lconv_add hF hg]
  refine (eLpNorm_add_le (measurable_mlconvolution μ hF hg).aestronglyMeasurable
    (measurable_mlconvolution μ hF' hg).aestronglyMeasurable hp).trans ?_
  push_cast
  rw [add_mul]
  exact add_le_add (h g hg hf) (h' g hg hf)

lemma BE.zero : BE μ p 0 0 := by
  intro g hg hf
  simp [zero_mlconvolution]

lemma eLpNorm_cmul (c : ℝ≥0) (h : G → ℝ≥0∞) :
    eLpNorm (fun x => (c : ℝ≥0∞) * h x) p μ ≤ c * eLpNorm h p μ := by
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (f := fun x => (c : ℝ≥0∞) * h x) (g := h)
    (c := c) (.of_forall fun x => ?_) p).trans ?_
  · simp
  · simp [ENNReal.smul_def]

lemma BE.smul {F : G → ℝ≥0∞} {C : ℝ≥0} (h : BE μ p F C) (hF : Measurable F) (c : ℝ≥0) :
    BE μ p (fun x => c * F x) (c * C) := by
  intro g hg hf
  have : (fun x => (c : ℝ≥0∞) * F x) ⋆ₘₗ[μ] g = fun x => (c : ℝ≥0∞) * (F ⋆ₘₗ[μ] g) x := by
    ext x
    simp only [mlconvolution_def, mul_assoc]
    exact lintegral_const_mul _ (by fun_prop)
  rw [this]
  refine (eLpNorm_cmul c _).trans ?_
  push_cast
  rw [mul_assoc]
  gcongr
  exact h g hg hf

lemma BE.mul {F H : G → ℝ≥0∞} {C D : ℝ≥0} (h : BE μ p F C) (h' : BE μ p H D)
    (hF : Measurable F) (hH : Measurable H) : BE μ p (F ⋆ₘₗ[μ] H) (C * D) := by
  intro g hg hf
  have h1 := h' g hg hf
  rw [← mlconvolution_assoc hF hH hg]
  refine (h _ (measurable_mlconvolution μ hH hg)
    (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf))).trans ?_
  push_cast
  rw [mul_assoc]
  gcongr

lemma BE.sum (hp : 1 ≤ p) {F : ℕ → G → ℝ≥0∞} {C : ℕ → ℝ≥0} (h : ∀ n, BE μ p (F n) (C n))
    (hF : ∀ n, Measurable (F n)) (n : ℕ) :
    BE μ p (∑ i ∈ Finset.range n, F i) (∑ i ∈ Finset.range n, C i) := by
  induction n with
  | zero => simpa using BE.zero
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ih.add hp (h n) (meas_sum _ (fun i _ => hF i)) (hF n)

lemma BE.tsum (hp : 1 ≤ p) {F : ℕ → G → ℝ≥0∞} {C : ℕ → ℝ≥0} (h : ∀ n, BE μ p (F n) (C n))
    (hF : ∀ n, Measurable (F n)) (hC : Summable C) : BE μ p (fun x => ∑' n, F n x) (∑' n, C n) := by
  intro g hg hf
  have hsm : ∀ n, Measurable (∑ i ∈ Finset.range n, F i) := fun n =>
    meas_sum _ (fun i _ => hF i)
  have hmono : Monotone fun n => ∑ i ∈ Finset.range n, F i := fun i j hij =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have e : (fun x => ∑' n, F n x) ⋆ₘₗ[μ] g
      = fun x => ⨆ n, ((∑ i ∈ Finset.range n, F i) ⋆ₘₗ[μ] g) x := by
    ext x
    simp only [mlconvolution_def]
    rw [← lintegral_iSup]
    · refine lintegral_congr fun y => ?_
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_mul]
      simp
    · intro n
      have := hsm n
      fun_prop
    · intro i j hij y
      exact mul_le_mul_left (hmono hij y) _
  rw [e]
  refine eLpNorm_iSup_le hp (fun n => measurable_mlconvolution μ (hsm n) hg)
    (fun i j hij x => lconv_mono (.of_forall (hmono hij)) (EventuallyLE.refl _ g) x) fun n => ?_
  refine (BE.sum hp h hF n g hg hf).trans ?_
  gcongr
  exact hC.sum_le_tsum _ (fun _ _ => zero_le)

lemma exists_set [NeZero μ] : ∃ K : Set G, MeasurableSet K ∧ μ K ≠ 0 ∧ μ K < ∞ := by
  obtain ⟨K, hK, h1, h2⟩ := Measure.exists_subset_measure_lt_top (μ := μ) (s := Set.univ) (r := 0)
    MeasurableSet.univ (by simpa [pos_iff_ne_zero] using NeZero.ne μ)
  exact ⟨K, hK, h2.1.ne', h2.2⟩

lemma lint_lconv {F g : G → ℝ≥0∞} (hF : Measurable F) (hg : Measurable g) :
    ∫⁻ x, (F ⋆ₘₗ[μ] g) x ∂μ = (∫⁻ x, F x ∂μ) * ∫⁻ x, g x ∂μ := by
  simp only [mlconvolution_def]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have : ∀ y, ∫⁻ x, F y * g (y⁻¹ * x) ∂μ = F y * ∫⁻ x, g x ∂μ := fun y => by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_left_eq_self g y⁻¹]
  simp only [this]
  exact lintegral_mul_const _ hF

lemma zero_of_lconv [NeZero μ] {F : G → ℝ≥0∞} (hF : Measurable F)
    (h : ∀ K : Set G, MeasurableSet K → μ K < ∞ → F ⋆ₘₗ[μ] (K.indicator 1) =ᵐ[μ] 0) : F =ᵐ[μ] 0 := by
  obtain ⟨K, hK, h0, h1⟩ := exists_set (μ := μ)
  have h2 := lint_lconv (μ := μ) hF (measurable_one.indicator hK)
  rw [lintegral_congr_ae (h K hK h1), lintegral_indicator_one hK] at h2
  have h3 : ∫⁻ x, F x ∂μ = 0 := by
    have : (∫⁻ x, F x ∂μ) * μ K = 0 := by simpa using h2.symm
    exact (mul_eq_zero.1 this).resolve_right h0
  exact (lintegral_eq_zero_iff hF).1 h3

lemma ind_fin {K : Set G} (hK : MeasurableSet K) (h : μ K < ∞) :
    eLpNorm (K.indicator (1 : G → ℝ≥0∞)) p μ < ∞ := by
  have h1 : eLpNorm (K.indicator (1 : G → ℝ≥0∞)) p μ = eLpNorm (K.indicator (1 : G → ℝ)) p μ := by
    refine eLpNorm_congr_enorm_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ K <;> simp [hx]
  rw [h1]
  exact (memLp_indicator_const p hK (1 : ℝ) (Or.inr h.ne)).2

lemma BE.eq_zero [NeZero μ] (hp : 1 ≤ p) {F : G → ℝ≥0∞} (hF : Measurable F) (h : BE μ p F 0) :
    F =ᵐ[μ] 0 := by
  refine zero_of_lconv hF fun K hK hf => ?_
  have h1 := h _ (measurable_one.indicator hK) (ind_fin hK hf)
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  refine (eLpNorm_eq_zero_iff
    (measurable_mlconvolution μ hF (measurable_one.indicator hK)).aestronglyMeasurable hp0).1 ?_
  simpa using h1

lemma BE.ae_lt_top [NeZero μ] (hp : 1 ≤ p) {F : G → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0}
    (h : BE μ p F C) : ∀ᵐ x ∂μ, F x < ∞ := by
  have hE : MeasurableSet {x | F x = ∞} := hF (measurableSet_singleton ∞)
  set F' : G → ℝ≥0∞ := {x | F x = ∞}.indicator 1 with hF'
  have hm : Measurable F' := measurable_one.indicator hE
  have hz : F' =ᵐ[μ] 0 := by
    refine zero_of_lconv hm fun K hK hf => ?_
    have hgm : Measurable (K.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hK
    have h1 := h _ hgm (ind_fin hK hf)
    have h2 := ae_fin hp (measurable_mlconvolution μ hF hgm).aemeasurable
      (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ind_fin hK hf)))
    filter_upwards [h2] with x hx
    have h3 : ∞ * (F' ⋆ₘₗ[μ] (K.indicator 1)) x ≤ (F ⋆ₘₗ[μ] (K.indicator 1)) x := by
      simp only [mlconvolution_def]
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun y => ?_
      rw [← mul_assoc]
      gcongr
      by_cases hy : F y = ∞ <;> simp [hF', hy]
    by_contra hne
    rw [ENNReal.top_mul hne] at h3
    exact absurd hx (not_lt.2 h3)
  filter_upwards [hz] with x hx
  by_contra hcon
  have : F x = ∞ := by simpa using hcon
  simp [hF', this] at hx

lemma BE.sInf {F : G → ℝ≥0∞} (h : ∃ C, BE μ p F C) : BE μ p F (sInf {C | BE μ p F C}) := by
  have hc : IsClosed {C | BE μ p F C} := by
    simp only [BE, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun hf => ?_
    exact isClosed_le continuous_const
      ((ENNReal.continuous_mul_const hf.ne).comp ENNReal.continuous_coe)
  exact hc.csInf_mem h (OrderBot.bddBelow _)

end

section
variable [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant]
  {p : ℝ≥0∞}

/-- The absolute value of a function, with values in `[0, ∞]`. -/
noncomputable def ab (f : G → ℂ) : G → ℝ≥0∞ := fun x => ‖f x‖ₑ

lemma ab_meas {f : G → ℂ} (hf : StronglyMeasurable f) : Measurable (ab f) := hf.enorm

lemma conv_congr {f f' g g' : G → ℂ} (h : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') : conv μ f g = conv μ f' g' := by
  ext x
  refine integral_congr_ae ?_
  filter_upwards [h, (qmp (μ := μ) x).ae hg] with y h1 h2
  rw [h1, h2]

lemma integrand_congr {f f' g g' : G → ℂ} (h : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (x : G) :
    (fun y => f y * g (y⁻¹ * x)) =ᵐ[μ] fun y => f' y * g' (y⁻¹ * x) := by
  filter_upwards [h, (qmp (μ := μ) x).ae hg] with y h1 h2
  rw [h1, h2]

lemma ConvExists.congr {f f' g g' : G → ℂ} (h : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (H : ConvExists μ f g) :
    ConvExists μ f' g' := by
  filter_upwards [H] with x hx
  exact hx.congr (integrand_congr h hg x)

lemma integrable_iff {f g : G → ℂ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) (x : G) :
    Integrable (fun y => f y * g (y⁻¹ * x)) μ ↔ (ab f ⋆ₘₗ[μ] ab g) x < ∞ := by
  have hm : StronglyMeasurable (fun y => f y * g (y⁻¹ * x)) :=
    hf.mul (hg.comp_measurable (by fun_prop))
  simp only [Integrable, hm.aestronglyMeasurable, true_and, HasFiniteIntegral, mlconvolution_def, ab,
    enorm_mul]

lemma enorm_conv_le (f g : G → ℂ) (x : G) : ‖conv μ f g x‖ₑ ≤ (ab f ⋆ₘₗ[μ] ab g) x := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  simp only [mlconvolution_def, ab, enorm_mul]

lemma conv_sm {f g : G → ℂ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (conv μ f g) := by
  have h : StronglyMeasurable (fun z : G × G => f z.2 * g (z.2⁻¹ * z.1)) :=
    (hf.comp_measurable measurable_snd).mul (hg.comp_measurable (by fun_prop))
  exact h.integral_prod_right'

lemma ab_ofReal (f : G → ℂ) : ab (fun y => (‖f y‖ : ℂ)) = ab f := by
  ext x
  simp only [ab]
  rw [← ofReal_norm, Complex.norm_real, norm_norm, ofReal_norm]

/-- The definition of the statement and the version for nonnegative functions agree. -/
lemma bdd_iff (hp : 1 ≤ p) {f : G → ℂ} (hf : StronglyMeasurable f) (C : ℝ≥0) :
    BoundedBy μ p f C ↔ BE μ p (ab f) C := by
  have hF : StronglyMeasurable (fun y => (‖f y‖ : ℂ)) := Complex.continuous_ofReal.comp_stronglyMeasurable hf.norm
  constructor
  · intro H g hg hgf
    have hfin := ae_fin hp hg.aemeasurable hgf
    set g' : G → ℂ := fun x => ((g x).toReal : ℂ) with hg'
    have hgm : StronglyMeasurable g' := by
      refine Measurable.stronglyMeasurable ?_
      fun_prop
    have hab : ab g' =ᵐ[μ] g := by
      filter_upwards [hfin] with x hx
      simp only [ab, hg']
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hx.ne]
    have hnorm : eLpNorm g' p μ = eLpNorm g p μ := by
      refine eLpNorm_congr_enorm_ae ?_
      filter_upwards [hab] with x hx
      simpa [ab] using hx
    obtain ⟨h1, h2⟩ := H g' ⟨hgm.aestronglyMeasurable, by rwa [hnorm]⟩
    rw [hnorm] at h2
    refine le_trans (le_of_eq ?_) h2
    refine eLpNorm_congr_enorm_ae ?_
    filter_upwards [h1] with x hx
    have e1 : (ab f ⋆ₘₗ[μ] g) x = (ab f ⋆ₘₗ[μ] ab g') x :=
      le_antisymm (lconv_mono (EventuallyLE.refl _ _) hab.symm.le x)
        (lconv_mono (EventuallyLE.refl _ _) hab.le x)
    have e2 : (fun y => (‖f y‖ : ℂ) * g' (y⁻¹ * x))
        = fun y => ((‖f y‖ * (g (y⁻¹ * x)).toReal : ℝ) : ℂ) := by
      ext y; simp [hg']
    rw [enorm_eq_self, e1]
    simp only [conv]
    rw [e2] at hx ⊢
    have hx' : Integrable (fun y => ‖f y‖ * (g (y⁻¹ * x)).toReal) μ := by simpa using hx.re
    have hnn : 0 ≤ᵐ[μ] fun y => ‖f y‖ * (g (y⁻¹ * x)).toReal := .of_forall fun y => by positivity
    rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg_of_ae hnn), ofReal_integral_eq_lintegral_ofReal hx' hnn]
    simp only [mlconvolution_def, ab, hg']
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← ofReal_norm (Complex.ofReal _),
      Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  · intro H g hg
    set g0 := hg.1.mk g with hg0
    have hgm : StronglyMeasurable g0 := hg.1.stronglyMeasurable_mk
    have hgg : g =ᵐ[μ] g0 := hg.1.ae_eq_mk
    have hn : eLpNorm (ab g0) p μ = eLpNorm g p μ := by
      refine eLpNorm_congr_enorm_ae ?_
      filter_upwards [hgg] with x hx
      simp [ab, hx]
    have h1 := H (ab g0) (ab_meas hgm) (by rw [hn]; exact hg.2)
    rw [hn] at h1
    have h2 := ae_fin hp (measurable_mlconvolution μ (ab_meas hf) (ab_meas hgm)).aemeasurable
      (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.2))
    constructor
    · refine ConvExists.congr (EventuallyEq.refl _ _) hgg.symm ?_
      filter_upwards [h2] with x hx
      rwa [integrable_iff hF hgm, ab_ofReal]
    · rw [conv_congr (EventuallyEq.refl _ _) hgg]
      refine (eLpNorm_mono_enorm_ae (.of_forall fun x => ?_)).trans h1
      have := enorm_conv_le (μ := μ) (fun y => (‖f y‖ : ℂ)) g0 x
      rwa [ab_ofReal] at this

lemma lconv_fin [NeZero μ] (hp : 1 ≤ p) {F H : G → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H) {C D : ℝ≥0}
    (h : BE μ p F C) (h' : BE μ p H D) : ∀ᵐ x ∂μ, (F ⋆ₘₗ[μ] H) x < ∞ :=
  (h.mul h' hF hH).ae_lt_top hp (measurable_mlconvolution μ hF hH)

lemma conv_exists [NeZero μ] (hp : 1 ≤ p) {f h : G → ℂ} (hf : StronglyMeasurable f)
    (hh : StronglyMeasurable h) {C D : ℝ≥0} (H : BE μ p (ab f) C) (H' : BE μ p (ab h) D) :
    ConvExists μ f h := by
  filter_upwards [lconv_fin hp (ab_meas hf) (ab_meas hh) H H'] with x hx
  exact (integrable_iff hf hh x).2 hx

lemma BE.conv {f h : G → ℂ} (hf : StronglyMeasurable f)
    (hh : StronglyMeasurable h) {C D : ℝ≥0} (H : BE μ p (ab f) C) (H' : BE μ p (ab h) D) :
    BE μ p (ab (conv μ f h)) (C * D) :=
  (H.mul H' (ab_meas hf) (ab_meas hh)).mono (.of_forall fun x => enorm_conv_le f h x)

lemma conv_add_right {f g h : G → ℂ} (h1 : ConvExists μ f g) (h2 : ConvExists μ f h) :
    OMA.S_mo_75496_c2.conv μ f (g + h) =ᵐ[μ]
      OMA.S_mo_75496_c2.conv μ f g + OMA.S_mo_75496_c2.conv μ f h := by
  filter_upwards [h1, h2] with x hx hy
  simp only [OMA.S_mo_75496_c2.conv, Pi.add_apply, mul_add]
  exact integral_add hx hy

lemma conv_add_left {f g h : G → ℂ} (h1 : ConvExists μ f h) (h2 : ConvExists μ g h) :
    OMA.S_mo_75496_c2.conv μ (f + g) h =ᵐ[μ]
      OMA.S_mo_75496_c2.conv μ f h + OMA.S_mo_75496_c2.conv μ g h := by
  filter_upwards [h1, h2] with x hx hy
  simp only [OMA.S_mo_75496_c2.conv, Pi.add_apply, add_mul]
  exact integral_add hx hy

lemma conv_assoc' {f g h : G → ℂ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hh : StronglyMeasurable h) (H : ∀ᵐ x ∂μ, (ab f ⋆ₘₗ[μ] (ab g ⋆ₘₗ[μ] ab h)) x < ∞) :
    OMA.S_mo_75496_c2.conv μ (OMA.S_mo_75496_c2.conv μ f g) h =ᵐ[μ]
      OMA.S_mo_75496_c2.conv μ f (OMA.S_mo_75496_c2.conv μ g h) := by
  filter_upwards [H] with x hx
  simp only [OMA.S_mo_75496_c2.conv]
  have hsm : StronglyMeasurable (fun q : G × G => f q.2 * g (q.2⁻¹ * q.1) * h (q.1⁻¹ * x)) :=
    ((hf.comp_measurable measurable_snd).mul (hg.comp_measurable (by fun_prop))).mul
      (hh.comp_measurable (by fun_prop))
  have hint : Integrable (fun q : G × G => f q.2 * g (q.2⁻¹ * q.1) * h (q.1⁻¹ * x)) (μ.prod μ) := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsm.enorm.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq ?_) hx
    rw [mlconvolution_assoc (ab_meas hf) (ab_meas hg) (ab_meas hh)]
    rw [mlconvolution_def]
    refine lintegral_congr fun z => ?_
    simp only [mlconvolution_def, enorm_mul]
    rw [← lintegral_mul_const _ (by
      have := ab_meas hf; have := ab_meas hg; fun_prop)]
    rfl
  calc ∫ z, (∫ y, f y * g (y⁻¹ * z) ∂μ) * h (z⁻¹ * x) ∂μ
      = ∫ z, ∫ y, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ z, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ y, f y * ∫ w, g w * h (w⁻¹ * (y⁻¹ * x)) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [mul_assoc]
        rw [integral_const_mul]
        congr 1
        rw [← integral_mul_left_eq_self _ y]
        simp [mul_assoc]

end

section
variable [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant]
  {p : ℝ≥0∞}

/-- The classes `f` for which `T_f` is bounded, as a subspace. -/
noncomputable def subm (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant] (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Submodule ℂ (G →ₘ[μ] ℂ) where
  carrier := {f | ∃ C, BE μ p (ab f) C}
  zero_mem' := by
    refine ⟨0, BE.zero.mono ?_⟩
    filter_upwards [AEEqFun.coeFn_zero (α := G) (β := ℂ) (μ := μ)] with x hx
    simp [ab, hx]
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, (hC.add hp hD (ab_meas f.stronglyMeasurable) (ab_meas g.stronglyMeasurable)).mono ?_⟩
    filter_upwards [AEEqFun.coeFn_add f g] with x hx
    simp only [ab, hx, Pi.add_apply]
    exact enorm_add_le _ _
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨‖c‖₊ * C, (hC.smul (ab_meas f.stronglyMeasurable) ‖c‖₊).mono ?_⟩
    filter_upwards [AEEqFun.coeFn_smul c f] with x hx
    simp only [ab, hx, Pi.smul_apply, enorm_smul]
    rfl

/-- The algebra. -/
def Alg (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant] (p : ℝ≥0∞) (hp : 1 ≤ p) : Type :=
  ↥(subm μ p hp)

variable {hp : 1 ≤ p}

noncomputable instance : AddCommGroup (Alg μ p hp) := inferInstanceAs (AddCommGroup ↥(subm μ p hp))
noncomputable instance : Module ℂ (Alg μ p hp) := inferInstanceAs (Module ℂ ↥(subm μ p hp))

/-- The inclusion. -/
noncomputable def inc : Alg μ p hp →ₗ[ℂ] (G →ₘ[μ] ℂ) := (subm μ p hp).subtype

lemma inc_inj : Function.Injective (inc : Alg μ p hp →ₗ[ℂ] (G →ₘ[μ] ℂ)) := Subtype.val_injective

lemma inc_mem (a : Alg μ p hp) : ∃ C, BE μ p (ab (inc a)) C := a.2

lemma sm (a : Alg μ p hp) : StronglyMeasurable (inc a : G → ℂ) := AEEqFun.stronglyMeasurable _

lemma abm (a : Alg μ p hp) : Measurable (ab (inc a)) := ab_meas (sm a)

/-- The operator norm. -/
noncomputable def nrm (a : Alg μ p hp) : ℝ≥0 := sInf {C | BE μ p (ab (inc a)) C}

lemma nrm_spec (a : Alg μ p hp) : BE μ p (ab (inc a)) (nrm a) := BE.sInf (inc_mem a)

lemma nrm_le {a : Alg μ p hp} {C : ℝ≥0} (h : BE μ p (ab (inc a)) C) : nrm a ≤ C := csInf_le' h

noncomputable instance : Norm (Alg μ p hp) := ⟨fun a => (nrm a : ℝ)⟩

lemma norm_def (a : Alg μ p hp) : ‖a‖ = (nrm a : ℝ) := rfl

lemma nrm_smul_le (c : ℂ) (a : Alg μ p hp) : nrm (c • a) ≤ ‖c‖₊ * nrm a := by
  refine nrm_le (((nrm_spec a).smul (abm a) ‖c‖₊).mono ?_)
  rw [map_smul]
  filter_upwards [AEEqFun.coeFn_smul c (inc a)] with x hx
  simp only [ab, hx, Pi.smul_apply, enorm_smul]
  rfl

lemma core [NeZero μ] : NormedSpace.Core ℂ (Alg μ p hp) where
  norm_nonneg a := (nrm a).2
  norm_smul c a := by
    rw [norm_def, norm_def]
    have h1 : nrm (c • a) = ‖c‖₊ * nrm a := by
      refine le_antisymm (nrm_smul_le c a) ?_
      by_cases hc : c = 0
      · simp [hc]
      · have h := nrm_smul_le c⁻¹ (c • a)
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul, nnnorm_inv] at h
        calc ‖c‖₊ * nrm a ≤ ‖c‖₊ * (‖c‖₊⁻¹ * nrm (c • a)) := by gcongr
          _ = nrm (c • a) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by simpa using hc), one_mul]
    rw [h1]
    push_cast
    rfl
  norm_triangle a b := by
    rw [norm_def, norm_def, norm_def]
    have : nrm (a + b) ≤ nrm a + nrm b := by
      refine nrm_le (((nrm_spec a).add hp (nrm_spec b) (abm a) (abm b)).mono ?_)
      rw [map_add]
      filter_upwards [AEEqFun.coeFn_add (inc a) (inc b)] with x hx
      simp only [ab, hx, Pi.add_apply]
      exact enorm_add_le _ _
    exact_mod_cast this
  norm_eq_zero_iff a := by
    rw [norm_def]
    constructor
    · intro h
      have h0 : nrm a = 0 := by exact_mod_cast h
      have h1 := nrm_spec a
      rw [h0] at h1
      have h2 := h1.eq_zero hp (abm a)
      apply inc_inj
      rw [map_zero]
      refine AEEqFun.ext ?_
      filter_upwards [h2, AEEqFun.coeFn_zero (α := G) (β := ℂ) (μ := μ)] with x hx hy
      rw [hy]
      simpa [ab] using hx
    · rintro rfl
      have : nrm (0 : Alg μ p hp) ≤ 0 := by
        refine nrm_le (BE.zero.mono ?_)
        rw [map_zero]
        filter_upwards [AEEqFun.coeFn_zero (α := G) (β := ℂ) (μ := μ)] with x hx
        simp [ab, hx]
      simpa using this

noncomputable instance [NeZero μ] : NormedAddCommGroup (Alg μ p hp) := NormedAddCommGroup.ofCore core

noncomputable instance instSpace [NeZero μ] : NormedSpace ℂ (Alg μ p hp) := NormedSpace.ofCore core

noncomputable instance : Mul (Alg μ p hp) :=
  ⟨fun a b => ⟨AEEqFun.mk (conv μ (inc a) (inc b)) (conv_sm (sm a) (sm b)).aestronglyMeasurable,
    ⟨nrm a * nrm b, (BE.conv (sm a) (sm b) (nrm_spec a) (nrm_spec b)).mono (by
      filter_upwards [AEEqFun.coeFn_mk (conv μ (inc a) (inc b))
        (conv_sm (sm a) (sm b)).aestronglyMeasurable] with x hx
      simp only [ab, hx]; exact le_rfl)⟩⟩⟩

lemma mul_ae (a b : Alg μ p hp) : (inc (a * b) : G → ℂ) =ᵐ[μ] conv μ (inc a) (inc b) :=
  AEEqFun.coeFn_mk (conv μ (inc a) (inc b)) (conv_sm (sm a) (sm b)).aestronglyMeasurable

lemma add_ae (a b : Alg μ p hp) : (inc (a + b) : G → ℂ) =ᵐ[μ] (inc a : G → ℂ) + inc b := by
  rw [map_add]; exact AEEqFun.coeFn_add _ _

lemma sub_ae (a b : Alg μ p hp) : ∀ᵐ x ∂μ, (inc (a - b) : G → ℂ) x = inc a x - inc b x := by
  rw [map_sub]; exact AEEqFun.coeFn_sub _ _

lemma smul_ae (c : ℂ) (a : Alg μ p hp) : (inc (c • a) : G → ℂ) =ᵐ[μ] c • (inc a : G → ℂ) := by
  rw [map_smul]; exact AEEqFun.coeFn_smul _ _

lemma alg_ext {a b : Alg μ p hp} (h : (inc a : G → ℂ) =ᵐ[μ] inc b) : a = b := inc_inj (AEEqFun.ext h)

lemma cex [NeZero μ] (a b : Alg μ p hp) : ConvExists μ (inc a) (inc b) :=
  conv_exists hp (sm a) (sm b) (nrm_spec a) (nrm_spec b)

lemma nrm_mul (a b : Alg μ p hp) : nrm (a * b) ≤ nrm a * nrm b := by
  refine nrm_le ((BE.conv (sm a) (sm b) (nrm_spec a) (nrm_spec b)).mono ?_)
  filter_upwards [mul_ae a b] with x hx
  simp only [ab, hx]; exact le_rfl

lemma mul_add' [NeZero μ] (a b c : Alg μ p hp) : a * (b + c) = a * b + a * c := by
  apply alg_ext
  refine (mul_ae _ _).trans ?_
  rw [conv_congr (EventuallyEq.refl _ _) (add_ae b c)]
  refine (conv_add_right (cex a b) (cex a c)).trans ?_
  exact ((mul_ae a b).symm.add (mul_ae a c).symm).trans (add_ae _ _).symm

lemma add_mul' [NeZero μ] (a b c : Alg μ p hp) : (a + b) * c = a * c + b * c := by
  apply alg_ext
  refine (mul_ae _ _).trans ?_
  rw [conv_congr (add_ae a b) (EventuallyEq.refl _ _)]
  refine (conv_add_left (cex a c) (cex b c)).trans ?_
  exact ((mul_ae a c).symm.add (mul_ae b c).symm).trans (add_ae _ _).symm

lemma mul_assoc'' [NeZero μ] (a b c : Alg μ p hp) : a * b * c = a * (b * c) := by
  apply alg_ext
  refine (mul_ae _ _).trans ?_
  rw [conv_congr (mul_ae a b) (EventuallyEq.refl _ _)]
  refine EventuallyEq.trans ?_ (mul_ae _ _).symm
  rw [conv_congr (EventuallyEq.refl _ _) (mul_ae b c)]
  exact conv_assoc' (sm a) (sm b) (sm c)
    (lconv_fin hp (abm a) (measurable_mlconvolution μ (abm b) (abm c)) (nrm_spec a)
      ((nrm_spec b).mul (nrm_spec c) (abm b) (abm c)))

lemma smul_mul' (c : ℂ) (a b : Alg μ p hp) : (c • a) * b = c • (a * b) := by
  apply alg_ext
  refine (mul_ae _ _).trans ?_
  rw [conv_congr (smul_ae c a) (EventuallyEq.refl _ _)]
  refine EventuallyEq.trans ?_ (smul_ae _ _).symm
  filter_upwards [mul_ae a b] with x hx
  rw [Pi.smul_apply, hx]
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

lemma mul_smul' (c : ℂ) (a b : Alg μ p hp) : a * (c • b) = c • (a * b) := by
  apply alg_ext
  refine (mul_ae _ _).trans ?_
  rw [conv_congr (EventuallyEq.refl _ _) (smul_ae c b)]
  refine EventuallyEq.trans ?_ (smul_ae _ _).symm
  filter_upwards [mul_ae a b] with x hx
  rw [Pi.smul_apply, hx]
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul _ _

noncomputable instance instRing [NeZero μ] : NonUnitalNormedRing (Alg μ p hp) :=
  { (inferInstance : NormedAddCommGroup (Alg μ p hp)) with
    mul := (· * ·)
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := fun a => by
      have h := add_mul' (0 : Alg μ p hp) 0 a
      rw [add_zero] at h
      exact left_eq_add.1 h
    mul_zero := fun a => by
      have h := mul_add' a (0 : Alg μ p hp) 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    mul_assoc := mul_assoc''
    norm_mul_le := fun a b => by
      rw [norm_def, norm_def, norm_def]
      exact_mod_cast nrm_mul a b }

lemma sum_ae (u : ℕ → Alg μ p hp) (n : ℕ) :
    (inc (∑ i ∈ Finset.range n, u i) : G → ℂ) =ᵐ[μ] fun x => ∑ i ∈ Finset.range n, inc (u i) x := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, map_zero]
    exact AEEqFun.coeFn_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [add_ae (∑ i ∈ Finset.range n, u i) (u n), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_range_succ]

instance instComplete [NeZero μ] : CompleteSpace (Alg μ p hp) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  have hs : Summable fun n => nrm (u n) := by
    simpa only [norm_def, NNReal.summable_coe] using hu
  have hT := BE.tsum hp (fun n => nrm_spec (u n)) (fun n => abm (u n)) hs
  have hTm : Measurable fun x => ∑' n, ab (inc (u n)) x := Measurable.tsum fun n => abm (u n)
  have hfin := hT.ae_lt_top hp hTm
  have hsum : ∀ᵐ x ∂μ, Summable fun n => inc (u n) x := by
    filter_upwards [hfin] with x hx
    exact Summable.of_enorm hx.ne
  set s : G → ℂ := fun x => ∑' n, inc (u n) x with hsdef
  have hsm : AEStronglyMeasurable s μ := by
    have h1 : ∀ n, AEStronglyMeasurable (fun x => ∑ i ∈ Finset.range n, (inc (u i) : G → ℂ) x) μ := fun n =>
      (Finset.stronglyMeasurable_fun_sum _ fun i _ => sm (u i)).aestronglyMeasurable
    have h2 : ∀ᵐ x ∂μ, Tendsto (fun n => ∑ i ∈ Finset.range n, (inc (u i) : G → ℂ) x) atTop (nhds (s x)) := by
      filter_upwards [hsum] with x hx
      exact hx.hasSum.tendsto_sum_nat
    exact aestronglyMeasurable_of_tendsto_ae atTop h1 h2
  have htail : ∀ n, ∀ᵐ x ∂μ, ‖s x - ∑ i ∈ Finset.range n, inc (u i) x‖ₑ
      ≤ ∑' k, ab (inc (u (k + n))) x := by
    intro n
    filter_upwards [hsum] with x hx
    rw [hsdef]
    simp only
    rw [← hx.sum_add_tsum_nat_add n, add_sub_cancel_left]
    exact enorm_tsum_le_tsum_enorm
  have hmk : (AEEqFun.mk s hsm : G → ℂ) =ᵐ[μ] s := AEEqFun.coeFn_mk _ _
  have hmem : ∃ C, BE μ p (ab (AEEqFun.mk s hsm : G → ℂ)) C := by
    have hmk' : ∀ᵐ x ∂μ, (AEEqFun.mk s hsm : G → ℂ) x = s x := hmk
    have hle : ∀ᵐ x ∂μ, ab (AEEqFun.mk s hsm : G → ℂ) x ≤ ∑' n, ab (inc (u n)) x := by
      have t0 := htail 0
      filter_upwards [hmk', t0] with x h1 h2
      simp only [ab, h1]
      simpa [ab] using h2
    exact ⟨_, hT.mono hle⟩
  obtain ⟨a, ha⟩ : ∃ a : Alg μ p hp, inc a = AEEqFun.mk s hsm := ⟨⟨_, hmem⟩, rfl⟩
  refine ⟨a, ?_⟩
  · have hinc : ∀ᵐ x ∂μ, (inc a : G → ℂ) x = s x := by rw [ha]; exact hmk
    have key : ∀ n, nrm (a - ∑ i ∈ Finset.range n, u i) ≤ ∑' k, nrm (u (k + n)) := by
      intro n
      have hs' : Summable fun k => nrm (u (k + n)) := 
        (NNReal.summable_nat_add_iff (f := fun m => nrm (u m)) n).2 hs
      have hT' : BE μ p (fun x => ∑' k, ab (inc (u (k + n))) x) (∑' k, nrm (u (k + n))) :=
        BE.tsum hp (F := fun k => ab (inc (u (k + n)))) (C := fun k => nrm (u (k + n)))
          (fun k => nrm_spec (u (k + n))) (fun k => abm (u (k + n))) hs'
      apply nrm_le
      have g1 := sub_ae a (∑ i ∈ Finset.range n, u i)
      have g2 : ∀ᵐ x ∂μ, (inc (∑ i ∈ Finset.range n, u i) : G → ℂ) x
          = ∑ i ∈ Finset.range n, inc (u i) x := sum_ae u n
      have g3 : ∀ᵐ x ∂μ, ab (inc (a - ∑ i ∈ Finset.range n, u i)) x ≤ ∑' k, ab (inc (u (k + n))) x := by
        filter_upwards [g1, hinc, g2, htail n] with x h1 h2 h3 h4
        simp only [ab, h1, h2, h3]
        exact h4
      exact hT'.mono g3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => ((∑' k, nrm (u (k + n)) : ℝ≥0) : ℝ)) atTop (nhds 0) := by
      have h1 := NNReal.tendsto_coe.2 (NNReal.tendsto_sum_nat_add fun n => nrm (u n))
      rwa [NNReal.coe_zero] at h1
    have hk : ∀ n, ‖(∑ i ∈ Finset.range n, u i) - a‖ ≤ ((∑' k, nrm (u (k + n)) : ℝ≥0) : ℝ) := by
      intro n
      rw [norm_sub_rev, norm_def]
      exact NNReal.coe_le_coe.2 (key n)
    exact squeeze_zero (fun n => norm_nonneg _) hk h0

/-- The result for a general group. -/
theorem general [NeZero μ] (hp : 1 ≤ p) :
    ∃ (B : Type) (_ : NonUnitalNormedRing B) (_ : NormedSpace ℂ B) (_ : IsScalarTower ℂ B B)
      (_ : SMulCommClass ℂ B B) (_ : CompleteSpace B) (ι : B →ₗ[ℂ] (G →ₘ[μ] ℂ)),
      Function.Injective ι ∧
      Set.range ι = {f : G →ₘ[μ] ℂ | ∃ C : ℝ≥0, BoundedBy μ p f C} ∧
      (∀ a b : B, ConvExists μ (ι a) (ι b) ∧ ι (a * b) =ᵐ[μ] conv μ (ι a) (ι b)) ∧
      ∀ a : B, IsLeast {C : ℝ≥0 | BoundedBy μ p (ι a) C} ‖a‖₊ := by
  have i1 : IsScalarTower ℂ (Alg μ p hp) (Alg μ p hp) := ⟨fun c a b => smul_mul' c a b⟩
  have i2 : SMulCommClass ℂ (Alg μ p hp) (Alg μ p hp) := ⟨fun c a b => (mul_smul' c a b).symm⟩
  have h1 : ∀ a b : Alg μ p hp, ConvExists μ (inc a) (inc b) ∧ inc (a * b) =ᵐ[μ] conv μ (inc a) (inc b) :=
    fun a b => ⟨cex a b, mul_ae a b⟩
  have h2 : ∀ a : Alg μ p hp, IsLeast {C : ℝ≥0 | BoundedBy μ p (inc a) C} ‖a‖₊ := fun a =>
    ⟨(bdd_iff hp (sm a) _).2 (nrm_spec a), fun C hC => nrm_le ((bdd_iff hp (sm a) C).1 hC)⟩
  have h3 : Set.range (inc : Alg μ p hp →ₗ[ℂ] (G →ₘ[μ] ℂ))
      = {f : G →ₘ[μ] ℂ | ∃ C : ℝ≥0, BoundedBy μ p f C} := by
    ext f
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨nrm a, (bdd_iff hp (sm a) _).2 (nrm_spec a)⟩
    · rintro ⟨C, hC⟩
      exact ⟨⟨f, C, (bdd_iff hp f.stronglyMeasurable C).1 hC⟩, rfl⟩
  exact ⟨Alg μ p hp, instRing, instSpace, i1, i2, instComplete, inc, inc_inj, h3, h1, h2⟩

end

end OMA.P_mo_75496_c2

theorem OMA.solution : type_of% @OMA.S_mo_75496_c2.main := by
  intro _ _ μ _ p hp
  have hce := Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)
  have : SecondCountableTopology SL(2, ℝ) := by
    have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
    exact hce.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace SL(2, ℝ) := by
    have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
    exact hce.locallyCompactSpace
  exact OMA.P_mo_75496_c2.general hp
