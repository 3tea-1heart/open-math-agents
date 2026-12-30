import OMAReductions.R_wpc_restriction_conjecture_R3

/-
部分证明改编自 OpenAI 的 Local smoothing for the Euclidean wave equation，
来源 https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI
Apache-2.0。已裁剪依赖并按本题的假设调整表述。
-/
noncomputable section

section
open _root_.MeasureTheory FourierTransform
open scoped Real
namespace OAI.Analysis.Fourier.Wave
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
end OAI.Analysis.Fourier.Wave
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace OAI.Analysis.Fourier.LocalSmoothing
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x
end OAI.Analysis.Fourier.LocalSmoothing
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace OAI.Analysis.Fourier.Restriction
def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val
def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
namespace OAI.Analysis.Fourier.Restriction
instance sphereMeasure_isFinite (n : ℕ) : IsFiniteMeasure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  infer_instance
theorem norm_spherical_character {n : ℕ} (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]
theorem norm_spherical_integrand {n : ℕ} (g : Space n → ℂ) (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ = ‖g ω‖ := by
  rw [norm_mul, norm_spherical_character, one_mul]
theorem spherical_integrand_integrable {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply hg.norm.mono'
  · have hchar : Continuous (fun ω : Space n ↦
        Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))) := by fun_prop
    exact hchar.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun ω ↦ (norm_spherical_integrand g x ω).le
theorem norm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      ∫ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        norm_integral_le_integral_norm _
    _ = ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by simp only [norm_spherical_integrand]
theorem continuous_sphericalExtension {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) : Continuous (OAI.Analysis.Fourier.Restriction.sphericalExtension g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖g ω‖)
  · exact Eventually.of_forall fun z ↦ (spherical_integrand_integrable hg z).aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦
      Eventually.of_forall fun ω ↦ (norm_spherical_integrand g z ω).le
  · exact hg.norm
  · exact Eventually.of_forall fun ω ↦ Continuous.tendsto (by fun_prop) x
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure X} {f : X → E}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul]
  have h : (1 / p) * p = 1 := by field_simp
  rw [h, ENNReal.rpow_one]
end OAI.Analysis.Fourier.BochnerRiesz
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Filter
open scoped ENNReal Topology
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_le_of_tendsto_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ) (hlim : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ B := by
  have he (j : ℕ) : (∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    rw [← eLpNorm_rpow_eq_lintegral hp (hf j)]
    exact ENNReal.rpow_le_rpow (hb j) hp.le
  have H : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    calc
      _ = ∫⁻ x, liminf (fun j ↦ ‖f j x‖ₑ ^ p) atTop ∂μ := by
        apply lintegral_congr
        intro x
        have ht : Tendsto (fun j ↦ ‖f j x‖ₑ ^ p) atTop (𝓝 (‖g x‖ₑ ^ p)) :=
          ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
            (continuous_enorm.continuousAt.tendsto.comp (hlim x))
        exact ht.liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) atTop :=
        lintegral_liminf_le' (fun j ↦ (hf j).enorm.pow_const p)
      _ ≤ B ^ p := liminf_le_of_frequently_le (Frequently.of_forall he)
  rw [← eLpNorm_rpow_eq_lintegral hp hg] at H
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
end OAI.Analysis.Fourier.BochnerRiesz
end

section
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.BochnerRiesz
def complexDualityPartner (p : ℝ) (z : ℂ) : ℂ := ‖z‖ ^ (p - 2) • star z
theorem measurable_complexDualityPartner (p : ℝ) : Measurable (complexDualityPartner p) := by
  unfold complexDualityPartner
  fun_prop
theorem norm_complexDualityPartner {p : ℝ} (hp : 1 < p) (z : ℂ) :
    ‖complexDualityPartner p z‖ = ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    _ = ‖z‖ ^ (p - 2) * ‖z‖ := by
      simp only [complexDualityPartner, norm_smul, norm_star, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    _ = ‖z‖ ^ (p - 2) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖z‖ ^ (p - 1) := by rw [← Real.rpow_add hn]; congr 1 ; ring
theorem complexDualityPartner_mul {p : ℝ} (hp : 1 < p) (z : ℂ) :
    complexDualityPartner p z * z = Complex.ofReal (‖z‖ ^ p) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [complexDualityPartner, Complex.real_smul, mul_assoc]
  change Complex.ofReal (‖z‖ ^ (p - 2)) * (star z * z) = _
  rw [show star z * z = Complex.ofReal (‖z‖ ^ 2) by simpa using Complex.conj_mul' z,
    ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hn]
  congr 1
  norm_num
theorem aestronglyMeasurable_complexDualityPartner {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (p : ℝ) :
    AEStronglyMeasurable (fun x ↦ complexDualityPartner p (f x)) μ :=
  ((measurable_complexDualityPartner p).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
theorem eLpNorm_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun x ↦ complexDualityPartner p (f x)) (ENNReal.ofReal (p / (p - 1))) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) := by
  have he : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
  rw [← he, ← eLpNorm_norm_rpow f (show 0 < p - 1 by linarith)]
  rw [← eLpNorm_norm (fun x ↦ complexDualityPartner p (f x))]
  congr 1
  funext x
  exact norm_complexDualityPartner hp (f x)
end OAI.Analysis.Fourier.BochnerRiesz
end

section
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem enorm_integral_mul_le_eLpNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖∫ x, f x * g x ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have := hpq.ennrealOfReal
  calc
    _ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun x ↦ f x * g x) 1 μ := (eLpNorm_one_eq_lintegral_enorm).symm
    _ ≤ _ := by
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def] using
        (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := 1) hg hf)
theorem enorm_integral_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ‖∫ x, complexDualityPartner p (f x) * f x ∂μ‖ₑ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hi : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simp_rw [complexDualityPartner_mul hp]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x ↦ by positivity))]
  rw [eLpNorm_rpow_eq_lintegral hp0 hf.aestronglyMeasurable]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
theorem eLpNorm_le_of_integral_mul_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) {A : ℝ≥0∞}
    (hbound : ∀ g : X → ℂ, MemLp g (ENNReal.ofReal (p / (p - 1))) μ →
      ‖∫ x, g x * f x ∂μ‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ A := by
  by_cases hAt : A = ⊤
  · simp [hAt]
  let N := eLpNorm f (ENNReal.ofReal p) μ
  have hNt : N ≠ ⊤ := hf.2.ne
  by_cases hN0 : N = 0
  · change N ≤ A
    simp [hN0]
  have hNpos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  have hpartner : MemLp (fun x ↦ complexDualityPartner p (f x))
      (ENNReal.ofReal (p / (p - 1))) μ := by
    refine ⟨aestronglyMeasurable_complexDualityPartner hf.1 p, ?_⟩
    rw [eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp]
    exact (ENNReal.rpow_ne_top_of_nonneg (by linarith) hf.2.ne).lt_top
  have H := hbound (fun x ↦ complexDualityPartner p (f x)) hpartner
  rw [enorm_integral_complexDualityPartner μ hp hf,
    eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp] at H
  change N ^ p ≤ A * N ^ (p - 1) at H
  have Hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hAt (ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt)) H
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at Hr
  have he : N.toReal ^ p = N.toReal * N.toReal ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [he] at Hr
  have Hfinal : N.toReal ≤ A.toReal := by
    by_contra h
    have Hpos := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (Real.rpow_pos_of_pos hNpos (p - 1))
    nlinarith
  exact (ENNReal.toReal_le_toReal hNt hAt).mp Hfinal
end OAI.Analysis.Fourier.BochnerRiesz
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_star {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) =
      ∫ x, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * f x := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  change (starRingEnd ℂ) (∫ x, Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * star (f x)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]
theorem integral_sphericalExtension_pairing {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    ∫ x, f x * OAI.Analysis.Fourier.Restriction.sphericalExtension g x =
      ∫ ω, g ω * star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  have hi : Integrable (fun z : Space n × Space n ↦
      f z.1 * (Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ)) * g z.2))
      (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ x, ∫ ω, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]
    _ = ∫ ω, (∫ x, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [angularFourier_star, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_of_integrable_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {A : ℝ≥0∞}
    (hbound : ∀ g : Space n → ℂ, Integrable g →
      MemLp g (ENNReal.ofReal (p / (p - 1))) volume →
      ‖∫ x, g x * f x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ A := by
  classical
  let u (j : ℕ) : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator f
  have hu (j : ℕ) : AEStronglyMeasurable (u j) volume :=
    hf.indicator measurableSet_ball
  have hum (j : ℕ) : MemLp (u j) (ENNReal.ofReal p) volume := by
    have htop := memLp_top_of_bound (hu j) M (Eventually.of_forall (fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ)
      · simpa [u, hx] using hM x
      · have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
        simpa [u, hx] using hM0))
    exact htop.mono_exponent_of_measure_support_ne_top
      (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [u, hx])
      (measure_ball_lt_top.ne) le_top
  have hub (j : ℕ) : eLpNorm (u j) (ENNReal.ofReal p) volume ≤ A := by
    apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_integral_mul_bound volume hp (hum j)
    intro g hg
    let v : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator g
    have hv : MemLp v (ENNReal.ofReal (p / (p - 1))) volume :=
      hg.indicator measurableSet_ball
    have hv1 : Integrable v := by
      apply memLp_one_iff_integrable.mp
      apply hv.mono_exponent_of_measure_support_ne_top
        (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [v, hx])
        (measure_ball_lt_top.ne)
      have hq : 1 ≤ p / (p - 1) := by
        apply (le_div_iff₀ (by linarith : 0 < p - 1)).mpr
        linarith
      exact_mod_cast ENNReal.ofReal_le_ofReal hq
    have he : (fun x ↦ g x * u j x) = fun x ↦ v x * f x := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) <;> simp [u, v, hx]
    rw [he]
    exact (hbound v hv1 hv).trans
      (mul_le_mul le_rfl (eLpNorm_indicator_le g) zero_le zero_le)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise volume hu hf ?_ (by linarith) hub
  intro x
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop J] with j hj
  have hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hJ.trans_le (Nat.cast_le.mpr hj)
  simp [u, hx]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem sphericalExtension_bound_of_restriction {n : ℕ} {p : ℝ} (hp : 1 < p)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hrestriction : ∀ f : Space n → ℂ, Integrable f →
      MemLp f (ENNReal.ofReal (p / (p - 1))) volume →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume)
    {g : Space n → ℂ} (hg : MemLp g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    MemLp (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hgp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    memLp_one_iff_integrable.mp (hg.mono_exponent hgp)
  have hEg : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension g) volume :=
    (continuous_sphericalExtension hgi).aestronglyMeasurable
  have H : eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
      C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_le_of_integrable_pairing hp hEg (norm_sphericalExtension_le g)
    intro f hfi hfp
    have hfs : Integrable (fun x ↦ star (f x)) := by
      exact memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hfi).star
    have hfsp : MemLp (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume := hfp.star
    have hr := hrestriction (fun x ↦ star (f x)) hfs hfsp
    have hrm : MemLp (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
        (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
      ⟨by
        unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
        have hc : Continuous (fun w : Space n => ∫ x, Complex.exp (-Complex.I * (inner ℝ x w : ℂ)) * star (f x)) := by
          apply continuous_iff_continuousAt.mpr
          intro x
          apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖star (f y)‖)
          · filter_upwards with w
            exact (show Continuous (fun y : Space n => Complex.exp (-Complex.I * (inner ℝ y w : ℂ))) by fun_prop).aestronglyMeasurable.mul hfs.1
          · filter_upwards with w
            filter_upwards with y
            simp [Complex.norm_exp]
          · exact hfs.norm
          · filter_upwards with y
            exact (show Continuous (fun w : Space n => Complex.exp (-Complex.I * (inner ℝ y w : ℂ)) * star (f y)) by fun_prop).continuousAt
        exact hc.aestronglyMeasurable, hr.trans_lt (ENNReal.mul_lt_top hCt.lt_top hfsp.2)⟩
    rw [integral_sphericalExtension_pairing hfi hgi]
    have hpq : p.HolderConjugate (p / (p - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    calc
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
        OAI.Analysis.Fourier.BochnerRiesz.enorm_integral_mul_le_eLpNorm (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg.aestronglyMeasurable
          hrm.star.aestronglyMeasurable hpq
      _ = eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        rw [show (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω)) =
          star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x))) from rfl, eLpNorm_star]
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          (C * eLpNorm (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume) := by
        exact mul_le_mul le_rfl hr zero_le zero_le
      _ = (C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) *
          eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume := by
        rw [show (fun x ↦ star (f x)) = star f from rfl, eLpNorm_star]
        simp only [mul_left_comm, mul_assoc]
  exact ⟨⟨hEg, H.trans_lt (ENNReal.mul_lt_top hCt.lt_top hg.2)⟩, H⟩
end OAI.Analysis.Fourier.Restriction
end

open MeasureTheory OAI.Analysis.Fourier.Restriction
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R3.H4 := by
  intro hglo n hn p hp
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : 2 * (n : ℝ) < p * ((n : ℝ) - 1) :=
    (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp hp
  have hp1 : 1 < p := by
    by_contra! h
    nlinarith
  have hq1 : 1 ≤ p / (p - 1) :=
    (le_div_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
  have hq : p / (p - 1) < 2 * (n : ℝ) / (n + 1) := by
    apply (div_lt_div_iff₀ (by linarith : 0 < p - 1) (by positivity : (0 : ℝ) < n + 1)).mpr
    nlinarith
  obtain ⟨C, hC, H⟩ := hglo n hn _ hq1 hq
  let B := sphereMeasure n Set.univ ^ (1 / p)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_lt_top _ _).ne
  refine ⟨(C * B).toReal + 1, by positivity, ?_⟩
  intro g hg
  change MemLp g ⊤ (sphereMeasure n) at hg
  have hgp : MemLp g (.ofReal p) (sphereMeasure n) := hg.mono_exponent le_top
  have h1 := (sphericalExtension_bound_of_restriction hp1 hC (fun f hf _ => H f hf) hgp).2
  have h2 : eLpNorm g (.ofReal p) (sphereMeasure n) ≤ eLpNorm g ⊤ (sphereMeasure n) * B := by
    simpa [B, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_top : ENNReal.ofReal p ≤ ⊤) hg.aestronglyMeasurable
  have h3 : C * B ≤ ENNReal.ofReal ((C * B).toReal + 1) := by
    exact (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC hB)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  refine h1.trans ((mul_le_mul' le_rfl h2).trans ?_)
  rw [mul_comm (eLpNorm g ⊤ _), ← mul_assoc]
  exact mul_le_mul' h3 le_rfl
