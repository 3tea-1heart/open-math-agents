import OMAStatements.S_mo_253709
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
open MeasureTheory ProbabilityTheory Real WithLp Module
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_253709

namespace OMA_Helpers
open Set Function
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def gaussC (E : Type*) [AddCommGroup E] [Module ℝ E] : ℝ :=
  ((Real.pi / (1 / 2)) ^ ((finrank ℝ E : ℝ) / 2))⁻¹

private lemma gaussC_pos : 0 < gaussC E := by
  unfold gaussC
  exact inv_pos.mpr (rpow_pos_of_pos (by positivity [pi_pos]) _)

private lemma density :
    stdGaussian E = (volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (gaussC E * exp (-(1/2) * ‖x‖^2))) := by
  let d : E → ℝ := fun x => gaussC E * exp (-(1/2) * ‖x‖^2)
  change stdGaussian E = volume.withDensity (fun x => ENNReal.ofReal (d x))
  have hd : Continuous d := by unfold d; fun_prop
  have hd₀ (x : E) : 0 ≤ d x := mul_nonneg gaussC_pos.le (exp_pos _).le
  have hi : Integrable d volume := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (1/2 : ℂ)) (by norm_num) 0 (0 : E)
    have he (x : E) : -(1/2 : ℂ) * (‖x‖ : ℂ)^2 + (0 : ℂ) * (inner ℝ (0 : E) x : ℂ) =
        ((-(1/2) * ‖x‖^2 : ℝ) : ℂ) := by push_cast; ring
    simp_rw [he] at hc
    exact (by simpa only [d, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re] using
      (Complex.reCLM.integrable_comp hc).const_mul (gaussC E))
  let ν := (volume : Measure E).withDensity (fun x => ENNReal.ofReal (d x))
  let : IsFiniteMeasure ν := ⟨by
    simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi.lintegral_lt_top⟩
  change stdGaussian E = ν
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_apply]
  have hν : ν = volume.withDensity (fun x => (↑(d x).toNNReal : ℝ≥0∞)) := rfl
  rw [hν, integral_withDensity_eq_integral_smul hd.measurable.real_toNNReal]
  simp only [NNReal.smul_def, coe_toNNReal _ (hd₀ _), Complex.real_smul, d,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_assoc]
  rw [integral_const_mul]
  simp_rw [← Complex.exp_add, real_inner_comm t]
  rw [show (fun x : E => Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ)^2 + (inner ℝ t x : ℂ) * Complex.I)) =
      (fun x : E => Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ)^2 + Complex.I * (inner ℝ t x : ℂ))) by
    funext; rw [mul_comm _ Complex.I]]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num : 0 < (1/2 : ℂ).re)]
  have he : (Complex.I ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * (1 / 2))) = -(‖t‖ : ℂ)^2 / 2 := by
    rw [Complex.I_sq]; ring
  rw [he, ← mul_assoc, gaussC, Complex.ofReal_inv]
  rw [show ((Real.pi : ℂ) / (1 / 2)) ^ ((finrank ℝ E : ℂ) / 2) =
      (((Real.pi / (1 / 2)) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) by
    rw [Complex.ofReal_cpow (by positivity [pi_pos])]
    push_cast
    rfl]
  rw [inv_mul_cancel₀, one_mul]
  exact_mod_cast (rpow_pos_of_pos (show 0 < Real.pi / (1/2) by positivity [pi_pos])
    ((finrank ℝ E : ℝ) / 2)).ne'

private lemma radialMom (q : ℕ) :
    (∫ x, ‖x‖ ^ (2*q) ∂stdGaussian E) ≤
      ((finrank ℝ E : ℝ) + 2*((q-1 : ℕ) : ℝ))^q := by
  by_cases hn : Nontrivial E
  · let : Nontrivial E := hn
    let d := finrank ℝ E
    have hd : 0 < d := finrank_pos
    let D : ℝ := d
    have hD : 0 < D := by dsimp [D]; exact_mod_cast hd
    let C : ℝ := gaussC E * D * (volume : Measure E).real (Metric.ball 0 1)
    have exactMom (k : ℕ) :
        (∫ x, ‖x‖ ^ (2*k) ∂stdGaussian E) =
          C * ((1/2 : ℝ) ^ (-(D + 2*k)/2) * (1/2) * Gamma ((D+2*k)/2)) := by
      rw [density]
      change (∫ x, ‖x‖ ^ (2*k) ∂volume.withDensity
        (fun x : E => (↑(gaussC E * exp (-(1/2) * ‖x‖^2)).toNNReal : ℝ≥0∞))) = _
      rw [integral_withDensity_eq_integral_smul (by fun_prop)]
      simp only [NNReal.smul_def, coe_toNNReal _ (mul_nonneg gaussC_pos.le (exp_pos _).le),
        smul_eq_mul, mul_assoc]
      rw [integral_const_mul, integral_fun_norm_addHaar _ (fun r : ℝ => exp (-(1/2)*r^2) * r^(2*k))]
      simp only [nsmul_eq_mul, smul_eq_mul]
      change gaussC E * (D * ((volume : Measure E).real (Metric.ball 0 1) *
        ∫ r in Ioi (0 : ℝ), r^(d-1) * (exp (-(1/2)*r^2) * r^(2*k)))) = _
      have hR : (∫ r in Ioi (0 : ℝ), r^(d-1) * (exp (-(1/2)*r^2) * r^(2*k))) =
          ∫ r in Ioi (0 : ℝ), r^(D+2*k-1) * exp (-(1/2)*r^(2:ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        have hr' : 0 < r := hr
        rw [rpow_two, show D+2*k-1 = ((d-1+2*k : ℕ) : ℝ) by
          simp [D, Nat.cast_sub hd, Nat.cast_add, Nat.cast_mul]; ring,
          rpow_natCast, pow_add]
        ring
      rw [hR, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith : -1 < D + 2*k - 1)
        (by norm_num)]
      rw [sub_add_cancel]
      unfold C
      ring
    have recMom (k : ℕ) : (∫ x, ‖x‖ ^ (2*(k+1)) ∂stdGaussian E) =
        (D+2*k) * (∫ x, ‖x‖ ^ (2*k) ∂stdGaussian E) := by
      rw [exactMom, exactMom]
      push_cast
      rw [show (D + 2 * ((k : ℝ) + 1)) / 2 = (D+2*k)/2 + 1 by ring,
        Gamma_add_one (by positivity),
        show -(D + 2 * ((k : ℝ) + 1)) / 2 = -(D+2*k)/2 + (-1) by ring,
        rpow_add (by norm_num : 0 < (1/2 : ℝ)), rpow_neg_one]
      norm_num
      ring
    change _ ≤ (D + 2*((q-1 : ℕ) : ℝ))^q
    induction q with
    | zero => simp
    | succ k ih =>
      rw [recMom, pow_succ]
      have hdk : 0 ≤ D + 2 * (k : ℝ) := by positivity
      simp only [Nat.add_sub_cancel]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (ih.trans (pow_le_pow_left₀ (by positivity) ?_ _)) hdk
      gcongr
      omega
  · let : Subsingleton E := not_nontrivial_iff_subsingleton.mp hn
    cases q with
    | zero => simp
    | succ q =>
      have hz (x : E) : ‖x‖ = 0 := by rw [Subsingleton.elim x (0 : E), norm_zero]
      simp_rw [hz, zero_pow (by omega : 2 * (q+1) ≠ 0)]
      simpa using (show 0 ≤ ((finrank ℝ E : ℝ) + 2*(q : ℝ))^(q+1) by positivity)

private lemma normMoment (q : ℕ) :
    (∫ x, ‖x‖ ^ (2*q) ∂stdGaussian E) ≤
      (sqrt ((finrank ℝ E : ℝ) + 2*q))^(2*q) := by
  rw [pow_mul, sq_sqrt (by positivity)]
  refine (radialMom q).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  gcongr
  omega

private lemma projectionMoment (B : E →L[ℝ] ℝ) (q : ℕ) :
    (∫ x, |B x|^(2*q) ∂stdGaussian E) ≤ (‖B‖ * sqrt (2*q : ℝ))^(2*q) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : Measure.map B (stdGaussian E) = Measure.map (fun r : ℝ => ‖B‖ * r) (stdGaussian ℝ) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_eq_charFunDual_smul,charFunDual_stdGaussian,
      charFun_map_mul,charFun_stdGaussian,norm_smul,norm_mul,norm_norm,mul_comm ‖t‖]
  rw [← integral_map B.continuous.measurable.aemeasurable (by fun_prop :
      AEStronglyMeasurable (fun r : ℝ => |r|^(2*q)) _), hm,
      integral_map (by fun_prop : AEMeasurable (fun r : ℝ => ‖B‖ * r) _)
        (by fun_prop : AEStronglyMeasurable (fun r : ℝ => |r|^(2*q)) _)]
  simp_rw [abs_mul, abs_of_nonneg (norm_nonneg B), mul_pow]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_mul, sq_sqrt (by positivity)]
  refine (radialMom (E := ℝ) q).trans ?_
  simp only [finrank_self, Nat.cast_one]
  cases q with
  | zero => simp
  | succ q =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

private noncomputable def turn (t : ℝ) (z : E × E) : E × E :=
  (cos t • z.1 + sin t • z.2, -sin t • z.1 + cos t • z.2)

private lemma turn_norm_sq (t : ℝ) (z : E × E) :
    ‖(turn t z).1‖^2 + ‖(turn t z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, turn, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination
    (inner ℝ z.1 z.1 + inner ℝ z.2 z.2) * sin_sq_add_cos_sq t

private noncomputable def turnIso (t : ℝ) : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) := by
  let R : WithLp 2 (E × E) →ₗᵢ[ℝ] WithLp 2 (E × E) := {
    toFun := fun z => toLp 2 (turn t z.ofLp)
    map_add' := by
      intro x y
      change toLp 2 (turn t (x.ofLp + y.ofLp)) =
        toLp 2 (turn t x.ofLp + turn t y.ofLp)
      congr 1
      apply Prod.ext <;> simp only [turn, Prod.fst_add, Prod.snd_add, smul_add] <;> abel
    map_smul' := by
      intro c x
      change toLp 2 (turn t (c • x.ofLp)) = toLp 2 (c • turn t x.ofLp)
      congr 1
      apply Prod.ext <;> simp only [turn, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul] <;>
        rw [mul_comm c, mul_comm c]
    norm_map' := fun z => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2]
      exact turn_norm_sq t z.ofLp }
  exact LinearIsometryEquiv.ofSurjective R (LinearMap.injective_iff_surjective.mp R.injective)

private lemma turnLaw (t : ℝ) :
    MeasurePreserving (turn t : E × E → E × E)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  let : CompleteSpace (WithLp 2 (E × E)) := FiniteDimensional.complete ℝ _
  let ν := (stdGaussian E).prod (stdGaussian E)
  let e := MeasurableEquiv.toLp 2 (E × E)
  have he : MeasurePreserving e ν (stdGaussian (WithLp 2 (E × E))) := by
    refine ⟨e.measurable, Measure.ext_of_charFun ?_⟩
    funext z
    rw [show (⇑e : E × E → WithLp 2 (E × E)) = toLp 2 from rfl, charFun_prod]
    simp only [charFun_stdGaussian, ← Complex.ofReal_pow]
    rw [← Complex.exp_add, prod_norm_sq_eq_of_L2]
    congr 1
    change -((‖z.ofLp.1‖^2 : ℝ) : ℂ)/2 + -((‖z.ofLp.2‖^2 : ℝ) : ℂ)/2 =
      -((‖z.ofLp.1‖^2 + ‖z.ofLp.2‖^2 : ℝ) : ℂ)/2
    push_cast
    ring
  have hr : MeasurePreserving (turnIso t : WithLp 2 (E × E) → WithLp 2 (E × E))
      (stdGaussian (WithLp 2 (E × E))) (stdGaussian (WithLp 2 (E × E))) :=
    ⟨(turnIso t).continuous.measurable, stdGaussian_map _⟩
  exact he.symm.comp (hr.comp he)

private lemma moment_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℕ} (hp : 0 < p) (hf : MemLp f (p : ℝ≥0∞) μ)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, |f x|^p ∂μ) ≤ R^p ↔ eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal R := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hi : 0 ≤ ∫ x, |f x|^p ∂μ := integral_nonneg (fun _ => by positivity)
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp [hp.ne']) (by simp)]
  simp only [ENNReal.toReal_natCast, norm_eq_abs, rpow_natCast,
    ENNReal.ofReal_le_ofReal_iff hR]
  rw [← rpow_le_rpow_iff hi (pow_nonneg hR _) (inv_pos.mpr hp'),
    ← rpow_natCast_mul hR, mul_inv_cancel₀ hp'.ne', rpow_one]

private lemma affineMoment [CompleteSpace E] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (q : ℕ) (hq : 0 < q) :
    Integrable (fun x : E => (a + b*‖x‖)^(2*q)) (stdGaussian E) ∧
    (∫ x : E, (a + b*‖x‖)^(2*q) ∂stdGaussian E) ≤
      (a + b*sqrt ((finrank ℝ E : ℝ) + 2*q))^(2*q) := by
  let p := 2*q
  have hp : 0 < p := by omega
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  let μ := stdGaussian E
  let r : E → ℝ := fun x => ‖x‖
  let c : E → ℝ := fun _ => a
  let R := sqrt ((finrank ℝ E : ℝ) + 2*q)
  have hr : MemLp r (p : ℝ≥0∞) μ :=
    (IsGaussian.memLp_id μ _ (by simp)).norm
  have hc : MemLp c (p : ℝ≥0∞) μ := memLp_const _
  have hs : MemLp (c + b • r) (p : ℝ≥0∞) μ := hc.add (hr.const_smul b)
  have hab (x : E) : 0 ≤ (c + b • r) x := add_nonneg ha (mul_nonneg hb (norm_nonneg _))
  have hR : 0 ≤ R := sqrt_nonneg _
  have hLp := (moment_iff hp hr hR).mp (by simpa [r] using normMoment (E := E) q)
  have hh : eLpNorm (c + b • r) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (a + b*R) := by
    refine (eLpNorm_add_le hc.aestronglyMeasurable (hr.const_smul b).aestronglyMeasurable hp').trans ?_
    rw [eLpNorm_const_smul, show eLpNorm c (p : ℝ≥0∞) μ = ENNReal.ofReal a by
      rw [eLpNorm_const' _ (by simp [hp.ne']) (by simp)]
      simp [enorm_eq_ofReal ha],
      enorm_eq_ofReal hb, ENNReal.ofReal_add ha (mul_nonneg hb hR), ENNReal.ofReal_mul hb]
    gcongr
  have hi := hs.integrable_norm_pow'
  have hj := (moment_iff hp hs (add_nonneg ha (mul_nonneg hb hR))).mpr hh
  simp only [norm_eq_abs, abs_of_nonneg (hab _)] at hi hj
  exact ⟨hi, hj⟩

private noncomputable def quad (g : E → E) (x : E) : ℝ := inner ℝ x (g x)

private lemma norm_g {g : E → E} {c : ℝ≥0} (hg : LipschitzWith c g) (x : E) :
    ‖g x‖ ≤ ‖g 0‖ + c * ‖x‖ := by
  have h := hg.dist_le_mul x 0
  rw [dist_zero_right, dist_eq_norm] at h
  have ht := norm_add_le (g x - g 0) (g 0)
  rw [sub_add_cancel] at ht
  linarith

private lemma quadDiff {g : E → E} {c : ℝ≥0} (hg : LipschitzWith c g) (x y : E) :
    |quad g x - quad g y| ≤ (‖g 0‖ + c * (‖x‖ + ‖y‖)) * ‖x-y‖ := by
  rw [show quad g x - quad g y = inner ℝ (x-y) (g x) + inner ℝ y (g x-g y) by
    simp only [quad, inner_sub_left, inner_sub_right]; ring]
  have hl := hg.dist_le_mul x y
  simp only [dist_eq_norm] at hl
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ ‖x-y‖ * ‖g x‖ + ‖y‖ * ‖g x-g y‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖x-y‖ * (‖g 0‖ + c * ‖x‖) + ‖y‖ * (c * ‖x-y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_g hg x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
    _ = _ := by ring

private lemma quadFDeriv {g : E → E} {c : ℝ≥0} (hg : LipschitzWith c g)
    {x : E} (hx : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (quad g) x ∧ ‖fderiv ℝ (quad g) x‖ ≤ ‖g 0‖ + 2*c*‖x‖ := by
  have hd := (hasFDerivAt_id x).inner ℝ hx.hasFDerivAt
  change HasFDerivAt (quad g) _ x at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, norm_eq_abs]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ ‖x‖ * ‖fderiv ℝ g x v‖ + ‖v‖ * ‖g x‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖x‖ * ((c : ℝ) * ‖v‖) + ‖v‖ * (‖g 0‖ + c*‖x‖) := by
      gcongr
      · exact ((fderiv ℝ g x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hg) (norm_nonneg _))
      · exact norm_g hg x
    _ = _ := by ring

private lemma quadMemLp [CompleteSpace E] {g : E → E} {c : ℝ≥0} (hg : LipschitzWith c g)
    (p : ℕ) : MemLp (quad g) (p : ℝ≥0∞) (stdGaussian E) := by
  let μ := stdGaussian E
  have h1 : MemLp (fun x : E => ‖x‖) (p : ℝ≥0∞) μ :=
    (IsGaussian.memLp_id μ _ (by simp)).norm
  have h2 : MemLp (fun x : E => ‖x‖^2) (p : ℝ≥0∞) μ := by
    have hh := (IsGaussian.memLp_id μ ((p : ℝ≥0∞) * 2) (ENNReal.mul_ne_top (by simp) (by simp))).norm_rpow_div 2
    simpa [ENNReal.mul_div_cancel_right, rpow_two] using hh
  refine ((h1.const_mul ‖g 0‖).add (h2.const_mul (c : ℝ))).mono' ?_ (ae_of_all _ ?_)
  · exact (show Continuous (quad g) from continuous_id.inner hg.continuous).aestronglyMeasurable
  · intro x
    simp only [norm_eq_abs, quad, Pi.add_apply]
    calc
      _ ≤ ‖x‖ * ‖g x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖g 0‖ + c * ‖x‖) := mul_le_mul_of_nonneg_left (norm_g hg x) (norm_nonneg _)
      _ = _ := by ring

private lemma turn_path_lipschitz (z : E × E) :
    LipschitzWith (‖z.1‖₊ + ‖z.2‖₊) (fun t => (turn t z).1) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm, show (turn t z).1 - (turn s z).1 =
      (cos t - cos s) • z.1 + (sin t - sin s) • z.2 by
    simp only [turn, sub_smul]; abel]
  have hc := lipschitzWith_cos.dist_le_mul t s
  have hs := lipschitzWith_sin.dist_le_mul t s
  simp only [dist_eq, NNReal.coe_one, one_mul] at hc hs
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ dist t s * ‖z.1‖ + dist t s * ‖z.2‖ := by
      simp only [norm_smul, norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _ = _ := by simp only [NNReal.coe_add, coe_nnnorm]; ring

private lemma turn_norm_le (z : E × E) (t : ℝ) : ‖(turn t z).1‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  unfold turn
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_eq_abs]
  exact add_le_add ((mul_le_mul_of_nonneg_right (abs_cos_le_one t) (norm_nonneg _)).trans_eq (one_mul _))
    ((mul_le_mul_of_nonneg_right (abs_sin_le_one t) (norm_nonneg _)).trans_eq (one_mul _))

private lemma quadPathAC {g : E → E} {c : ℝ≥0} (hg : LipschitzWith c g) (z : E × E) (T : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => quad g (turn t z).1) 0 T := by
  let R := ‖z.1‖₊ + ‖z.2‖₊
  suffices hh : LipschitzWith ((‖g 0‖₊ + 2*c*R)*R) (fun t => quad g (turn t z).1) from
    hh.lipschitzOnWith.absolutelyContinuousOnInterval
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [dist_eq]
  have hl := (turn_path_lipschitz z).dist_le_mul t s
  rw [dist_eq_norm] at hl
  have ht := turn_norm_le z t
  have hs := turn_norm_le z s
  calc
    _ ≤ _ := quadDiff hg _ _
    _ ≤ (‖g 0‖ + 2*c*(R : ℝ)) * ((R : ℝ) * dist t s) := by
      apply mul_le_mul _ hl (norm_nonneg _) (by positivity)
      simp only [R, NNReal.coe_add, coe_nnnorm]
      linarith [mul_le_mul_of_nonneg_left (add_le_add ht hs) c.coe_nonneg]
    _ = _ := by push_cast; ring

private lemma turnHasDeriv (z : E × E) (t : ℝ) :
    HasDerivAt (fun s => (turn s z).1) (turn t z).2 t :=
  ((hasDerivAt_cos t).smul_const z.1).add ((hasDerivAt_sin t).smul_const z.2)

private noncomputable def flow (h : E → ℝ) (z : E × E) : ℝ := fderiv ℝ h z.1 z.2

private lemma flowMeas (h : E → ℝ) : Measurable (flow h) := by
  exact ((continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (E →L[ℝ] ℝ) × E => z.1 z.2)).measurable).comp
    (((measurable_fderiv ℝ h).comp measurable_fst).prodMk measurable_snd)

private lemma gaussian_diff {g : E → E} {c : ℝ≥0} (hg : LipschitzWith c g) :
    ∀ᵐ x ∂stdGaussian E, DifferentiableAt ℝ g x := by
  rw [density]
  exact (withDensity_absolutelyContinuous _ _).ae_le hg.ae_differentiableAt

private lemma flowMoment [CompleteSpace E] {g : E → E} {c : ℝ≥0}
    (hg : LipschitzWith c g) (q : ℕ) (hq : 0 < q) :
    let μ := stdGaussian E
    let P := μ.prod μ
    let H := fun z : E × E => |flow (quad g) z|^(2*q)
    let R := sqrt (2*q : ℝ) *
      (‖g 0‖ + 2*(c:ℝ)*sqrt ((finrank ℝ E : ℝ) + 2*q))
    Integrable H P ∧ (∫ z, H z ∂P) ≤ R^(2*q) := by
  dsimp only
  let μ := stdGaussian E
  let D := fun x => fderiv ℝ (quad g) x
  let p := 2*q
  let H : E × E → ℝ := fun z => |D z.1 z.2|^p
  let C := sqrt (2*q : ℝ)
  let b : E → ℝ := fun x => ‖g 0‖ + 2*c*‖x‖
  have hD : ∀ᵐ x ∂μ, ‖D x‖ ≤ b x := by
    filter_upwards [gaussian_diff hg] with x hx using (quadFDeriv hg hx).2
  obtain ⟨hb, hb'⟩ := affineMoment (E := E) ‖g 0‖ (2*c) (norm_nonneg _) (by positivity) q hq
  have hH : Measurable H := (flowMeas (quad g)).abs.pow_const _
  have hx (x : E) : Integrable (fun y => H (x,y)) μ := by
    have hn : MemLp (fun y : E => ‖y‖) (p : ℝ≥0∞) μ :=
      (IsGaussian.memLp_id μ _ (by simp)).norm
    have hgLp := (hn.const_mul ‖D x‖).mono'
      (D x).continuous.aestronglyMeasurable
      (ae_of_all _ fun y => (D x).le_opNorm y)
    simpa only [norm_eq_abs] using hgLp.integrable_norm_pow'
  have hB : Integrable (fun x => C^p * (b x)^p) μ := hb.const_mul _
  have hI : ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂μ) ≤ C^p * (b x)^p := by
    filter_upwards [hD] with x hx'
    refine (projectionMoment (D x) q).trans ?_
    dsimp only [p]
    rw [mul_pow, mul_comm (C ^ (2*q))]
    gcongr
  have houter : Integrable (fun x => ∫ y, H (x,y) ∂μ) μ := by
    refine hB.mono' hH.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [hI] with x h
    have hh : 0 ≤ ∫ y, H (x,y) ∂μ := integral_nonneg (by intro y; dsimp [H]; positivity)
    simpa only [norm_eq_abs, abs_of_nonneg hh] using h
  have hProd : Integrable H (μ.prod μ) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨ae_of_all _ hx, ?_⟩
    convert houter using 1
    ext x
    congr 1
    ext y
    exact abs_of_nonneg (pow_nonneg (abs_nonneg _) _)
  change Integrable H (μ.prod μ) ∧ _
  refine ⟨hProd, ?_⟩
  change (∫ z, H z ∂μ.prod μ) ≤ _
  rw [integral_prod H hProd]
  refine (integral_mono_ae houter hB hI).trans ?_
  change (∫ x, C^p * (b x)^p ∂μ) ≤ (C * _) ^ p
  rw [integral_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left hb' (by positivity)

private lemma centered_le_pair [CompleteSpace E] {g : E → E} {c : ℝ≥0}
    (hg : LipschitzWith c g) (q : ℕ) :
    let μ := stdGaussian E
    let h := quad g
    let p := 2*q
    (∫ x, |h x - ∫ y, h y ∂μ|^p ∂μ) ≤
      ∫ z : E × E, |h z.2 - h z.1|^p ∂μ.prod μ := by
  dsimp only
  let μ := stdGaussian E
  let h := quad g
  let p := 2*q
  have he : Even p := ⟨q, two_mul q⟩
  have hLp := quadMemLp hg p
  have hh : Integrable h μ := by simpa using (show MemLp (quad g) 1 μ by simpa using quadMemLp hg 1).integrable le_rfl
  have hpm := ((hLp.comp_snd μ).sub (hLp.comp_fst μ)).integrable_norm_pow'
  have hi : Integrable (fun z : E × E => (h z.2 - h z.1)^p) (μ.prod μ) := by
    simpa only [norm_eq_abs, he.pow_abs, Pi.sub_apply] using hpm
  change (∫ x, |h x - ∫ y, h y ∂μ|^p ∂μ) ≤ _
  change _ ≤ ∫ z : E × E, |h z.2 - h z.1|^p ∂μ.prod μ
  simp_rw [abs_sub_comm (h _) (∫ y, h y ∂μ), he.pow_abs]
  rw [integral_prod _ hi]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => he.pow_nonneg _) hi.integral_prod_left
  apply ae_of_all
  intro x
  have hxLp := hLp.sub (memLp_const (h x))
  have hxI : Integrable (fun y => (h y - h x)^p) μ := by
    simpa only [norm_eq_abs, he.pow_abs, Pi.sub_apply] using hxLp.integrable_norm_pow'
  have hj := he.convexOn_pow.map_integral_le (continuous_id.pow p).continuousOn
    isClosed_univ (ae_of_all _ fun _ => mem_univ _) (hh.sub (integrable_const (h x))) hxI
  simpa only [Pi.sub_apply, integral_sub hh (integrable_const (h x)), integral_const,
    probReal_univ, one_smul] using hj

private lemma rotationBound [CompleteSpace E] {g : E → E} {c : ℝ≥0}
    (hg : LipschitzWith c g) (q : ℕ) (hq : 0 < q) :
    let μ := stdGaussian E
    let h := quad g
    (∫ z : E × E, |h z.2 - h z.1|^(2*q) ∂μ.prod μ) ≤
      (Real.pi/2 * (sqrt (2*q : ℝ) *
        (‖g 0‖ + 2*(c:ℝ)*sqrt ((finrank ℝ E : ℝ) + 2*q))))^(2*q) := by
  dsimp only
  let μ := stdGaussian E
  let P := μ.prod μ
  let h := quad g
  let p := 2*q
  have he : Even p := ⟨q, two_mul q⟩
  let T := Real.pi/2
  have hT : 0 < T := by positivity [pi_pos]
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hν : ν.real univ = T := by simp [ν, Measure.real, volume_Ioc, hT.le]
  let H : E × E → ℝ := fun z => |flow h z|^p
  let J : ℝ × (E × E) → ℝ := fun w => H (turn w.1 w.2)
  have hturn : Continuous (fun w : ℝ × (E × E) => turn w.1 w.2) := by unfold turn; fun_prop
  have hH : Measurable H := (flowMeas h).abs.pow_const _
  have hJ : Measurable J := hH.comp hturn.measurable
  obtain ⟨hI, hM⟩ := flowMoment hg q hq
  have hIt (t : ℝ) : Integrable (fun z => J (t,z)) P :=
    ((turnLaw t).integrable_comp hH.aestronglyMeasurable).mpr hI
  have hFt (t : ℝ) : (∫ z, J (t,z) ∂P) = ∫ z, H z ∂P := by
    have hr : MeasurePreserving (turn t : E × E → E × E) P P := turnLaw t
    calc
      _ = ∫ z, H z ∂Measure.map (turn t) P :=
        (integral_map hr.measurable.aemeasurable hH.aestronglyMeasurable).symm
      _ = _ := by rw [hr.map_eq]
  have hJP : Integrable J (ν.prod P) := by
    refine (integrable_prod_iff hJ.aestronglyMeasurable).mpr ⟨ae_of_all _ hIt, ?_⟩
    simp_rw [Real.norm_eq_abs, show ∀ w, |J w| = J w from fun w => abs_of_nonneg (by
      dsimp [J, H]; positivity), hFt]
    exact integrable_const _
  have hge := gaussian_diff hg
  have hdiff : ∀ᵐ z ∂P, ∀ᵐ t ∂ν, DifferentiableAt ℝ g (turn t z).1 := by
    have hm : MeasurableSet {w : ℝ × (E × E) | DifferentiableAt ℝ g (turn w.1 w.2).1} :=
      (measurableSet_of_differentiableAt ℝ g).preimage
        (measurable_fst.comp hturn.measurable)
    apply (Measure.ae_ae_comm hm).mp
    apply ae_of_all
    intro t
    exact (measurePreserving_fst.comp (turnLaw (E := E) t)).quasiMeasurePreserving.ae hge
  have hpoint : ∀ᵐ z ∂P, |h z.2 - h z.1|^p ≤
      T^p * (T⁻¹ * ∫ t, J (t,z) ∂ν) := by
    filter_upwards [hdiff, hJP.prod_left_ae] with z hz hzI
    let path := fun t => h (turn t z).1
    let d := fun t => flow h (turn t z)
    have hdz : deriv path =ᵐ[ν] d := by
      filter_upwards [hz] with t ht
      exact ((quadFDeriv hg ht).1.hasFDerivAt.comp_hasDerivAt t (turnHasDeriv z t)).deriv
    have hAC := quadPathAC hg z T
    have hdi : Integrable d ν := hAC.intervalIntegrable_deriv.1.congr hdz
    have hFTC : (∫ t, d t ∂ν) = h z.2 - h z.1 := by
      rw [← integral_congr_ae hdz, ← intervalIntegral.integral_of_le hT.le]
      simpa only [path, T, turn, cos_zero, sin_zero, cos_pi_div_two,
        sin_pi_div_two, zero_smul, one_smul, zero_add, add_zero] using hAC.integral_deriv_eq_sub
    have hz' : IntegrableOn ((fun r : ℝ => r^p) ∘ d) (Ioc 0 T) volume := by
      change Integrable (fun t => (d t)^p) ν
      simpa only [d, J, H, he.pow_abs] using hzI
    have hj := he.convexOn_pow.map_set_average_le (continuous_id.pow p).continuousOn
      isClosed_univ (by simpa [volume_Ioc] using hT) (by simp [volume_Ioc])
      (ae_of_all _ fun _ => mem_univ _) hdi hz'
    simp only [setAverage_eq, Measure.real, volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le,
      smul_eq_mul] at hj
    change (T⁻¹ * ∫ t, d t ∂ν)^p ≤ T⁻¹ * ∫ t, (d t)^p ∂ν at hj
    rw [hFTC, mul_pow, ← he.pow_abs (h z.2 - h z.1)] at hj
    have hh := mul_le_mul_of_nonneg_left hj (pow_nonneg hT.le p)
    simpa only [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT.ne', one_pow, one_mul, J, H, d,
      he.pow_abs] using hh
  change (∫ z, |h z.2 - h z.1|^p ∂P) ≤ (T * _) ^ p
  calc
    _ ≤ ∫ z, T^p * (T⁻¹ * ∫ t, J (t,z) ∂ν) ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
        ((hJP.integral_prod_right.const_mul T⁻¹).const_mul _) hpoint
    _ = T^p * (∫ z, H z ∂P) := by
      rw [integral_const_mul, integral_const_mul, ← integral_prod_symm J hJP,
        integral_prod J hJP]
      simp_rw [hFt]
      rw [integral_const, smul_eq_mul, hν]
      field_simp
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hM (by positivity)

private lemma normVec {n : ℕ} (x : Vec n) : ‖toLp 2 x‖ = euclid n x := by
  rw [EuclideanSpace.norm_eq, euclid]
  simp only [norm_eq_abs, sq_abs]

private lemma tail {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {B : ℝ} {p : ℕ} (hu : Integrable (fun x => |u x|^p) μ)
    (hB : (∫ x, |u x|^p ∂μ) ≤ B^p) {t : ℝ} (ht : 0 < t) :
    (μ {x | t < |u x|}).toReal ≤ (B/t)^p := by
  have hh := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun x => |u x|^p) (ae_of_all _ fun _ => by positivity) hu (t^p)
  rw [div_pow, le_div_iff₀ (pow_pos ht _)]
  have hs : {x : α | t < |u x|} ⊆ {x : α | t^p ≤ |u x|^p} := fun x hx =>
    pow_le_pow_left₀ ht.le (le_of_lt hx) _
  exact (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hs))
    (pow_nonneg ht.le _)).trans (by rw [mul_comm]; exact hh.trans hB)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_253709.main := by
  intro n m A f K L hK hL hA hf
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let e := MeasurableEquiv.toLp 2 (Vec n)
  let g : E → E := fun x => toLp 2 (mul n m A (f x.ofLp))
  let C : ℝ≥0 := ⟨K*L, mul_nonneg hK hL⟩
  have hlin (y z : Vec m) :
      (fun i => mul n m A y i - mul n m A z i) = mul n m A (fun i => y i-z i) := by
    funext i
    simp [mul, mul_sub, Finset.sum_sub_distrib]
  have hg : LipschitzWith C g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (g x) (g y) ≤ (C : ℝ) * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖toLp 2 (fun i => mul n m A (f x.ofLp) i - mul n m A (f y.ofLp) i)‖ ≤
      K*L * ‖toLp 2 (fun i => x.ofLp i - y.ofLp i)‖
    rw [normVec, normVec, hlin]
    exact (hA _).trans ((mul_le_mul_of_nonneg_left (hf _ _) hK).trans_eq (by ring))
  have hg₀ : ‖g 0‖ ≤ K * euclid m (f (fun _ => 0)) := by
    change ‖toLp 2 (mul n m A (f (fun _ => 0)))‖ ≤ _
    rw [normVec]
    exact hA _
  let h := hval n m A f
  let H := quad g
  let μ := stdGaussian E
  let ν := law n
  let : IsProbabilityMeasure ν := by unfold ν law; infer_instance
  have he : MeasurePreserving e ν μ := ⟨e.measurable, map_pi_eq_stdGaussian⟩
  have hEq : H ∘ e = h := by
    funext x
    change inner ℝ (toLp 2 x : EuclideanSpace ℝ (Fin n))
      (toLp 2 (mul n m A (f x))) = hval n m A f x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [hval, dotProduct, mul_comm]
  have hmean : (∫ x, h x ∂ν) = ∫ x, H x ∂μ := by
    rw [← hEq]
    exact he.integral_comp e.measurableEmbedding H
  have hLp (p : ℕ) : MemLp H (p : ℝ≥0∞) μ := quadMemLp hg p
  have h1 : MemLp H 1 μ := by simpa using hLp 1
  have hi := h1.integrable le_rfl
  change Integrable h ν ∧ _
  refine ⟨hEq ▸ (he.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  intro q hq
  let p := 2*q
  let F : E → ℝ := fun x => |H x - ∫ y, H y ∂μ|^p
  have hF : Integrable F μ := by
    simpa only [F, Pi.sub_apply, norm_eq_abs] using
      ((hLp p).sub (memLp_const (∫ y, H y ∂μ))).integrable_norm_pow'
  have hF' : F ∘ e = fun x => |h x - ∫ y, h y ∂ν|^p := by
    funext x
    simp only [F, Function.comp_apply, hmean]
    rw [show H (e x) = h x from congrFun hEq x]
  have hpν : Integrable (fun x => |h x - ∫ y, h y ∂ν|^p) ν :=
    hF' ▸ (he.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hbound : (∫ x, |h x - ∫ y, h y ∂ν|^p ∂ν) ≤ (bound n m f K L p)^p := by
    rw [← hF']
    change (∫ x, F (e x) ∂ν) ≤ _
    rw [he.integral_comp e.measurableEmbedding F]
    refine ((centered_le_pair hg q).trans (rotationBound hg q hq)).trans ?_
    apply pow_le_pow_left₀ (by positivity [pi_pos])
    have hn : finrank ℝ E = n := finrank_euclideanSpace_fin
    rw [hn]
    simp only [bound, p, C, Nat.cast_mul, Nat.cast_ofNat]
    have hM : ‖g 0‖ + 2*(K*L)*sqrt ((n : ℝ) + 2*q) ≤
        K*(euclid m (f (fun _ => 0)) + 2*L*sqrt ((n : ℝ) + 2*q)) := by
      calc
        _ ≤ K * euclid m (f (fun _ => 0)) + 2*(K*L)*sqrt ((n : ℝ) + 2*q) :=
          add_le_add hg₀ le_rfl
        _ = _ := by ring
    change (Real.pi/2) * (sqrt (2*q : ℝ) *
      (‖g 0‖ + 2*(K*L)*sqrt ((n : ℝ) + 2*q))) ≤
      (Real.pi/2)*sqrt (2*q : ℝ)*K*
        (euclid m (f (fun _ => 0)) + 2*L*sqrt ((n : ℝ) + 2*q))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hM
      (show 0 ≤ (Real.pi/2) * sqrt (2*q : ℝ) by positivity [pi_pos])
  refine ⟨hpν, hbound, ?_⟩
  intro t ht
  exact tail hpν hbound ht
