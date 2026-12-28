import OMAReductions.R_mo_78026_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.PhaseMean (firstDirection secondDirection)
lemma realOsc_neg {n : ℕ} (τ : ℝ) (Z : Field n) :
    realOsc τ (fun p => -Z p) = fun p => -realOsc τ Z p := by
  funext p i
  simp [realOsc, QuadraticMean.realPart, oscillate]
lemma realLinearized_add_right {n : ℕ} {F X Y : RField n} {p : Base}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (v w : Base) :
    realLinearized F (fun q => X q + Y q) v w p =
      realLinearized F X v w p + realLinearized F Y v w p := by
  simp only [realLinearized, partial_add hX hY, dotProduct_add]
  ring
lemma realMetricTensor_add {n : ℕ} {F X : RField n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hX : DifferentiableAt ℝ X p) :
    realMetricTensor (fun q => F q + X q) p =
      realMetricTensor F p + realLinearizedTensor F X p + realMetricTensor X p := by
  ext i
  simp only [Pi.add_apply, realMetricTensor_apply, realLinearizedTensor_apply,
    realMetric_add hF hX]
lemma single_phase_metric_identity {n : ℕ} {F : RField n} {Z W : Field n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hZ : DifferentiableAt ℝ Z p)
    (hW : DifferentiableAt ℝ W p) (τ : ℝ) :
    realMetricTensor (fun q => F q + (realOsc τ Z q + realOsc (τ / 2) W q)) p -
        realMetricTensor F p - zeroTensor τ Z p =
      realLinearizedTensor F (realOsc τ Z) p +
      (realLinearizedTensor F (realOsc (τ / 2) W) p +
        realOsc (τ / 2) (doubleTensor τ Z) p) +
      (realLinearizedTensor (realOsc τ Z) (realOsc (τ / 2) W) p +
        realMetricTensor (realOsc (τ / 2) W) p) := by
  have hd (σ : ℝ) {A : Field n} (ha : DifferentiableAt ℝ A p) :
      DifferentiableAt ℝ (realOsc σ A) p := by
    have hO : DifferentiableAt ℝ (oscillate σ A) p := by
      unfold oscillate
      exact (unitMode_hasFDerivAt σ p).differentiableAt.smul ha
    exact ((QuadraticMean.realPartCLM n).differentiableAt).comp p hO
  have hu := hd τ hZ
  have hv := hd (τ / 2) hW
  have huv : DifferentiableAt ℝ (fun q => realOsc τ Z q + realOsc (τ / 2) W q) p := hu.add hv
  rw [realMetricTensor_add hF huv, realMetricTensor_add hu hv,
    realMetric_realOsc hZ]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, realLinearizedTensor_apply,
    realLinearized_add_right hu hv]
  ring
public def doubleCancelAmplitude {n : ℕ} (τ : ℝ) (F : RField n) (Z : Field n) (q : ℕ) : Field n :=
  modeApprox (τ / 2) (fun p => complexify (F p)) (fun _ => 0)
    (fun p => -doubleTensor τ Z p) q
public def doubleCancelField {n : ℕ} (τ : ℝ) (F : RField n) (Z : Field n) (q : ℕ) : RField n :=
  realOsc (τ / 2) (doubleCancelAmplitude τ F Z q)
theorem weighted_doubleCanceller {n : ℕ} {F : RField n} (hF : ContDiff ℝ ∞ F)
    {U : Set Base} (h : ModeDomain (fun p => complexify (F p)) U)
    {Z : Field n} {τ s K C : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s)
    (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C) (hZ : ContDiffOn ℝ ∞ Z U) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + q + 1) K)
    (hb : WeightedBound U s (m + q + 2) C Z) :
    let D := (n : ℝ) * (2 ^ (m + q + 1) * (2 * C / τ) * (2 * C / τ))
    ContDiffOn ℝ ∞ (doubleCancelField τ F Z q) U ∧
    WeightedBound U τ m (2 ^ m * (2 ^ m * (forcedModeConstant n m K q * D)))
      (doubleCancelField τ F Z q) ∧
    WeightedBound U τ m
      (2 ^ m * (2 ^ m * (fullErrorConstant n (m + q) K ^ (q + 1) *
        (τ / 2 / s) ^ (q + 1) * D)))
      (fun p => realLinearizedTensor F (doubleCancelField τ F Z q) p +
        realOsc (τ / 2) (doubleTensor τ Z) p) := by
  dsimp only
  have hdt := contDiffOn_doubleTensor h.isOpen hZ τ
  have hτ2 : 0 < τ / 2 := by positivity
  have hτ2s : τ / 2 ≤ s := by linarith
  have hbd' : WeightedBound U s (m + q + 1 + 1) C Z := by
    exact hb
  have hbd := weighted_doubleTensor h.isOpen hτ hs hτs hC hZ hbd'
  have hD : 0 ≤ (n : ℝ) * (2 ^ (m + q + 1) * (2 * C / τ) * (2 * C / τ)) := by positivity
  have hh := real_finite_forced_mode hF h hτ2 hs hτ2s hs1 hK hD hdt.neg q m hc
    (hbd.neg h.isOpen.uniqueDiffOn hdt)
  dsimp only at hh
  rcases hh with ⟨hsmooth, hbound, herror⟩
  have hFM := forcedModeConstant_nonneg n m q hK
  have hFE := fullErrorConstant_nonneg n (m + q) hK
  have hb' := hbound.enlarge_scale (by positivity) (c := 2) (by norm_num)
  have he' := herror.enlarge_scale (by positivity) (c := 2) (by norm_num)
  have heq : 2 * (τ / 2) = τ := by ring
  rw [heq] at hb' he'
  refine ⟨hsmooth, hb', ?_⟩
  apply he'.congr
  intro p hp
  simp only [doubleCancelField, doubleCancelAmplitude, realOsc_neg, sub_neg_eq_add]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.QuadraticMean (displacement realMode)
open ClosedSurfaceR4.WeightedEstimates
public def phaseCancelAmplitude {n : ℕ} (τ : ℝ) (F : RField n)
    (e : Base → Base) (A : Base → ComplexTensor) (q : ℕ) : Field n :=
  modeApprox τ (fun p => complexify (F (e p))) (fun _ => 0)
    (fun p => -coordinateTarget e A p) q
public def phaseCanceller {n : ℕ} (τ : ℝ) (F : RField n) (χ e : Base → Base)
    (A : Base → ComplexTensor) (q : ℕ) : RField n :=
  realOsc τ (phaseCancelAmplitude τ F e A q) ∘ χ
lemma contDiffOn_phaseCanceller {n : ℕ} {U V : Set Base}
    {F : RField n} {χ e : Base → Base} {A : Base → ComplexTensor}
    (h : ModeDomain (fun p => complexify (F (e p))) V)
    (hχ : ContDiffOn ℝ ∞ χ U) (hχV : Set.MapsTo χ U V)
    (he : ContDiffOn ℝ ∞ e V) (heU : Set.MapsTo e V U)
    (hA : ContDiffOn ℝ ∞ A U) (τ : ℝ) (q : ℕ) :
    ContDiffOn ℝ ∞ (phaseCanceller τ F χ e A q) U := by
  apply (contDiffOn_realOsc (contDiffOn_modeApprox τ h contDiffOn_const
    (contDiffOn_coordinateTarget h.isOpen hA he heU).neg q) τ).comp hχ hχV
lemma realLinearizedTensor_congr_left {n : ℕ} {F G X : RField n} {p : Base}
    (h : F =ᶠ[nhds p] G) : realLinearizedTensor F X p = realLinearizedTensor G X p := by
  ext i
  simp only [realLinearizedTensor_apply, realLinearized, coordDeriv, h.fderiv_eq]
theorem phaseCanceller_residual {n : ℕ} {F : RField n} {χ e : Base → Base}
    {A : Base → ComplexTensor} {p : Base} {τ : ℝ} {q : ℕ}
    (hF : DifferentiableAt ℝ F (e (χ p))) (he : DifferentiableAt ℝ e (χ p))
    (hχ : DifferentiableAt ℝ χ p) (hinv : e ∘ χ =ᶠ[nhds p] id)
    (hZ : DifferentiableAt ℝ (phaseCancelAmplitude τ F e A q) (χ p)) :
    realLinearizedTensor F (phaseCanceller τ F χ e A q) p +
      displacement τ (fun p => (χ p).1) A p =
    pullbackField χ p
      (realOsc τ (SmallModes.residual τ (fun p => complexify (F (e p)))
        (fun p => -coordinateTarget e A p) (phaseCancelAmplitude τ F e A q)) (χ p)) := by
  have hcomp : (F ∘ e) ∘ χ =ᶠ[nhds p] F := hinv.mono (fun z hz => congrArg F hz)
  have hO : DifferentiableAt ℝ (realOsc τ (phaseCancelAmplitude τ F e A q)) (χ p) := by
    exact (QuadraticMean.realPartCLM n).differentiableAt.comp (χ p)
      ((unitMode_hasFDerivAt τ (χ p)).differentiableAt.smul hZ)
  have hres := realLinearized_residual (hF.comp (χ p) he) hZ τ
    (fun p => -coordinateTarget e A p)
  have htarget : pullbackField χ p (realOsc τ (fun p => -coordinateTarget e A p) (χ p)) =
      -displacement τ (fun p => (χ p).1) A p := by
    rw [realOsc_neg, map_neg, realOsc_eq_displacement]
    change -(pullbackField χ p (realMode ((χ p).1 / τ)
      (complexPullbackField e (χ p) (A (e (χ p)))))) = -realMode ((χ p).1 / τ) (A p)
    have hpoint : e (χ p) = p := hinv.eq_of_nhds
    rw [hpoint]
    exact congrArg Neg.neg (oscillating_pullback_inverse hχ he hinv (A p) _)
  rw [← realLinearizedTensor_congr_left (X := phaseCanceller τ F χ e A q) hcomp]
  change realLinearizedTensor ((F ∘ e) ∘ χ)
    (realOsc τ (phaseCancelAmplitude τ F e A q) ∘ χ) p + _ = _
  rw [realLinearizedTensor_comp (hF.comp (χ p) he) hO hχ]
  simp only [Function.comp_def] at hres
  rw [← hres, map_sub, htarget, sub_neg_eq_add]
  rfl
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes
open ClosedSurfaceR4.QuadraticMean (zeroPair derivativeAmplitude conjugate displacement
  doublePair crossPair realMode sumDisplacement quadraticMetric quadraticMetric_expansion
  differentiableAt_displacement)
open ClosedSurfaceR4.PhaseMean (firstDirection secondDirection)
public def phaseZeroTensor {n : ℕ} (τ : ℝ) (φ : Base → ℝ) (Z : SmallModes.Field n) :
    Base → PhaseMean.Tensor :=
  fun p i => zeroPair (derivativeAmplitude τ φ Z (firstDirection i) p)
    (derivativeAmplitude τ φ Z (secondDirection i) p)
public def phaseDoubleTensor {n : ℕ} (τ : ℝ) (φ : Base → ℝ) (Z : SmallModes.Field n) :
    SmallModes.Tensor :=
  fun p i => (derivativeAmplitude τ φ Z (firstDirection i) p ⬝ᵥ
    derivativeAmplitude τ φ Z (secondDirection i) p) / 2
public def phasePlusTensor {n : ℕ} (τ : ℝ) (φ ψ : Base → ℝ) (Z W : SmallModes.Field n) :
    SmallModes.Tensor :=
  fun p i => (derivativeAmplitude τ φ Z (firstDirection i) p ⬝ᵥ
    derivativeAmplitude τ ψ W (secondDirection i) p) / 2
public def phaseMinusTensor {n : ℕ} (τ : ℝ) (φ ψ : Base → ℝ) (Z W : SmallModes.Field n) :
    SmallModes.Tensor :=
  fun p i => (derivativeAmplitude τ φ Z (firstDirection i) p ⬝ᵥ
    conjugate (derivativeAmplitude τ ψ W (secondDirection i) p)) / 2
lemma displacement_doubleTensor {n : ℕ} (τ : ℝ) (φ : Base → ℝ)
    (Z : SmallModes.Field n) (p : Base) (i : Fin 3) :
    displacement τ (fun q => 2 * φ q) (phaseDoubleTensor τ φ Z) p i =
      doublePair (φ p / τ) (derivativeAmplitude τ φ Z (firstDirection i) p)
        (derivativeAmplitude τ φ Z (secondDirection i) p) := by
  simp only [displacement, realMode, QuadraticMean.realPart, phaseDoubleTensor, Pi.smul_apply, smul_eq_mul,
    ← mul_div_assoc, Complex.div_ofNat_re, doublePair]
lemma displacement_crossTensor {n : ℕ} (τ : ℝ) (φ ψ : Base → ℝ)
    (Z W : SmallModes.Field n) (p : Base) (i : Fin 3) :
    displacement τ (fun q => φ q - ψ q) (phaseMinusTensor τ φ ψ Z W) p i +
      displacement τ (fun q => φ q + ψ q) (phasePlusTensor τ φ ψ Z W) p i =
      crossPair (φ p / τ) (ψ p / τ) (derivativeAmplitude τ φ Z (firstDirection i) p)
        (derivativeAmplitude τ ψ W (secondDirection i) p) := by
  simp only [displacement, realMode, QuadraticMean.realPart, phaseMinusTensor, phasePlusTensor,
    Pi.smul_apply, smul_eq_mul, sub_div, add_div,
    ← mul_div_assoc, Complex.div_ofNat_re, crossPair]
public def zeroPhaseSum {n : ℕ} {ι : Type*} [Fintype ι]
    (τ : ℝ) (φ : ι → Base → ℝ) (Z : ι → SmallModes.Field n) : Base → PhaseMean.Tensor :=
  fun p => ∑ i, phaseZeroTensor τ (φ i) (Z i) p
public def nonzeroPhaseSum {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (φ : ι → Base → ℝ) (Z : ι → SmallModes.Field n) : Base → PhaseMean.Tensor :=
  fun p => (∑ i, displacement τ (fun q => 2 * φ i q) (phaseDoubleTensor τ (φ i) (Z i)) p) +
    ∑ i, ∑ j ∈ Finset.univ.erase i,
      (displacement τ (fun q => φ i q - φ j q) (phaseMinusTensor τ (φ i) (φ j) (Z i) (Z j)) p +
        displacement τ (fun q => φ i q + φ j q) (phasePlusTensor τ (φ i) (φ j) (Z i) (Z j)) p)
lemma realMetric_sumDisplacement {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → Base → ℝ} {Z : ι → SmallModes.Field n} {p : Base}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) p) (hZ : ∀ i, DifferentiableAt ℝ (Z i) p) (τ : ℝ) :
    realMetricTensor (sumDisplacement τ φ Z) p = zeroPhaseSum τ φ Z p +
      nonzeroPhaseSum τ φ Z p := by
  ext k
  rw [realMetricTensor_apply]
  change quadraticMetric (sumDisplacement τ φ Z) (firstDirection k) (secondDirection k) p = _
  rw [quadraticMetric_expansion τ hφ hZ]
  simp only [zeroPhaseSum, nonzeroPhaseSum, phaseZeroTensor, QuadraticMean.meanMetric, Pi.add_apply, Finset.sum_apply,
    displacement_doubleTensor, displacement_crossTensor]
  ring
lemma realLinearized_sum_right {n : ℕ} {ι : Type*} [Fintype ι]
    (F : RField n) {X : ι → RField n} {p : Base}
    (hX : ∀ i, DifferentiableAt ℝ (X i) p) :
    realLinearizedTensor F (fun q => ∑ i, X i q) p = ∑ i, realLinearizedTensor F (X i) p := by
  ext k
  simp only [Finset.sum_apply, realLinearizedTensor_apply, realLinearized, coordDeriv,
    fderiv_fun_sum (fun i _ => hX i), sum_apply,
    dotProduct_sum, Finset.sum_add_distrib]
theorem finite_phase_metric_identity {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F V : RField n} {φ : ι → Base → ℝ} {Z : ι → SmallModes.Field n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hV : DifferentiableAt ℝ V p)
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) p) (hZ : ∀ i, DifferentiableAt ℝ (Z i) p)
    (τ : ℝ) (H : Base → PhaseMean.Tensor) :
    let U := sumDisplacement τ φ Z
    realMetricTensor (fun q => F q + (U q + V q)) p - realMetricTensor F p - H p =
      realLinearizedTensor F U p +
      (realLinearizedTensor F V p + nonzeroPhaseSum τ φ Z p) +
      (realLinearizedTensor U V p + realMetricTensor V p) +
      (zeroPhaseSum τ φ Z p - H p) := by
  dsimp only
  have hU : DifferentiableAt ℝ (sumDisplacement τ φ Z) p := by
    exact DifferentiableAt.fun_sum fun i _ => differentiableAt_displacement (hφ i) (hZ i) τ
  have hUV : DifferentiableAt ℝ (fun q => sumDisplacement τ φ Z q + V q) p := hU.add hV
  rw [realMetricTensor_add hF hUV, realMetricTensor_add hU hV,
    realMetric_sumDisplacement hφ hZ]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, realLinearizedTensor_apply, realLinearized_add_right hU hV]
  ring
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.QuadraticMean
open ClosedSurfaceR4.SmallModes (coordDeriv)
open ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.RealModes (contDiffOn_dot)
lemma contDiffOn_derivativeAmplitude {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {φ : Base → ℝ} {Z : Base → CVec n} (hφ : ContDiffOn ℝ ∞ φ U)
    (hZ : ContDiffOn ℝ ∞ Z U) (τ : ℝ) (v : Base) :
    ContDiffOn ℝ ∞ (derivativeAmplitude τ φ Z v) U := by
  have hdφ := ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU hφ v
  have hdZ := ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU hZ v
  have hc := Complex.ofRealCLM.contDiff.comp_contDiffOn hdφ
  change ContDiffOn ℝ ∞ (fun p => fderiv ℝ Z p v +
    (Complex.I / (τ : ℂ) * ((fderiv ℝ φ p v : ℝ) : ℂ)) • Z p) U
  exact hdZ.add (((contDiffOn_const (c := Complex.I / (τ : ℂ))).mul hc).smul hZ)
lemma weighted_real_complex {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {f : Base → ℝ} {s C : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) :
    WeightedBound U s m C (fun p => (f p : ℂ)) := by
  have hh := hb.linear hU hs hf Complex.ofRealCLM
  have hn : ‖Complex.ofRealCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    hh.mono_const (mul_le_of_le_one_left hC hn)
lemma weighted_derivativeAmplitude {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {φ : Base → ℝ} {Z : Base → CVec n} {τ s C P : ℝ} {m : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hφ : ContDiffOn ℝ ∞ φ U) (hZ : ContDiffOn ℝ ∞ Z U)
    (hb : WeightedBound U s (m + 1) C Z) (v : Base) (hv : ‖v‖ ≤ 1)
    (hp : WeightedBound U s m P (ClosedSurfaceR4.SmallModes.coordDeriv v φ)) :
    WeightedBound U s m ((1 + 2 ^ m * P) * C / τ) (derivativeAmplitude τ φ Z v) := by
  have hd := (hb.directional hU hs hZ v).mono_const
    (mul_le_of_le_one_left (div_nonneg hC hs.le) hv)
  have hd' := hd.mono_const (div_le_div_of_nonneg_left hC hτ hτs)
  have hdφ := ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU hφ v
  have hc := weighted_real_complex hU.uniqueDiffOn hs.le hP hdφ hp
  have hcs := Complex.ofRealCLM.contDiff.comp_contDiffOn hdφ
  have hc' := hc.const_mul hU.uniqueDiffOn hcs (Complex.I / (τ : ℂ))
  have hn : ‖Complex.I / (τ : ℂ)‖ = 1 / τ := by
    simp [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  rw [hn] at hc'
  have hcm : ContDiffOn ℝ ∞ (fun p => (Complex.I / (τ : ℂ)) * ((ClosedSurfaceR4.SmallModes.coordDeriv v φ p : ℝ) : ℂ)) U := by
    exact contDiffOn_const.mul hcs
  have hz := ClosedSurfaceR4.SmallModes.weighted_smul_field hU.uniqueDiffOn hs
    (show 0 ≤ 1 / τ * P by positivity) hC hcm hZ hc'
    (hb.mono_order (Nat.le_succ m))
  have hzs : ContDiffOn ℝ ∞
      (fun p => (Complex.I / (τ : ℂ) * ((ClosedSurfaceR4.SmallModes.coordDeriv v φ p : ℝ) : ℂ)) • Z p) U := by
    exact hcm.smul hZ
  have ha := hd'.add hU.uniqueDiffOn hs.le
    (ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU hZ v) hzs hz
  convert ha using 1 <;> first | rfl | ring
lemma weighted_halfDot {n : ℕ} {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {X Y : Base → CVec n} {s C D : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hbX : WeightedBound U s m C X) (hbY : WeightedBound U s m D Y) :
    WeightedBound U s m ((n : ℝ) * (2 ^ m * C * D)) (fun p => (X p ⬝ᵥ Y p) / 2) := by
  have hh := (hbX.dot hU hs hC hD hX hY hbY).const_mul hU (contDiffOn_dot hX hY) (1 / 2 : ℂ)
  apply (hh.congr (fun p _ => by ring)).mono_const
  simp only [norm_div, norm_one, Complex.norm_ofNat, Fintype.card_fin]
  have hn : 0 ≤ (n : ℝ) * (2 ^ m * C * D) := by positivity
  nlinarith
end ClosedSurfaceR4.QuadraticMean
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (derivativeAmplitude conjugate)
open ClosedSurfaceR4.PhaseMean (firstDirection secondDirection)
lemma contDiffOn_phasePlusTensor {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {φ ψ : Base → ℝ} {Z W : Field n} (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hW : ContDiffOn ℝ ∞ W U) (τ : ℝ) :
    ContDiffOn ℝ ∞ (phasePlusTensor τ φ ψ Z W) U := by
  apply contDiffOn_pi.mpr
  intro i
  exact (contDiffOn_dot (QuadraticMean.contDiffOn_derivativeAmplitude hU hφ hZ τ _)
    (QuadraticMean.contDiffOn_derivativeAmplitude hU hψ hW τ _)).div_const 2
lemma contDiffOn_phaseMinusTensor {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {φ ψ : Base → ℝ} {Z W : Field n} (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hW : ContDiffOn ℝ ∞ W U) (τ : ℝ) :
    ContDiffOn ℝ ∞ (phaseMinusTensor τ φ ψ Z W) U := by
  apply contDiffOn_pi.mpr
  intro i
  exact (contDiffOn_dot (QuadraticMean.contDiffOn_derivativeAmplitude hU hφ hZ τ _)
    (QuadraticMean.contDiffOn_conjugate
      (QuadraticMean.contDiffOn_derivativeAmplitude hU hψ hW τ _))).div_const 2
theorem weighted_phaseCrossTensor {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {φ ψ : Base → ℝ} {Z W : Field n} {τ s C D P : ℝ} {m : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hW : ContDiffOn ℝ ∞ W U)
    (hbZ : WeightedBound U s (m + 1) C Z) (hbW : WeightedBound U s (m + 1) D W)
    (hpφ : ∀ v, ‖v‖ ≤ 1 → WeightedBound U s m P (ClosedSurfaceR4.SmallModes.coordDeriv v φ))
    (hpψ : ∀ v, ‖v‖ ≤ 1 → WeightedBound U s m P (ClosedSurfaceR4.SmallModes.coordDeriv v ψ)) :
    let A := (1 + 2 ^ m * P) * C / τ
    let B := (1 + 2 ^ m * P) * D / τ
    WeightedBound U s m ((n : ℝ) * (2 ^ m * A * B)) (phasePlusTensor τ φ ψ Z W) ∧
      WeightedBound U s m ((n : ℝ) * (2 ^ m * A * B)) (phaseMinusTensor τ φ ψ Z W) := by
  dsimp only
  have hA : 0 ≤ (1 + 2 ^ m * P) * C / τ := by positivity
  have hB : 0 ≤ (1 + 2 ^ m * P) * D / τ := by positivity
  have hdZ (v : Base) (hv : ‖v‖ ≤ 1) := QuadraticMean.weighted_derivativeAmplitude
    hU hτ hs hτs hC hP hφ hZ hbZ v hv (hpφ v hv)
  have hdW (v : Base) (hv : ‖v‖ ≤ 1) := QuadraticMean.weighted_derivativeAmplitude
    hU hτ hs hτs hD hP hψ hW hbW v hv (hpψ v hv)
  have hsZ (v : Base) := QuadraticMean.contDiffOn_derivativeAmplitude hU hφ hZ τ v
  have hsW (v : Base) := QuadraticMean.contDiffOn_derivativeAmplitude hU hψ hW τ v
  constructor
  · apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
    · exact contDiffOn_pi.mp (contDiffOn_phasePlusTensor hU hφ hψ hZ hW τ)
    · intro i
      exact QuadraticMean.weighted_halfDot hU.uniqueDiffOn hs.le hA hB (hsZ _) (hsW _)
        (hdZ _ (norm_firstDirection i)) (hdW _ (norm_secondDirection i))
  · apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
    · exact contDiffOn_pi.mp (contDiffOn_phaseMinusTensor hU hφ hψ hZ hW τ)
    · intro i
      exact QuadraticMean.weighted_halfDot hU.uniqueDiffOn hs.le hA hB (hsZ _)
        (QuadraticMean.contDiffOn_conjugate (hsW _)) (hdZ _ (norm_firstDirection i))
        (QuadraticMean.weighted_conjugate hU.uniqueDiffOn hs hB (hsW _)
          (hdW _ (norm_secondDirection i)))
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes (Base coordDeriv)
open ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.RealModes (complexify)
open ClosedSurfaceR4.QuadraticMean (weighted_real_complex)
lemma weighted_base_fst {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {f : Base → Base} {s C : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) :
    WeightedBound U s m C (fun p => (f p).1) := by
  exact (hb.linear hU hs hf (ContinuousLinearMap.fst ℝ ℝ ℝ)).mono_const
    (mul_le_of_le_one_left hC (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
lemma weighted_base_snd {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {f : Base → Base} {s C : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) :
    WeightedBound U s m C (fun p => (f p).2) := by
  exact (hb.linear hU hs hf (ContinuousLinearMap.snd ℝ ℝ ℝ)).mono_const
    (mul_le_of_le_one_left hC (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ))
lemma weighted_complexEvaluate {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {A : Base → ComplexTensor} {v w : Base → Base} {s C D B : ℝ} {m : ℕ}
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hA : ContDiffOn ℝ ∞ A U) (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U)
    (hbA : WeightedBound U s m C A) (hbv : WeightedBound U s m D v)
    (hbw : WeightedBound U s m B w) :
    WeightedBound U s m (4 * (2 ^ m * (2 ^ m * C * D) * B))
      (fun p => complexEvaluate (A p) (v p) (w p)) := by
  have hvc := Complex.ofRealCLM.contDiff.comp_contDiffOn hv.fst
  have hvd := Complex.ofRealCLM.contDiff.comp_contDiffOn hv.snd
  have hwc := Complex.ofRealCLM.contDiff.comp_contDiffOn hw.fst
  have hwd := Complex.ofRealCLM.contDiff.comp_contDiffOn hw.snd
  have hvcB := weighted_real_complex hU hs hD hv.fst (weighted_base_fst hU hs hD hv hbv)
  have hvdB := weighted_real_complex hU hs hD hv.snd (weighted_base_snd hU hs hD hv hbv)
  have hwcB := weighted_real_complex hU hs hB hw.fst (weighted_base_fst hU hs hB hw hbw)
  have hwdB := weighted_real_complex hU hs hB hw.snd (weighted_base_snd hU hs hB hw hbw)
  have h0s := ((contDiffOn_pi.mp hA 0).mul hvc).mul hwc
  have h1s := (contDiffOn_pi.mp hA 1).mul ((hvc.mul hwd).add (hvd.mul hwc))
  have h2s := ((contDiffOn_pi.mp hA 2).mul hvd).mul hwd
  have h0 := ((hbA.component hU hs hC hA 0).mul hU hs hC hD
    (contDiffOn_pi.mp hA 0) hvc hvcB).mul hU hs (by positivity) hB
    ((contDiffOn_pi.mp hA 0).mul hvc) hwc hwcB
  have h2 := ((hbA.component hU hs hC hA 2).mul hU hs hC hD
    (contDiffOn_pi.mp hA 2) hvd hvdB).mul hU hs (by positivity) hB
    ((contDiffOn_pi.mp hA 2).mul hvd) hwd hwdB
  have h11 := hvcB.mul hU hs hD hB hvc hwd hwdB
  have h12 := hvdB.mul hU hs hD hB hvd hwc hwcB
  have h1 := (hbA.component hU hs hC hA 1).mul hU hs hC (by positivity)
    (contDiffOn_pi.mp hA 1) ((hvc.mul hwd).add (hvd.mul hwc))
    (h11.add hU hs (hvc.mul hwd) (hvd.mul hwc) h12)
  have hh := (h0.add hU hs h0s h1s h1).add hU hs (h0s.add h1s) h2s h2
  convert hh using 1 <;> first | rfl | ring
lemma weighted_complexPullbackField_apply {U : Set Base} (hU : IsOpen U)
    {A : Base → ComplexTensor} {e : Base → Base} {s C D : ℝ} {m : ℕ}
    (hs : 0 < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ContDiffOn ℝ ∞ A U) (he : ContDiffOn ℝ ∞ e U)
    (hbA : WeightedBound U s m C A)
    (hbe : ∀ v, ‖v‖ ≤ 1 → WeightedBound U s m D (coordDeriv v e)) :
    WeightedBound U s m (4 * (2 ^ m * (2 ^ m * C * D) * D))
      (fun p => complexPullbackField e p (A p)) := by
  apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
    (contDiffOn_pi.mp (contDiffOn_complexPullbackField_apply hU hA he))
  intro i
  exact weighted_complexEvaluate hU.uniqueDiffOn hs.le hC hD hD hA
    (ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU he (firstDirection i))
    (ClosedSurfaceR4.SmallModes.contDiffOn_coordDeriv_vector hU he (secondDirection i)) hbA
    (hbe _ (firstDirection_norm i)) (hbe _ (secondDirection_norm i))
lemma contDiffOn_complexify {n : ℕ} {U : Set Base} {A : Base → Fin n → ℝ}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fun p => complexify (A p)) U := by
  apply contDiffOn_pi.mpr
  intro i
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hA i)
lemma weighted_complexify {n : ℕ} {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {A : Base → Fin n → ℝ} {s C : ℝ} {m : ℕ} (hs : 0 < s) (hC : 0 ≤ C)
    (hA : ContDiffOn ℝ ∞ A U) (hb : WeightedBound U s m C A) :
    WeightedBound U s m C (fun p => complexify (A p)) := by
  apply WeightedBound.pi hU hs hC (contDiffOn_pi.mp (contDiffOn_complexify hA))
  intro i
  exact weighted_real_complex hU hs.le hC (contDiffOn_pi.mp hA i)
    (hb.component hU hs.le hC hA i)
lemma realPart_complexify {n : ℕ} (A : Fin n → ℝ) :
    QuadraticMean.realPart (complexify A) = A := by ext i; rfl
lemma contDiffOn_pullbackField_apply {U : Set Base} (hU : IsOpen U)
    {A : Base → Tensor} {e : Base → Base}
    (hA : ContDiffOn ℝ ∞ A U) (he : ContDiffOn ℝ ∞ e U) :
    ContDiffOn ℝ ∞ (fun p => pullbackField e p (A p)) U := by
  have hc := (QuadraticMean.realPartCLM 3).contDiff.comp_contDiffOn
    (contDiffOn_complexPullbackField_apply hU (contDiffOn_complexify hA) he)
  simpa only [Function.comp_def, QuadraticMean.realPartCLM_apply,
    complexPullbackField, realPart_complexPullback, realPart_complexify, pullbackField] using hc
lemma weighted_pullbackField_apply {U : Set Base} (hU : IsOpen U)
    {A : Base → Tensor} {e : Base → Base} {s C D : ℝ} {m : ℕ}
    (hs : 0 < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ContDiffOn ℝ ∞ A U) (he : ContDiffOn ℝ ∞ e U)
    (hbA : WeightedBound U s m C A)
    (hbe : ∀ v, ‖v‖ ≤ 1 → WeightedBound U s m D (coordDeriv v e)) :
    WeightedBound U s m (4 * (2 ^ m * (2 ^ m * C * D) * D))
      (fun p => pullbackField e p (A p)) := by
  have hb := weighted_complexPullbackField_apply hU hs hC hD
    (contDiffOn_complexify hA) he (weighted_complexify hU.uniqueDiffOn hs hC hA hbA) hbe
  have hr := RealModes.weighted_realPart hU.uniqueDiffOn hs.le (by positivity)
    (contDiffOn_complexPullbackField_apply hU (contDiffOn_complexify hA) he) hb
  simpa only [complexPullbackField, realPart_complexPullback, realPart_complexify, pullbackField] using hr
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes (Base coordDeriv)
open ClosedSurfaceR4.WeightedEstimates
lemma weighted_coordinateTarget {U V : Set Base} (hU : IsOpen U) (hV : IsOpen V)
    {A : Base → ComplexTensor} {e : Base → Base} {s C J D : ℝ} {m : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hA : ContDiffOn ℝ ∞ A U) (he : ContDiffOn ℝ ∞ e V) (heU : Set.MapsTo e V U)
    (hec : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ V, ‖iteratedFDerivWithin ℝ j e V p‖ ≤ J)
    (heb : ∀ v, ‖v‖ ≤ 1 → WeightedBound V s m D (coordDeriv v e))
    (hb : WeightedBound U s m C A) :
    WeightedBound V s m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) * C * J ^ m) * D) * D))
      (coordinateTarget e A) := by
  exact weighted_complexPullbackField_apply hV hs (by positivity) hD
    (hA.comp he heU) he
    (hb.comp_coordinates hV.uniqueDiffOn hU.uniqueDiffOn hs hs1 hJ hC he hA heU hec) heb
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.QuadraticMean (displacement)
theorem weighted_phaseCanceller {n : ℕ} {F : RField n} {χ e : Base → Base}
    (hFe : ContDiff ℝ ∞ (F ∘ e)) {U V : Set Base} (hU : IsOpen U)
    (h : ModeDomain (fun p => complexify (F (e p))) V)
    (hχ : ContDiffOn ℝ ∞ χ U) (he : ContDiffOn ℝ ∞ e V)
    (hχV : Set.MapsTo χ U V) (hinv : Set.EqOn (e ∘ χ) id U)
    (hF : ContDiffOn ℝ ∞ F U) {A : Base → ComplexTensor}
    {τ s K C J D : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hA : ContDiffOn ℝ ∞ (coordinateTarget e A) V) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F (e p))) V s (m + q + 1) K)
    (hb : WeightedBound V s (m + q + 1) C (coordinateTarget e A))
    (hχc : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ U, ‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb : ∀ v, ‖v‖ ≤ 1 → WeightedBound U τ m D (coordDeriv v χ)) :
    let E := 2 ^ m * (fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiffOn ℝ ∞ (phaseCanceller τ F χ e A q) U ∧
    WeightedBound U τ m
      ((m.factorial : ℝ) * (2 ^ m * (forcedModeConstant n m K q * C)) * J ^ m)
      (phaseCanceller τ F χ e A q) ∧
    WeightedBound U τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) * E * J ^ m) * D) * D))
      (fun p => realLinearizedTensor F (phaseCanceller τ F χ e A q) p +
        displacement τ (fun p => (χ p).1) A p) := by
  dsimp only
  have hforce := real_finite_forced_mode hFe h hτ hs hτs hs1 hK hC hA.neg q m hc
    (hb.neg h.isOpen.uniqueDiffOn hA)
  dsimp only at hforce
  have hτ1 : τ ≤ 1 := hτs.trans hs1
  have hAC : 0 ≤ 2 ^ m * (forcedModeConstant n m K q * C) :=
    mul_nonneg (by positivity) (mul_nonneg (forcedModeConstant_nonneg _ _ _ hK) hC)
  have hEC : 0 ≤ 2 ^ m *
      (fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
      (pow_nonneg (fullErrorConstant_nonneg _ _ hK) _) (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC)
  have hZ := contDiffOn_modeApprox τ h (V := fun _ => 0) contDiffOn_const hA.neg q
  have hR := contDiffOn_realOsc (contDiffOn_residual τ h hZ hA.neg) τ
  have hRB : WeightedBound V τ m
      (2 ^ m * (fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C))
      (realOsc τ (SmallModes.residual τ (fun p => complexify (F (e p)))
        (fun p => -coordinateTarget e A p) (phaseCancelAmplitude τ F e A q))) := by
    apply hforce.2.2.congr
    intro p hp
    exact (realLinearized_residual (hFe.differentiable (by simp) p)
      (hZ.contDiffAt (h.isOpen.mem_nhds hp) |>.differentiableAt (by simp)) τ
      (fun p => -coordinateTarget e A p)).symm
  refine ⟨hforce.1.comp hχ hχV, ?_, ?_⟩
  · exact hforce.2.1.comp_coordinates hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      hAC hχ hforce.1 hχV hχc
  · have hRC := hR.comp hχ hχV
    have hRCB := hRB.comp_coordinates hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      hEC hχ hR hχV hχc
    have hpull := weighted_pullbackField_apply hU hτ (by positivity) hD hRC hχ hRCB hχb
    apply hpull.congr
    intro p hp
    have hi : e ∘ χ =ᶠ[nhds p] id := by
      filter_upwards [hU.mem_nhds hp] with x hx
      exact hinv hx
    have hip : e (χ p) = p := hinv hp
    apply phaseCanceller_residual
    · rw [hip]
      exact hF.contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp)
    · exact he.contDiffAt (h.isOpen.mem_nhds (hχV hp)) |>.differentiableAt (by simp)
    · exact hχ.contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp)
    · exact hi
    · exact hZ.contDiffAt (h.isOpen.mem_nhds (hχV hp)) |>.differentiableAt (by simp)
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.SmallModes
open Set
lemma modeApprox_tsupport {n : ℕ} (τ : ℝ) (G V : Field n) (f : Tensor) (q : ℕ) :
    tsupport (modeApprox τ G V f q) ⊆ tsupport V ∪ tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport V).union (isClosed_tsupport f))
  intro p hp
  by_contra hn
  let W := (tsupport V ∪ tsupport f)ᶜ
  have hW : IsOpen W := ((isClosed_tsupport V).union (isClosed_tsupport f)).isOpen_compl
  have hzV : ∀ x ∈ W, V x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hh => hx (Or.inl hh))
  have hzf : ∀ x ∈ W, f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hh => hx (Or.inr hh))
  exact hp (modeApprox_vanishes τ G V f hW hzV hzf q p hn)
lemma forcedMode_tsupport {n : ℕ} (τ : ℝ) (G : Field n) (f : Tensor) (q : ℕ) :
    tsupport (modeApprox τ G (fun _ => 0) f q) ⊆ tsupport f := by
  simpa only [← Pi.zero_def, tsupport_zero, empty_union] using modeApprox_tsupport τ G (fun _ => 0) f q
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.RealModes
open Set ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (displacement)
lemma realOsc_tsupport {n : ℕ} (τ : ℝ) (Z : Field n) :
    tsupport (realOsc τ Z) ⊆ tsupport Z := by
  apply closure_minimal _ (isClosed_tsupport Z)
  intro p hp
  by_contra hn
  have hz := image_eq_zero_of_notMem_tsupport hn
  exact hp (by
    unfold realOsc
    simp only [oscillate, hz, smul_zero]
    ext i
    rfl)
lemma coordinateTarget_tsupport {e : Base → Base} (he : Continuous e)
    (A : Base → ComplexTensor) : tsupport (coordinateTarget e A) ⊆ e ⁻¹' tsupport A := by
  apply closure_minimal _ ((isClosed_tsupport A).preimage he)
  intro p hp
  by_contra hn
  have hz : A (e p) = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hp (by simp only [coordinateTarget, hz, map_zero])
lemma phaseCanceller_tsupport {n : ℕ} {χ e : Base → Base} (hχ : Continuous χ) (he : Continuous e)
    (τ : ℝ) (F : RField n) (A : Base → ComplexTensor) (q : ℕ) :
    tsupport (phaseCanceller τ F χ e A q) ⊆ (e ∘ χ) ⁻¹' tsupport A := by
  apply closure_minimal _ ((isClosed_tsupport A).preimage (he.comp hχ))
  intro p hp
  by_contra hn
  have ht : χ p ∉ tsupport (coordinateTarget e A) :=
    fun hh => hn (coordinateTarget_tsupport he A hh)
  have htneg : χ p ∉ tsupport (fun p => -coordinateTarget e A p) := by simpa using ht
  have hm : χ p ∉ tsupport (phaseCancelAmplitude τ F e A q) :=
    fun hh => htneg (forcedMode_tsupport τ (fun p => complexify (F (e p)))
      (fun p => -coordinateTarget e A p) q hh)
  have hro : χ p ∉ tsupport (realOsc τ (phaseCancelAmplitude τ F e A q)) :=
    fun hh => hm (realOsc_tsupport τ _ hh)
  exact hp (show realOsc τ (phaseCancelAmplitude τ F e A q) (χ p) = 0 from
    image_eq_zero_of_notMem_tsupport hro)
lemma contDiff_extended_phaseCanceller {n : ℕ} {U S : Set Base} (hU : IsOpen U)
    (hS : IsClosed S) (hSU : S ⊆ U) {χ e : Base → Base}
    (hχ : Continuous χ) (he : Continuous e) (hinv : Set.EqOn (e ∘ χ) id U)
    {A : Base → ComplexTensor} (hAsp : tsupport A ⊆ S)
    (τ : ℝ) (F : RField n) (q : ℕ)
    (hsm : ContDiffOn ℝ ∞ (phaseCanceller τ F χ e A q) U) :
    ContDiff ℝ ∞ (U.indicator (phaseCanceller τ F χ e A q)) := by
  apply contDiff_indicator_of_support hU hS hSU hsm
  intro p hp hn
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  have hmem := phaseCanceller_tsupport hχ he τ F A q hh
  change e (χ p) ∈ tsupport A at hmem
  have hi : e (χ p) = p := hinv hp
  rw [hi] at hmem
  exact hn (hAsp hmem)
lemma realLinearizedTensor_congr_right {n : ℕ} {F X Y : RField n} {p : Base}
    (h : X =ᶠ[nhds p] Y) : realLinearizedTensor F X p = realLinearizedTensor F Y p := by
  ext i
  simp only [realLinearizedTensor_apply, realLinearized, coordDeriv, h.fderiv_eq]
lemma realLinearizedTensor_zero_right {n : ℕ} (F : RField n) (p : Base) :
    realLinearizedTensor F (fun _ => 0) p = 0 := by
  ext i
  simp [realLinearizedTensor_apply, realLinearized, coordDeriv]
lemma indicator_linearized_error {n : ℕ} {U S : Set Base} (hU : IsOpen U)
    (hS : IsClosed S) (hSU : S ⊆ U) {X F : RField n} {A : Base → ComplexTensor}
    (hX : ∀ p ∈ U, p ∉ S → X p = 0) (hAsp : tsupport A ⊆ S)
    (τ : ℝ) (φ : Base → ℝ) :
    U.indicator (fun p => realLinearizedTensor F X p + displacement τ φ A p) =
      fun p => realLinearizedTensor F (U.indicator X) p + displacement τ φ A p := by
  classical
  funext p
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp]
    congr 1
    apply realLinearizedTensor_congr_right
    filter_upwards [hU.mem_nhds hp] with x hx
    exact (indicator_of_mem hx X).symm
  · have hsp := tsupport_indicator_subset hS hX
    have hzero : U.indicator X =ᶠ[nhds p] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hh => hp (hSU (hsp hh)))
    have hAz : A p = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hp (hSU (hAsp hh)))
    rw [indicator_of_notMem hp, realLinearizedTensor_congr_right hzero]
    change 0 = realLinearizedTensor F (fun _ => 0) p + _
    rw [realLinearizedTensor_zero_right]
    simp only [displacement, hAz, QuadraticMean.realMode, smul_zero, zero_add]
    ext i
    rfl
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (displacement)
open Set Filter
lemma phaseCanceller_vanishes_local {n : ℕ} {U V S : Set Base} (hV : IsOpen V)
    {χ e : Base → Base} (he : ContinuousOn e V) (hχV : MapsTo χ U V)
    (hinv : EqOn (e ∘ χ) id U) {A : Base → ComplexTensor} (hAsp : tsupport A ⊆ S)
    (τ : ℝ) (F : RField n) (q : ℕ) :
    ∀ p ∈ U, p ∉ S → phaseCanceller τ F χ e A q p = 0 := by
  intro p hp hn
  have hAz : ∀ᶠ y in nhds (e (χ p)), A y = 0 := by
    rw [show e (χ p) = p from hinv hp]
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hh => hn (hAsp hh))
  have hec := (he (χ p) (hχV hp)).continuousAt (hV.mem_nhds (hχV hp))
  have hAe : ∀ᶠ y in nhds (χ p), A (e y) = 0 := hec.tendsto.eventually hAz
  have ht : χ p ∉ tsupport (coordinateTarget e A) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hAe] with x hx
    simp only [coordinateTarget, hx, map_zero, Pi.zero_apply]
  have htn : χ p ∉ tsupport (fun p => -coordinateTarget e A p) := by simpa using ht
  have hz : χ p ∉ tsupport (phaseCancelAmplitude τ F e A q) := by
    intro hh
    exact htn (forcedMode_tsupport τ (fun p => complexify (F (e p)))
      (fun p => -coordinateTarget e A p) q hh)
  change realOsc τ (phaseCancelAmplitude τ F e A q) (χ p) = 0
  exact image_eq_zero_of_notMem_tsupport
    (fun hh => hz (realOsc_tsupport τ (phaseCancelAmplitude τ F e A q) hh))
lemma displacement_zero_value {n : ℕ} (τ : ℝ) (φ : Base → ℝ) {A : Field n}
    {p : Base} (hA : A p = 0) : displacement τ φ A p = 0 := by
  ext i
  simp [displacement, QuadraticMean.realMode, QuadraticMean.realPart, hA]
lemma linearized_error_vanishes {n : ℕ} {U S : Set Base} (hU : IsOpen U)
    (hS : IsClosed S) {F X : RField n} {A : Base → ComplexTensor}
    (hX : ∀ p ∈ U, p ∉ S → X p = 0) (hAsp : tsupport A ⊆ S)
    (τ : ℝ) (φ : Base → ℝ) :
    ∀ p ∈ U, p ∉ S → realLinearizedTensor F X p + displacement τ φ A p = 0 := by
  intro p hp hn
  have hEq : X =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp, hS.isOpen_compl.mem_nhds hn] with x hxU hxS
    exact hX x hxU hxS
  rw [realLinearizedTensor_congr_right hEq, realLinearizedTensor_zero_right,
    displacement_zero_value τ φ (image_eq_zero_of_notMem_tsupport (fun hh => hn (hAsp hh))), zero_add]
theorem phaseCanceller_extend {n : ℕ} {U V S : Set Base} (hU : IsOpen U) (hV : IsOpen V)
    (hS : IsClosed S) (hSU : S ⊆ U) {F : RField n} {χ e : Base → Base}
    (he : ContinuousOn e V) (hχV : MapsTo χ U V) (hinv : EqOn (e ∘ χ) id U)
    {A : Base → ComplexTensor} (hAsp : tsupport A ⊆ S) (τ : ℝ) (q m : ℕ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsm : ContDiffOn ℝ ∞ (phaseCanceller τ F χ e A q) U)
    (hb : WeightedBound U τ m C (phaseCanceller τ F χ e A q))
    (hr : WeightedBound U τ m D (fun p => realLinearizedTensor F (phaseCanceller τ F χ e A q) p +
      displacement τ (fun p => (χ p).1) A p)) :
    let X := U.indicator (phaseCanceller τ F χ e A q)
    ContDiff ℝ ∞ X ∧ tsupport X ⊆ S ∧ WeightedBound univ τ m C X ∧
      WeightedBound univ τ m D
        (fun p => realLinearizedTensor F X p + displacement τ (fun p => (χ p).1) A p) := by
  dsimp only
  have hz := phaseCanceller_vanishes_local hV he hχV hinv hAsp τ F q
  refine ⟨contDiff_indicator_of_support hU hS hSU hsm hz,
    tsupport_indicator_subset hS hz, hb.indicator_of_support hU hS hSU hC hz, ?_⟩
  have hext := hr.indicator_of_support hU hS hSU hD (linearized_error_vanishes hU hS hz hAsp τ _)
  rwa [indicator_linearized_error hU hS hSU hz hAsp τ (fun p => (χ p).1)] at hext
theorem weighted_extended_phaseCanceller {n : ℕ} {F : RField n} {χ e : Base → Base}
    (hFe : ContDiff ℝ ∞ (F ∘ e)) {U V S : Set Base} (hU : IsOpen U)
    (h : ModeDomain (fun p => complexify (F (e p))) V)
    (hS : IsClosed S) (hSU : S ⊆ U)
    (hχ : ContDiffOn ℝ ∞ χ U) (he : ContDiffOn ℝ ∞ e V)
    (hχV : MapsTo χ U V) (hinv : EqOn (e ∘ χ) id U)
    (hF : ContDiffOn ℝ ∞ F U) {A : Base → ComplexTensor} (hAsp : tsupport A ⊆ S)
    {τ s K C J D : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hA : ContDiffOn ℝ ∞ (coordinateTarget e A) V) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F (e p))) V s (m + q + 1) K)
    (hb : WeightedBound V s (m + q + 1) C (coordinateTarget e A))
    (hχc : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ U, ‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb : ∀ v, ‖v‖ ≤ 1 → WeightedBound U τ m D (coordDeriv v χ)) :
    let X := U.indicator (phaseCanceller τ F χ e A q)
    let E := 2 ^ m * (fullErrorConstant n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiff ℝ ∞ X ∧ tsupport X ⊆ S ∧
    WeightedBound univ τ m
      ((m.factorial : ℝ) * (2 ^ m * (forcedModeConstant n m K q * C)) * J ^ m) X ∧
    WeightedBound univ τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) * E * J ^ m) * D) * D))
      (fun p => realLinearizedTensor F X p + displacement τ (fun p => (χ p).1) A p) := by
  dsimp only
  have hh := weighted_phaseCanceller hFe hU h hχ he hχV hinv hF hτ hs hτs hs1
    hK hC hJ hD hA q m hc hb hχc hχb
  dsimp only at hh
  apply phaseCanceller_extend hU h.isOpen hS hSU he.continuousOn hχV hinv hAsp τ q m
    _ _ hh.1 hh.2.1 hh.2.2
  · have hpos := forcedModeConstant_nonneg n m q hK
    have hJ0 : 0 ≤ J := le_trans zero_le_one hJ
    positivity
  · have hpos := fullErrorConstant_nonneg n (m + q) hK
    have hJ0 : 0 ≤ J := le_trans zero_le_one hJ
    positivity
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (derivativeAmplitude conjugate displacement sumDisplacement)
public abbrev QuadraticLabel (ι : Type*) := ι ⊕ (Σ i : ι, {j : ι // j ≠ i} × Bool)
public def quadraticPhase {ι : Type*} (φ : ι → Base → ℝ) : QuadraticLabel ι → Base → ℝ
  | .inl i => fun p => 2 * φ i p
  | .inr ⟨i, j, b⟩ => if b then (fun p => φ i p - φ j p) else (fun p => φ i p + φ j p)
public def quadraticAmplitude {n : ℕ} {ι : Type*} (τ : ℝ) (φ : ι → Base → ℝ)
    (Z : ι → Field n) : QuadraticLabel ι → SmallModes.Tensor
  | .inl i => phaseDoubleTensor τ (φ i) (Z i)
  | .inr ⟨i, j, b⟩ => if b then phaseMinusTensor τ (φ i) (φ j) (Z i) (Z j)
    else phasePlusTensor τ (φ i) (φ j) (Z i) (Z j)
public def quadraticSupport {ι : Type*} (S : ι → Set Base) : QuadraticLabel ι → Set Base
  | .inl i => S i
  | .inr ⟨i, j, _⟩ => S i ∩ S j
lemma nonzeroPhaseSum_eq_quadraticFamily {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (φ : ι → Base → ℝ) (Z : ι → Field n) :
    nonzeroPhaseSum τ φ Z = fun p => ∑ l : QuadraticLabel ι,
      displacement τ (quadraticPhase φ l) (quadraticAmplitude τ φ Z l) p := by
  funext p
  unfold nonzeroPhaseSum
  rw [Fintype.sum_sum_type]
  dsimp only [quadraticPhase, quadraticAmplitude]
  congr 1
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : {j : ι // j ≠ i},
        (displacement τ (fun q => φ i q - φ j q) (phaseMinusTensor τ (φ i) (φ j) (Z i) (Z j)) p +
        displacement τ (fun q => φ i q + φ j q) (phasePlusTensor τ (φ i) (φ j) (Z i) (Z j)) p) :=
      Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      rfl
lemma derivativeAmplitude_zero_of_notMem {n : ℕ} {Z : Field n} {p : Base}
    (hp : p ∉ tsupport Z) (τ : ℝ) (φ : Base → ℝ) (v : Base) :
    derivativeAmplitude τ φ Z v p = 0 := by
  simp [derivativeAmplitude, fderiv_of_notMem_tsupport ℝ hp, image_eq_zero_of_notMem_tsupport hp]
lemma phasePlusTensor_tsupport {n : ℕ} (τ : ℝ) (φ ψ : Base → ℝ) (Z W : Field n) :
    tsupport (phasePlusTensor τ φ ψ Z W) ⊆ tsupport Z ∩ tsupport W := by
  apply closure_minimal _ ((isClosed_tsupport Z).inter (isClosed_tsupport W))
  intro p hp
  constructor
  · by_contra hn
    exact hp (by ext i; simp [phasePlusTensor, derivativeAmplitude_zero_of_notMem hn])
  · by_contra hn
    exact hp (by ext i; simp [phasePlusTensor, derivativeAmplitude_zero_of_notMem hn])
lemma phaseMinusTensor_tsupport {n : ℕ} (τ : ℝ) (φ ψ : Base → ℝ) (Z W : Field n) :
    tsupport (phaseMinusTensor τ φ ψ Z W) ⊆ tsupport Z ∩ tsupport W := by
  apply closure_minimal _ ((isClosed_tsupport Z).inter (isClosed_tsupport W))
  intro p hp
  constructor
  · by_contra hn
    exact hp (by ext i; simp [phaseMinusTensor, derivativeAmplitude_zero_of_notMem hn])
  · by_contra hn
    exact hp (by ext i; simp [phaseMinusTensor, derivativeAmplitude_zero_of_notMem hn,
      conjugate, dotProduct])
lemma quadraticAmplitude_tsupport {n : ℕ} {ι : Type*} (τ : ℝ) (φ : ι → Base → ℝ)
    (Z : ι → Field n) {S : ι → Set Base} (hZ : ∀ i, tsupport (Z i) ⊆ S i) :
    ∀ l : QuadraticLabel ι, tsupport (quadraticAmplitude τ φ Z l) ⊆ quadraticSupport S l := by
  intro l
  rcases l with i | ⟨i, j, b⟩
  · change tsupport (phasePlusTensor τ (φ i) (φ i) (Z i) (Z i)) ⊆ S i
    exact (phasePlusTensor_tsupport τ (φ i) (φ i) (Z i) (Z i)).trans
      (fun _ hh => hZ i hh.1)
  · cases b
    · exact (phasePlusTensor_tsupport τ (φ i) (φ j) (Z i) (Z j)).trans
        (inter_subset_inter (hZ i) (hZ j))
    · exact (phaseMinusTensor_tsupport τ (φ i) (φ j) (Z i) (Z j)).trans
        (inter_subset_inter (hZ i) (hZ j))
lemma quadraticAmplitude_smooth {n : ℕ} {ι : Type*} {φ : ι → Base → ℝ}
    {Z : ι → Field n} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hZ : ∀ i, ContDiff ℝ ∞ (Z i))
    (τ : ℝ) : ∀ l : QuadraticLabel ι, ContDiff ℝ ∞ (quadraticAmplitude τ φ Z l) := by
  intro l
  apply contDiffOn_univ.mp
  rcases l with i | ⟨i, j, b⟩
  · exact contDiffOn_phasePlusTensor isOpen_univ (hφ i).contDiffOn (hφ i).contDiffOn
      (hZ i).contDiffOn (hZ i).contDiffOn τ
  · cases b
    · exact contDiffOn_phasePlusTensor isOpen_univ (hφ i).contDiffOn (hφ j).contDiffOn
        (hZ i).contDiffOn (hZ j).contDiffOn τ
    · exact contDiffOn_phaseMinusTensor isOpen_univ (hφ i).contDiffOn (hφ j).contDiffOn
        (hZ i).contDiffOn (hZ j).contDiffOn τ
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.PhaseMean (firstDirection secondDirection)
lemma contDiffOn_realDot {n : ℕ} {U : Set Base} {X Y : RField n}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (fun p => X p ⬝ᵥ Y p) U := by
  exact ContDiffOn.sum fun i _ => (contDiffOn_pi.mp hX i).mul (contDiffOn_pi.mp hY i)
lemma contDiffOn_realMetricTensor {n : ℕ} {U : Set Base} (hU : IsOpen U) {X : RField n}
    (hX : ContDiffOn ℝ ∞ X U) : ContDiffOn ℝ ∞ (realMetricTensor X) U := by
  apply contDiffOn_pi.mpr
  intro i
  simp only [realMetricTensor_apply, realMetric]
  exact contDiffOn_realDot (contDiffOn_coordDeriv_vector hU hX _)
    (contDiffOn_coordDeriv_vector hU hX _)
lemma contDiffOn_realLinearizedTensor {n : ℕ} {U : Set Base} (hU : IsOpen U) {X Y : RField n}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (realLinearizedTensor X Y) U := by
  apply contDiffOn_pi.mpr
  intro i
  simp only [realLinearizedTensor_apply, realLinearized]
  exact (contDiffOn_realDot (contDiffOn_coordDeriv_vector hU hX _)
    (contDiffOn_coordDeriv_vector hU hY _)).add
    (contDiffOn_realDot (contDiffOn_coordDeriv_vector hU hX _)
      (contDiffOn_coordDeriv_vector hU hY _))
lemma weighted_realMetricTensor {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {X : RField n} {τ C : ℝ} {m : ℕ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hX : ContDiffOn ℝ ∞ X U) (hb : WeightedBound U τ (m + 1) C X) :
    WeightedBound U τ m ((n : ℝ) * (2 ^ m * (C / τ) * (C / τ))) (realMetricTensor X) := by
  have hd (v : Base) (hv : ‖v‖ ≤ 1) : WeightedBound U τ m (C / τ) (coordDeriv v X) := by
    exact (hb.directional hU hτ hX v).mono_const
      (mul_le_of_le_one_left (div_nonneg hC hτ.le) hv)
  apply WeightedBound.pi hU.uniqueDiffOn hτ (by positivity)
  · exact contDiffOn_pi.mp (contDiffOn_realMetricTensor hU hX)
  · intro i
    simpa only [realMetricTensor_apply, realMetric, Fintype.card_fin] using
      (hd _ (norm_firstDirection i)).dot_real hU.uniqueDiffOn hτ.le (by positivity) (by positivity)
        (contDiffOn_coordDeriv_vector hU hX _) (contDiffOn_coordDeriv_vector hU hX _)
        (hd _ (norm_secondDirection i))
lemma weighted_realLinearizedTensor {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {X Y : RField n} {τ C D : ℝ} {m : ℕ} (hτ : 0 < τ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hbX : WeightedBound U τ (m + 1) C X) (hbY : WeightedBound U τ (m + 1) D Y) :
    WeightedBound U τ m (2 * (n : ℝ) * (2 ^ m * (C / τ) * (D / τ)))
      (realLinearizedTensor X Y) := by
  have hdX (v : Base) (hv : ‖v‖ ≤ 1) : WeightedBound U τ m (C / τ) (coordDeriv v X) := by
    exact (hbX.directional hU hτ hX v).mono_const
      (mul_le_of_le_one_left (div_nonneg hC hτ.le) hv)
  have hdY (v : Base) (hv : ‖v‖ ≤ 1) : WeightedBound U τ m (D / τ) (coordDeriv v Y) := by
    exact (hbY.directional hU hτ hY v).mono_const
      (mul_le_of_le_one_left (div_nonneg hD hτ.le) hv)
  have hdot (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :=
    (hdX v hv).dot_real hU.uniqueDiffOn hτ.le (by positivity) (by positivity)
      (contDiffOn_coordDeriv_vector hU hX v) (contDiffOn_coordDeriv_vector hU hY w) (hdY w hw)
  apply WeightedBound.pi hU.uniqueDiffOn hτ (by positivity)
  · exact contDiffOn_pi.mp (contDiffOn_realLinearizedTensor hU hX hY)
  · intro i
    have ha := (hdot _ _ (norm_firstDirection i) (norm_secondDirection i)).add
      hU.uniqueDiffOn hτ.le
      (contDiffOn_realDot (contDiffOn_coordDeriv_vector hU hX _) (contDiffOn_coordDeriv_vector hU hY _))
      (contDiffOn_realDot (contDiffOn_coordDeriv_vector hU hX _) (contDiffOn_coordDeriv_vector hU hY _))
      (hdot _ _ (norm_secondDirection i) (norm_firstDirection i))
    simp only [Fintype.card_fin] at ha
    have he : (n : ℝ) * (2 ^ m * (C / τ) * (D / τ)) +
        (n : ℝ) * (2 ^ m * (C / τ) * (D / τ)) =
        2 * (n : ℝ) * (2 ^ m * (C / τ) * (D / τ)) := by ring
    rw [he] at ha
    simpa only [realLinearizedTensor_apply, realLinearized] using ha
theorem weighted_cubic_remainder {n : ℕ} {U : Set Base} (hU : IsOpen U)
    {X Y : RField n} {τ δ A B : ℝ} {m : ℕ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (hδτ : δ ≤ τ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hbX : WeightedBound U τ (m + 1) (A * δ * τ) X)
    (hbY : WeightedBound U τ (m + 1) (B * δ ^ 2) Y) :
    WeightedBound U τ m ((n : ℝ) * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ))
      (fun p => realLinearizedTensor X Y p + realMetricTensor Y p) := by
  have hc := weighted_realLinearizedTensor hU hτ (by positivity) (by positivity) hX hY hbX hbY
  have hq := weighted_realMetricTensor hU hτ (by positivity) hY hbY
  have hb := hc.add hU.uniqueDiffOn hτ.le (contDiffOn_realLinearizedTensor hU hX hY)
    (contDiffOn_realMetricTensor hU hY) hq
  apply hb.mono_const
  have he : 2 * (n : ℝ) * (2 ^ m * (A * δ * τ / τ) * (B * δ ^ 2 / τ)) +
      (n : ℝ) * (2 ^ m * (B * δ ^ 2 / τ) * (B * δ ^ 2 / τ)) =
      (n : ℝ) * 2 ^ m * (2 * A * B + B ^ 2 * (δ / τ)) * (δ ^ 3 / τ) := by
    field_simp
  rw [he]
  gcongr
  exact mul_le_of_le_one_right (sq_nonneg B) ((div_le_one hτ).2 hδτ)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (displacement)
open Set Filter
lemma contDiffOn_displacement {n : ℕ} {U : Set Base} {φ : Base → ℝ} {Z : Field n}
    (hφ : ContDiffOn ℝ ∞ φ U) (hZ : ContDiffOn ℝ ∞ Z U) (τ : ℝ) :
    ContDiffOn ℝ ∞ (displacement τ φ Z) U := by
  have he : ContDiffOn ℝ ∞ (fun p => QuadraticMean.phase (φ p / τ)) U := by
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hφ.div_const τ)).mul contDiffOn_const).cexp
  exact (QuadraticMean.realPartCLM n).contDiff.comp_contDiffOn (he.smul hZ)
public structure SupportedSolveChart {n : ℕ} (F : RField n) (φ : Base → ℝ) (S : Set Base) where
  U : Set Base
  V : Set Base
  χ : Base → Base
  e : Base → Base
  openU : IsOpen U
  closedS : IsClosed S
  supportU : S ⊆ U
  smoothFe : ContDiff ℝ ∞ (F ∘ e)
  domain : ModeDomain (fun p => complexify (F (e p))) V
  smoothχ : ContDiffOn ℝ ∞ χ U
  smoothe : ContDiffOn ℝ ∞ e V
  maps : MapsTo χ U V
  inverse : EqOn (e ∘ χ) id U
  phase : ∀ p ∈ U, (χ p).1 = φ p
public def SupportedSolveChart.solve {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    (c : SupportedSolveChart F φ S) (τ : ℝ) (A : Base → ComplexTensor) (q : ℕ) : RField n :=
  c.U.indicator (phaseCanceller τ F c.χ c.e A q)
public structure SolveBudget {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    (c : SupportedSolveChart F φ S) (A : Base → ComplexTensor) (τ s : ℝ) (q m : ℕ) where
  K : ℝ
  C : ℝ
  J : ℝ
  D : ℝ
  nonnegK : 0 ≤ K
  nonnegC : 0 ≤ C
  oneLEJ : 1 ≤ J
  nonnegD : 0 ≤ D
  smoothA : ContDiffOn ℝ ∞ (coordinateTarget c.e A) c.V
  coefficients : ReconstructionCoefficientBound (fun p => complexify (F (c.e p)))
    c.V s (m + q + 1) K
  forcing : WeightedBound c.V s (m + q + 1) C (coordinateTarget c.e A)
  coordinate : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ c.U,
    ‖iteratedFDerivWithin ℝ j c.χ c.U p‖ ≤ J
  coordinateDerivative : ∀ v, ‖v‖ ≤ 1 → WeightedBound c.U τ m D (coordDeriv v c.χ)
public def SolveBudget.size {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    {c : SupportedSolveChart F φ S} {A : Base → ComplexTensor} {τ s : ℝ} {q m : ℕ}
    (b : SolveBudget c A τ s q m) : ℝ :=
  (m.factorial : ℝ) * (2 ^ m * (forcedModeConstant n m b.K q * b.C)) * b.J ^ m
public def SolveBudget.residual {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    {c : SupportedSolveChart F φ S} {A : Base → ComplexTensor} {τ s : ℝ} {q m : ℕ}
    (b : SolveBudget c A τ s q m) : ℝ :=
  4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) *
    (2 ^ m * (fullErrorConstant n (m + q) b.K ^ (q + 1) * (τ / s) ^ (q + 1) * b.C)) *
    b.J ^ m) * b.D) * b.D)
theorem SupportedSolveChart.solve_spec {n : ℕ} {F : RField n} {φ : Base → ℝ}
    {S : Set Base} (c : SupportedSolveChart F φ S) (hF : ContDiff ℝ ∞ F)
    {A : Base → ComplexTensor} (hAsp : tsupport A ⊆ S)
    {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    {q m : ℕ} (b : SolveBudget c A τ s q m) :
    ContDiff ℝ ∞ (c.solve τ A q) ∧ tsupport (c.solve τ A q) ⊆ S ∧
    WeightedBound univ τ m b.size (c.solve τ A q) ∧
    WeightedBound univ τ m b.residual
      (fun p => realLinearizedTensor F (c.solve τ A q) p + displacement τ φ A p) := by
  have hh := weighted_extended_phaseCanceller c.smoothFe c.openU c.domain c.closedS c.supportU
    c.smoothχ c.smoothe c.maps c.inverse hF.contDiffOn hAsp hτ hs hτs hs1
    b.nonnegK b.nonnegC b.oneLEJ b.nonnegD b.smoothA q m b.coefficients b.forcing
    b.coordinate b.coordinateDerivative
  dsimp only at hh
  refine ⟨hh.1, hh.2.1, hh.2.2.1, ?_⟩
  have he : displacement τ (fun p => (c.χ p).1) A = displacement τ φ A := by
    funext p
    by_cases hp : p ∈ c.U
    · simp only [displacement, c.phase p hp]
    · have hz : A p = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh => hp (c.supportU (hAsp hh)))
      rw [displacement_zero_value τ _ hz, displacement_zero_value τ _ hz]
  simpa only [he, SupportedSolveChart.solve, SolveBudget.residual] using hh.2.2.2
theorem finite_forced_solve {n : ℕ} {ι : Type*} [Fintype ι]
    {F : RField n} (hF : ContDiff ℝ ∞ F) {φ : ι → Base → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {A : ι → Base → ComplexTensor}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) {S : ι → Set Base}
    (hAsp : ∀ i, tsupport (A i) ⊆ S i) (c : ∀ i, SupportedSolveChart F (φ i) (S i))
    {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (q m : ℕ) (b : ∀ i, SolveBudget (c i) (A i) τ s q m) :
    let X := fun p => ∑ i, (c i).solve τ (A i) q p
    ContDiff ℝ ∞ X ∧ tsupport X ⊆ ⋃ i, S i ∧
    WeightedBound univ τ m (∑ i, (b i).size) X ∧
    WeightedBound univ τ m (∑ i, (b i).residual)
      (fun p => realLinearizedTensor F X p + ∑ i, displacement τ (φ i) (A i) p) := by
  classical
  dsimp only
  have hh (i) := (c i).solve_spec hF (hAsp i) hτ hs hτs hs1 (b i)
  have hsm := fun i => (hh i).1
  refine ⟨ContDiff.sum fun i _ => hsm i, ?_, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i => (c i).closedS)
    intro p hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport
      (fun hh' => hn (mem_iUnion.mpr ⟨i, (hh i).2.1 hh'⟩))
  · exact WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _ => (hsm i).contDiffOn) (fun i _ => (hh i).2.2.1)
  · have he (p) : realLinearizedTensor F (fun x => ∑ i, (c i).solve τ (A i) q x) p +
        ∑ i, displacement τ (φ i) (A i) p =
        ∑ i, (realLinearizedTensor F ((c i).solve τ (A i) q) p +
          displacement τ (φ i) (A i) p) := by
      rw [realLinearized_sum_right F (fun i => (hsm i).differentiable (by simp) p)]
      exact (Finset.sum_add_distrib).symm
    simp_rw [he]
    exact WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _ => (contDiffOn_realLinearizedTensor isOpen_univ hF.contDiffOn
        (hsm i).contDiffOn).add (contDiffOn_displacement (hφ i).contDiffOn (hA i).contDiffOn τ))
      (fun i _ => (hh i).2.2.2)
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.QuadraticMean (displacement)
open Set Filter
lemma quadraticPhase_smooth {ι : Type*} {φ : ι → Base → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ∀ l : QuadraticLabel ι, ContDiff ℝ ∞ (quadraticPhase φ l) := by
  intro l
  rcases l with i | ⟨i, j, b⟩
  · exact contDiff_const.mul (hφ i)
  · cases b
    · exact (hφ i).add (hφ j)
    · exact (hφ i).sub (hφ j)
theorem finite_quadratic_cancellation {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : RField n} (hF : ContDiff ℝ ∞ F) {φ : ι → Base → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {Z : ι → Field n}
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) {S : ι → Set Base}
    (hZsp : ∀ i, tsupport (Z i) ⊆ S i)
    (c : ∀ l : QuadraticLabel ι, SupportedSolveChart F (quadraticPhase φ l) (quadraticSupport S l))
    {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (q m : ℕ) (b : ∀ l, SolveBudget (c l) (quadraticAmplitude τ φ Z l) τ s q m) :
    let V := fun p => ∑ l, (c l).solve τ (quadraticAmplitude τ φ Z l) q p
    ContDiff ℝ ∞ V ∧ tsupport V ⊆ ⋃ i, S i ∧
    WeightedBound univ τ m (∑ l, (b l).size) V ∧
    WeightedBound univ τ m (∑ l, (b l).residual)
      (fun p => realLinearizedTensor F V p + nonzeroPhaseSum τ φ Z p) := by
  classical
  dsimp only
  obtain ⟨hsm, hsp, hb, hr⟩ := finite_forced_solve hF (quadraticPhase_smooth hφ)
    (quadraticAmplitude_smooth hφ hZ τ) (quadraticAmplitude_tsupport τ φ Z hZsp)
    c hτ hs hτs hs1 q m b
  refine ⟨hsm, hsp.trans ?_, hb, ?_⟩
  · intro p hp
    obtain ⟨l, hl⟩ := mem_iUnion.mp hp
    rcases l with i | ⟨i, j, b⟩
    · exact mem_iUnion.mpr ⟨i, hl⟩
    · exact mem_iUnion.mpr ⟨i, hl.1⟩
  · simpa only [nonzeroPhaseSum_eq_quadraticFamily] using hr
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.QuadraticMean
lemma zeroPair_add_left {n : ℕ} (A B C : CVec n) :
    zeroPair (A + B) C = zeroPair A C + zeroPair B C := by
  simp [zeroPair, add_dotProduct, add_div]
lemma zeroPair_add_right {n : ℕ} (A B C : CVec n) :
    zeroPair A (B + C) = zeroPair A B + zeroPair A C := by
  have hc : conjugate (B + C) = conjugate B + conjugate C := by
    ext i; simp [conjugate]
  simp [zeroPair, hc, dotProduct_add, add_div]
lemma zeroPair_smul_left {n : ℕ} (a : ℝ) (A B : CVec n) :
    zeroPair (a • A) B = a * zeroPair A B := by
  simp [zeroPair, smul_dotProduct, mul_div_assoc]
lemma zeroPair_smul_right {n : ℕ} (a : ℝ) (A B : CVec n) :
    zeroPair A (a • B) = a * zeroPair A B := by
  have hc : conjugate (a • B) = a • conjugate B := by
    ext i; simp [conjugate]
  simp [zeroPair, hc, dotProduct_smul, mul_div_assoc]
lemma zeroPair_comm {n : ℕ} (A B : CVec n) : zeroPair A B = zeroPair B A := by
  unfold zeroPair dotProduct conjugate
  simp only [Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring
end ClosedSurfaceR4.QuadraticMean
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.QuadraticMean (zeroPair derivativeAmplitude zeroPair_add_left
  zeroPair_add_right zeroPair_smul_left zeroPair_smul_right zeroPair_comm)
lemma gradientAmplitude_base_decomposition {n : ℕ} (τ : ℝ) (Z : Field n) (v p : Base) :
    gradientAmplitude τ Z v p = v.1 • gradientAmplitude τ Z dx p +
      v.2 • gradientAmplitude τ Z dy p := by
  unfold gradientAmplitude
  have hd : coordDeriv v Z p = v.1 • coordDeriv dx Z p + v.2 • coordDeriv dy Z p := by
    unfold coordDeriv
    conv_lhs => rw [base_decomposition v]
    simp only [map_add, map_smul]
  rw [hd]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, dx, dy, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, zero_smul, add_zero, smul_add, smul_eq_mul, Complex.real_smul]
  ring
lemma evaluate_phaseZeroTensor {n : ℕ} (τ : ℝ) (Z : Field n) (p v w : Base) :
    evaluate (phaseZeroTensor τ Prod.fst Z p) v w =
      zeroPair (gradientAmplitude τ Z v p) (gradientAmplitude τ Z w p) := by
  rw [gradientAmplitude_base_decomposition τ Z v p, gradientAmplitude_base_decomposition τ Z w p]
  simp only [zeroPair_add_left, zeroPair_add_right, zeroPair_smul_left, zeroPair_smul_right]
  unfold evaluate phaseZeroTensor
  simp only [← gradientAmplitude_eq, firstDirection, secondDirection, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [zeroPair_comm (gradientAmplitude τ Z dy p) (gradientAmplitude τ Z dx p)]
  ring
lemma derivativeAmplitude_coordinate {n : ℕ} {Z : Field n} {χ : Base → Base} {p : Base}
    (hZ : DifferentiableAt ℝ Z (χ p)) (hχ : DifferentiableAt ℝ χ p) (τ : ℝ) (v : Base) :
    derivativeAmplitude τ (fun p => (χ p).1) (Z ∘ χ) v p =
      gradientAmplitude τ Z (fderiv ℝ χ p v) (χ p) := by
  have hfst : DifferentiableAt ℝ (Prod.fst : Base → ℝ) (χ p) := differentiableAt_fst
  change derivativeAmplitude τ (Prod.fst ∘ χ) (Z ∘ χ) v p = _
  simp only [derivativeAmplitude, gradientAmplitude, coordDeriv,
    fderiv_comp p hZ hχ, fderiv_comp p hfst hχ, fderiv_fst,
    ContinuousLinearMap.comp_apply]
  rfl
lemma phaseZeroTensor_coordinate {n : ℕ} {Z : Field n} {χ : Base → Base} {p : Base}
    (hZ : DifferentiableAt ℝ Z (χ p)) (hχ : DifferentiableAt ℝ χ p) (τ : ℝ) :
    phaseZeroTensor τ (fun p => (χ p).1) (Z ∘ χ) p =
      pullbackField χ p (phaseZeroTensor τ Prod.fst Z (χ p)) := by
  ext i
  change zeroPair (derivativeAmplitude τ (fun p => (χ p).1) (Z ∘ χ) (firstDirection i) p)
    (derivativeAmplitude τ (fun p => (χ p).1) (Z ∘ χ) (secondDirection i) p) =
    evaluate (phaseZeroTensor τ Prod.fst Z (χ p))
      (fderiv ℝ χ p (firstDirection i)) (fderiv ℝ χ p (secondDirection i))
  rw [derivativeAmplitude_coordinate hZ hχ, derivativeAmplitude_coordinate hZ hχ,
    evaluate_phaseZeroTensor]
lemma freePhase_zeroTensor {F : RField 4} {V : Set Base} (h : RealModeDomain F V)
    {δ τ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (b : Base → ℝ) (q : ℕ)
    {p : Base} (hp : p ∈ V) :
    phaseZeroTensor τ Prod.fst
      (modeApprox τ (fun p => complexify (F p)) (freeSeed δ τ b F) (fun _ => 0) q) p =
      δ ^ 2 • (fun i => b p ^ 2 * (firstDirection i).1 * (secondDirection i).1) +
      δ ^ 2 • meanTensor δ τ F b q p := by
  ext i
  simp only [phaseZeroTensor, ← gradientAmplitude_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [finiteMode_mean_identity h hτ δ b q _ _ hp]
  simp only [meanTensor, normalizedMeanError]
  field_simp
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates Set
open ClosedSurfaceR4.QuadraticMean (derivativeAmplitude zeroPair)
public def chartFreeAmplitude (δ τ : ℝ) (F : RField 4) (b : Base → ℝ) (q : ℕ)
    (χ : Base → Base) : Field 4 :=
  modeApprox τ (fun p => complexify (F p)) (freeSeed δ τ b F) (fun _ => 0) q ∘ χ
public def chartLeadingTensor (b : Base → ℝ) (χ : Base → Base) : Base → PhaseMean.Tensor :=
  fun p => pullbackField χ p
    (fun i => b (χ p) ^ 2 * (firstDirection i).1 * (secondDirection i).1)
lemma contDiffOn_chartFreeAmplitude {F : RField 4} {U V : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V) {b : Base → ℝ}
    (hb : ContDiffOn ℝ ∞ b V) {χ : Base → Base} (hχ : ContDiffOn ℝ ∞ χ U)
    (hχV : MapsTo χ U V) (δ τ : ℝ) (q : ℕ) :
    ContDiffOn ℝ ∞ (chartFreeAmplitude δ τ F b q χ) U := by
  have hv := freeSeed_isFree hF h δ τ hb
  exact (contDiffOn_modeApprox τ (h.complexDomain hF) hv.smooth (f := fun _ => 0) contDiffOn_const q).comp hχ hχV
lemma chartFree_zeroTensor {F : RField 4} {U V : Set Base} (hU : IsOpen U)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V) {b : Base → ℝ}
    (hb : ContDiffOn ℝ ∞ b V) {χ : Base → Base} (hχ : ContDiffOn ℝ ∞ χ U)
    (hχV : MapsTo χ U V) {δ τ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    {p : Base} (hp : p ∈ U) :
    phaseZeroTensor τ (fun p => (χ p).1) (chartFreeAmplitude δ τ F b q χ) p =
      δ ^ 2 • chartLeadingTensor b χ p +
      δ ^ 2 • pullbackField χ p (meanTensor δ τ F b q (χ p)) := by
  have hv := freeSeed_isFree hF h δ τ hb
  have hz := (contDiffOn_modeApprox τ (h.complexDomain hF) hv.smooth (f := fun _ => 0) contDiffOn_const q).contDiffAt
    (h.isOpen.mem_nhds (hχV hp))
  change phaseZeroTensor τ (fun p => (χ p).1)
    (modeApprox τ (fun p => complexify (F p)) (freeSeed δ τ b F) (fun _ => 0) q ∘ χ) p = _
  rw [phaseZeroTensor_coordinate (hz.differentiableAt (by simp))
    ((hχ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)),
    freePhase_zeroTensor h hδ hτ b q (hχV hp), map_add, map_smul, map_smul]
  rfl
lemma chartFree_vanishes {U S : Set Base} {χ : Base → Base} {ψ : Base → ℝ}
    (hsp : ∀ p ∈ U, χ p ∈ tsupport ψ → p ∈ S)
    (δ τ : ℝ) (F : RField 4) (u : Base → ℝ) (q : ℕ) :
    ∀ p ∈ U, p ∉ S → chartFreeAmplitude δ τ F (phaseAmplitude ψ u) q χ p = 0 := by
  intro p hp hn
  have hψ : χ p ∉ tsupport ψ := fun hh => hn (hsp p hp hh)
  change modeApprox τ (fun p => complexify (F p)) (freeSeed δ τ (phaseAmplitude ψ u) F)
    (fun _ => 0) q (χ p) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  have hm := modeApprox_tsupport τ (fun p => complexify (F p))
    (freeSeed δ τ (phaseAmplitude ψ u) F) (fun _ => 0) q hh
  have hzero : tsupport (fun _ : Base => (0 : Fin 3 → ℂ)) = ∅ := by
    simpa only [← Pi.zero_def] using (tsupport_zero : tsupport (0 : Base → Fin 3 → ℂ) = ∅)
  rw [hzero, union_empty] at hm
  have hs : tsupport (freeSeed δ τ (phaseAmplitude ψ u) F) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro x hx
    by_contra hxψ
    have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxψ
    exact hx (by simp [freeSeed, phaseAmplitude, hz])
  exact hψ (hs hm)
lemma phaseZeroTensor_congr_right {n : ℕ} (τ : ℝ) (φ : Base → ℝ)
    {Z W : Field n} {p : Base} (h : Z =ᶠ[nhds p] W) :
    phaseZeroTensor τ φ Z p = phaseZeroTensor τ φ W p := by
  ext i
  simp only [phaseZeroTensor, derivativeAmplitude, h.fderiv_eq, h.self_of_nhds]
lemma phaseZeroTensor_zero {n : ℕ} (τ : ℝ) (φ : Base → ℝ) (p : Base) :
    phaseZeroTensor τ φ (fun _ => (0 : Ambient n)) p = 0 := by
  ext i
  simp [phaseZeroTensor, derivativeAmplitude, zeroPair]
lemma phaseZeroTensor_indicator {n : ℕ} {U S : Set Base} (hU : IsOpen U)
    (hS : IsClosed S) (hSU : S ⊆ U) {Z : Field n}
    (hz : ∀ p ∈ U, p ∉ S → Z p = 0) (τ : ℝ) (φ : Base → ℝ) :
    phaseZeroTensor τ φ (U.indicator Z) = U.indicator (phaseZeroTensor τ φ Z) := by
  classical
  funext p
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp]
    apply phaseZeroTensor_congr_right
    filter_upwards [hU.mem_nhds hp] with x hx
    exact indicator_of_mem hx Z
  · rw [indicator_of_notMem hp]
    have hzero : U.indicator Z =ᶠ[nhds p] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hh => hp (hSU ((tsupport_indicator_subset hS hz) hh)))
    rw [phaseZeroTensor_congr_right τ φ hzero, phaseZeroTensor_zero]
lemma extended_free_mean {F : RField 4} {U V S : Set Base} (hU : IsOpen U)
    (hS : IsClosed S) (hSU : S ⊆ U) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    {ψ u : Base → ℝ} (hb : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) V)
    {χ : Base → Base} (hχ : ContDiffOn ℝ ∞ χ U) (hχV : MapsTo χ U V)
    (hsp : ∀ p ∈ U, χ p ∈ tsupport ψ → p ∈ S)
    {δ τ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ) :
    phaseZeroTensor τ (fun p => (χ p).1)
      (U.indicator (chartFreeAmplitude δ τ F (phaseAmplitude ψ u) q χ)) =
      fun p => δ ^ 2 • U.indicator (chartLeadingTensor (phaseAmplitude ψ u) χ) p +
        δ ^ 2 • U.indicator
          (fun p => pullbackField χ p (meanTensor δ τ F (phaseAmplitude ψ u) q (χ p))) p := by
  classical
  rw [phaseZeroTensor_indicator hU hS hSU (chartFree_vanishes hsp δ τ F u q)]
  funext p
  by_cases hp : p ∈ U
  · simp only [indicator_of_mem hp]
    exact chartFree_zeroTensor hU hF h hb hχ hχV hδ hτ q hp
  · simp only [indicator_of_notMem hp, smul_zero, add_zero]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.QuadraticMean (displacement)
open Set Filter
theorem real_finite_free_mode {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {U : Set Base} (h : RealModeDomain F U) {b : Base → ℝ}
    (hb : ContDiffOn ℝ ∞ b U) (δ : ℝ) {τ s K C : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + q + 1) K)
    (hbV : WeightedBound U s (m + q + 1) C (freeSeed δ τ b F)) :
    let Z := modeApprox τ (fun p => complexify (F p)) (freeSeed δ τ b F) (fun _ => 0) q
    ContDiffOn ℝ ∞ (realOsc τ Z) U ∧
    WeightedBound U τ m (2 ^ m * ((1 + freeModeConstant 4 m K q) * C)) (realOsc τ Z) ∧
    WeightedBound U τ m
      (2 ^ m * (fullErrorConstant 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C))
      (realLinearizedTensor F (realOsc τ Z)) := by
  dsimp only
  have hv := freeSeed_isFree hF h δ τ hb
  have hd := h.complexDomain hF
  have hm := contDiffOn_modeApprox τ hd hv.smooth (f := fun _ => 0) contDiffOn_const q
  have ha := weighted_modeApprox_free hτ (contDiff_complexify hF) hd hs hτs hs1 hK hC
    hv.smooth hv.perpX hv.perpY hv.perpSecond q m hc hbV
  have hzero : WeightedBound U s (m + q + 1) C (fun _ : Base => (0 : Fin 3 → ℂ)) :=
    (weightedBound_zero U s _).mono_const hC
  have hr := weighted_residual_modeApprox hτ (contDiff_complexify hF) hd hs hs1 hK hC
    (f := fun _ => 0) contDiffOn_const hv.smooth hv.perpX hv.perpY hv.perpSecond q m
    hc.toFullModeCoefficientBound hzero hbV
  refine ⟨contDiffOn_realOsc hm τ, ?_, ?_⟩
  · exact weighted_realOsc h.isOpen hτ hτs
      (mul_nonneg (add_nonneg zero_le_one (freeModeConstant_nonneg 4 m q hK)) hC) hm ha
  · have hR := contDiffOn_residual τ hd hm (f := fun _ => 0) contDiffOn_const
    have hpos : 0 ≤ fullErrorConstant 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C := by
      have hcpos := fullErrorConstant_nonneg 4 (m + q) hK
      positivity
    have hr' := weighted_realOsc h.isOpen hτ hτs hpos hR hr
    apply hr'.congr
    intro p hp
    have hx := realLinearized_residual (hF.differentiable (by simp) p)
      (hm.contDiffAt (h.isOpen.mem_nhds hp) |>.differentiableAt (by simp)) τ (fun _ => 0)
    have hz : realOsc τ (fun _ : Base => (0 : Fin 3 → ℂ)) p = 0 := by
      ext i
      simp [realOsc, oscillate, QuadraticMean.realPart]
    rw [hz, sub_zero] at hx
    exact hx
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.QuadraticMean (displacement)
open Set Filter
theorem weighted_chart_free {F : RField 4} {χ e : Base → Base}
    (hFe : ContDiff ℝ ∞ (F ∘ e)) {U V : Set Base} (hU : IsOpen U)
    (h : RealModeDomain (F ∘ e) V)
    (hχ : ContDiffOn ℝ ∞ χ U) (hχV : MapsTo χ U V) (hinv : EqOn (e ∘ χ) id U)
    {b : Base → ℝ} (hb : ContDiffOn ℝ ∞ b V) (δ : ℝ)
    {τ s K C J D : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hD : 0 ≤ D) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify ((F ∘ e) p)) V s (m + q + 1) K)
    (hbV : WeightedBound V s (m + q + 1) C (freeSeed δ τ b (F ∘ e)))
    (hχc : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ U, ‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb : ∀ v, ‖v‖ ≤ 1 → WeightedBound U τ m D (coordDeriv v χ)) :
    let X := displacement τ (fun p => (χ p).1) (chartFreeAmplitude δ τ (F ∘ e) b q χ)
    let E := 2 ^ m * (fullErrorConstant 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiffOn ℝ ∞ X U ∧
    WeightedBound U τ m
      ((m.factorial : ℝ) * (2 ^ m * ((1 + freeModeConstant 4 m K q) * C)) * J ^ m) X ∧
    WeightedBound U τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) * E * J ^ m) * D) * D))
      (realLinearizedTensor F X) := by
  let Z := modeApprox τ (fun p => complexify ((F ∘ e) p))
    (freeSeed δ τ b (F ∘ e)) (fun _ => 0) q
  have hh := real_finite_free_mode hFe h hb δ hτ hs hτs hs1 hK hC q m hc hbV
  dsimp only at hh ⊢
  have hxdef : displacement τ (fun p => (χ p).1)
      (chartFreeAmplitude δ τ (F ∘ e) b q χ) = realOsc τ Z ∘ χ :=
    (realOsc_comp τ Z χ).symm
  rw [hxdef]
  have hsizepos : 0 ≤ 2 ^ m * ((1 + freeModeConstant 4 m K q) * C) := by
    have hpos := freeModeConstant_nonneg 4 m q hK
    positivity
  have herrorpos : 0 ≤ 2 ^ m *
      (fullErrorConstant 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C) := by
    have hpos := fullErrorConstant_nonneg 4 (m + q) hK
    positivity
  have hτ1 := hτs.trans hs1
  have hxsm : ContDiffOn ℝ ∞ (realOsc τ Z) V := hh.1
  have hR := contDiffOn_realLinearizedTensor h.isOpen hFe.contDiffOn hxsm
  have hRC := hR.comp hχ hχV
  refine ⟨hxsm.comp hχ hχV, ?_, ?_⟩
  · change WeightedBound U τ m _ (realOsc τ Z ∘ χ)
    exact hh.2.1.comp_coordinates hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      hsizepos hχ hxsm hχV hχc
  · have hRCB := hh.2.2.comp_coordinates hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      herrorpos hχ hR hχV hχc
    have hpull := weighted_pullbackField_apply hU hτ (by positivity) hD hRC hχ hRCB hχb
    apply hpull.congr
    intro p hp
    have hi : (F ∘ e) ∘ χ =ᶠ[nhds p] F := by
      filter_upwards [hU.mem_nhds hp] with x hx
      exact congrArg F (hinv hx)
    change realLinearizedTensor F (realOsc τ Z ∘ χ) p = _
    rw [← realLinearizedTensor_congr_left hi]
    exact realLinearizedTensor_comp (hFe.differentiable (by simp) (χ p))
      (hxsm.contDiffAt (h.isOpen.mem_nhds (hχV hp)) |>.differentiableAt (by simp))
      (hχ.contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp))
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.RootMean Set Filter
open ClosedSurfaceR4.QuadraticMean (displacement)
lemma realLinearizedTensor_indicator {n : ℕ} {U S : Set Base} (hU : IsOpen U)
    (hS : IsClosed S) (hSU : S ⊆ U) (F X : RField n)
    (hz : ∀ p ∈ U, p ∉ S → X p = 0) :
    realLinearizedTensor F (U.indicator X) = U.indicator (realLinearizedTensor F X) := by
  classical
  funext p
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp]
    apply realLinearizedTensor_congr_right
    filter_upwards [hU.mem_nhds hp] with x hx
    exact indicator_of_mem hx X
  · rw [indicator_of_notMem hp]
    have hzero : U.indicator X =ᶠ[nhds p] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hh => hp (hSU ((tsupport_indicator_subset hS hz) hh)))
    rw [realLinearizedTensor_congr_right hzero, realLinearizedTensor_zero_right]
lemma displacement_indicator {n : ℕ} (U : Set Base) (τ : ℝ) (φ : Base → ℝ) (Z : Field n) :
    displacement τ φ (U.indicator Z) = U.indicator (displacement τ φ Z) := by
  classical
  funext p
  by_cases hp : p ∈ U
  · simp only [indicator_of_mem hp, displacement]
  · rw [indicator_of_notMem hp]
    apply displacement_zero_value
    exact indicator_of_notMem hp Z
theorem weighted_extended_chart_free {F : RField 4} {χ e : Base → Base}
    (hFe : ContDiff ℝ ∞ (F ∘ e)) {U V S : Set Base} (hU : IsOpen U)
    (h : RealModeDomain (F ∘ e) V) (hS : IsClosed S) (hSU : S ⊆ U)
    (hχ : ContDiffOn ℝ ∞ χ U) (hχV : MapsTo χ U V) (hinv : EqOn (e ∘ χ) id U)
    {ψ u : Base → ℝ} (hb : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) V)
    (hsp : ∀ p ∈ U, χ p ∈ tsupport ψ → p ∈ S) (δ : ℝ)
    {τ s K C J D : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hD : 0 ≤ D) (q m : ℕ)
    (hc : ReconstructionCoefficientBound (fun p => complexify ((F ∘ e) p)) V s (m + q + 1) K)
    (hbV : WeightedBound V s (m + q + 1) C (freeSeed δ τ (phaseAmplitude ψ u) (F ∘ e)))
    (hχc : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ U, ‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb : ∀ v, ‖v‖ ≤ 1 → WeightedBound U τ m D (coordDeriv v χ)) :
    let X := displacement τ (fun p => (χ p).1)
      (U.indicator (chartFreeAmplitude δ τ (F ∘ e) (phaseAmplitude ψ u) q χ))
    let E := 2 ^ m * (fullErrorConstant 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiff ℝ ∞ X ∧ tsupport X ⊆ S ∧
    WeightedBound univ τ m
      ((m.factorial : ℝ) * (2 ^ m * ((1 + freeModeConstant 4 m K q) * C)) * J ^ m) X ∧
    WeightedBound univ τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) * E * J ^ m) * D) * D))
      (realLinearizedTensor F X) := by
  dsimp only
  rw [displacement_indicator]
  have hh := weighted_chart_free hFe hU h hχ hχV hinv hb δ hτ hs hτs hs1
    hK hC hJ hD q m hc hbV hχc hχb
  dsimp only at hh
  have hzA := chartFree_vanishes hsp δ τ (F ∘ e) u q
  have hz : ∀ p ∈ U, p ∉ S → displacement τ (fun p => (χ p).1)
      (chartFreeAmplitude δ τ (F ∘ e) (phaseAmplitude ψ u) q χ) p = 0 := by
    intro p hp hn
    exact displacement_zero_value τ _ (hzA p hp hn)
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hsizepos := freeModeConstant_nonneg 4 m q hK
  have herrorpos := fullErrorConstant_nonneg 4 (m + q) hK
  refine ⟨contDiff_indicator_of_support hU hS hSU hh.1 hz,
    tsupport_indicator_subset hS hz,
    hh.2.1.indicator_of_support hU hS hSU (by positivity) hz, ?_⟩
  rw [realLinearizedTensor_indicator hU hS hSU _ _ hz]
  apply hh.2.2.indicator_of_support hU hS hSU (by positivity)
  intro p hp hn
  have heq : displacement τ (fun p => (χ p).1)
      (chartFreeAmplitude δ τ (F ∘ e) (phaseAmplitude ψ u) q χ) =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp, hS.isOpen_compl.mem_nhds hn] with x hxU hxS
    exact hz x hxU hxS
  rw [realLinearizedTensor_congr_right heq, realLinearizedTensor_zero_right]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean
open Set
public structure LocalBounds (U V : Set Base) (s r ρ R : ℝ) (reference : Base → Tensor)
    (F : RField 4) (ψ : Base → ℝ) (Q : Base → Tensor →L[ℝ] ℝ) (χ e : Base → Base) : Prop where
  openU : IsOpen U
  smoothF : ContDiff ℝ ∞ F
  domain : RealModeDomain F V
  smoothPsi : ContDiffOn ℝ ∞ ψ V
  smoothQ : ContDiffOn ℝ ∞ Q V
  smoothChi : ContDiffOn ℝ ∞ χ U
  smoothInv : ContDiffOn ℝ ∞ e V
  chiInto : MapsTo χ U V
  invInto : MapsTo e V U
  smoothPullback : ContDiffOn ℝ ∞ (pullbackField χ) U
  margin : ∀ p ∈ V, ρ + ‖Q p‖ * r ≤ coefficient Q e reference p ∧
    coefficient Q e reference p ≤ R - ‖Q p‖ * r
public structure Budgets (U V : Set Base) (s : ℝ) (F : RField 4) (ψ : Base → ℝ)
    (Q : Base → Tensor →L[ℝ] ℝ) (χ e : Base → Base) where
  inv : ℕ → ℝ
  chi : ℕ → ℝ
  psi : ℕ → ℝ
  forms : ℕ → ℝ
  pull : ℕ → ℝ
  normal : ℕ → ℝ
  mode : ℕ → ℝ
  inv_pos : ∀ m, 1 ≤ inv m
  chi_pos : ∀ m, 1 ≤ chi m
  psi_pos : ∀ m, 1 ≤ psi m
  forms_pos : ∀ m, 1 ≤ forms m
  pull_pos : ∀ m, 1 ≤ pull m
  normal_pos : ∀ m, 1 ≤ normal m
  mode_pos : ∀ m, 1 ≤ mode m
  inv_bound : ∀ m j, 1 ≤ j → j ≤ m → ∀ p ∈ V, ‖iteratedFDerivWithin ℝ j e V p‖ ≤ inv m
  chi_bound : ∀ m j, 1 ≤ j → j ≤ m → ∀ p ∈ U, ‖iteratedFDerivWithin ℝ j χ U p‖ ≤ chi m
  psi_bound : ∀ m, WeightedBound V s m (psi m) ψ
  forms_bound : ∀ m, WeightedBound V s m (forms m) Q
  pull_bound : ∀ m, WeightedBound U s m (pull m) (pullbackField χ)
  normal_bound : ∀ m, WeightedBound V s m (normal m) (freeNormal F)
  mode_bound : ∀ m, ReconstructionCoefficientBound (fun p => complexify (F p)) V s m (mode m)
variable {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
  {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
public def inputFactor (d : Budgets U V s F ψ Q χ e) (m : ℕ) : ℝ :=
  2 ^ m * d.forms m * (m.factorial : ℝ) * d.inv m ^ m
lemma inputFactor_nonneg (d : Budgets U V s F ψ Q χ e) (m : ℕ) : 0 ≤ inputFactor d m := by
  have hp := le_trans zero_le_one (d.forms_pos m)
  have hj := le_trans zero_le_one (d.inv_pos m)
  unfold inputFactor
  positivity
lemma LocalBounds.amplitude_smooth (h : LocalBounds U V s r ρ R reference F ψ Q χ e)
    (hρ : 0 < ρ) {A : Base → Tensor} (hA : ContDiffOn ℝ ∞ A U)
    (hball : InTrialBall U reference r A) :
    ContDiffOn ℝ ∞ (phaseAmplitude ψ (coefficient Q e A)) V := by
  have hR := coefficient_trial_range h.invInto h.margin hball
  exact contDiffOn_phaseAmplitude h.smoothPsi
    (contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto hA)
    (fun p hp => hρ.trans_le (hR hp).1)
theorem LocalBounds.amplitude_bounds
    (h : LocalBounds U V s r ρ R reference F ψ Q χ e)
    (d : Budgets U V s F ψ Q χ e) (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (n : ℕ) (C : ℝ) :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ (A B : Base → Tensor) (D : ℝ), 0 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U →
      InTrialBall U reference r A → InTrialBall U reference r B →
      WeightedBound U s n C A → WeightedBound U s n C B →
      WeightedBound U s n D (A - B) →
      WeightedBound V s n A0 (phaseAmplitude ψ (coefficient Q e A)) ∧
      WeightedBound V s n A0 (phaseAmplitude ψ (coefficient Q e B)) ∧
      WeightedBound V s n (A0 * inputFactor d n * D)
        (fun p => phaseAmplitude ψ (coefficient Q e A) p - phaseAmplitude ψ (coefficient Q e B) p) := by
  let C' := max 1 (inputFactor d n * C)
  obtain ⟨A0, hA0, hb⟩ := compact_amplitude_bounds (R := R) h.domain.isOpen.uniqueDiffOn hρ
    (show 1 ≤ C' from le_max_left _ _) (le_trans zero_le_one (d.psi_pos n)) n
  refine ⟨A0, hA0, ?_⟩
  intro A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hcoeff (X : Base → Tensor) (hX : ContDiffOn ℝ ∞ X U)
      (hbX : WeightedBound U s n C X) : WeightedBound V s n C' (coefficient Q e X) :=
    (weighted_coefficient h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
      (d.inv_pos n) (le_trans zero_le_one (d.forms_pos n)) hC h.smoothQ h.smoothInv
      h.invInto hX (d.inv_bound n) (d.forms_bound n) hbX).mono_const (le_max_right _ _)
  have hdiff := weighted_coefficient_difference h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn
    hs hs1 (d.inv_pos n) (le_trans zero_le_one (d.forms_pos n)) hD h.smoothQ h.smoothInv
    h.invInto hA hB (d.inv_bound n) (d.forms_bound n) hbD
  have hu := contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto hA
  have hv := contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto hB
  have hh := hb s (inputFactor d n * D) ψ (coefficient Q e A) (coefficient Q e B) hs
    (mul_nonneg (inputFactor_nonneg d n) hD) h.smoothPsi hu hv
    (coefficient_trial_range h.invInto h.margin hballA)
    (coefficient_trial_range h.invInto h.margin hballB) (d.psi_bound n) (hcoeff A hA hbA)
    (hcoeff B hB hbB) hdiff
  refine ⟨hh.1, hh.2.1, ?_⟩
  simpa only [mul_assoc] using hh.2.2
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean
open Set
variable {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
  {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
public def outputFactor (d : Budgets U V s F ψ Q χ e) (m : ℕ) : ℝ :=
  2 ^ m * d.pull m * (m.factorial : ℝ) * d.chi m ^ m
lemma outputFactor_nonneg (d : Budgets U V s F ψ Q χ e) (m : ℕ) : 0 ≤ outputFactor d m := by
  have hp := le_trans zero_le_one (d.pull_pos m)
  have hj := le_trans zero_le_one (d.chi_pos m)
  unfold outputFactor
  positivity
lemma LocalBounds.transport_bound (h : LocalBounds U V s r ρ R reference F ψ Q χ e)
    (d : Budgets U V s F ψ Q χ e) (hs : 0 < s) (hs1 : s ≤ 1)
    {m : ℕ} {D : ℝ} {g : Base → Tensor} (hD : 0 ≤ D) (hg : ContDiffOn ℝ ∞ g V)
    (hb : WeightedBound V s m D g) : WeightedBound U s m (outputFactor d m * D)
      (fun p => pullbackField χ p (g (χ p))) := by
  have hc := hb.comp_coordinates h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
    (d.chi_pos m) hD h.smoothChi hg h.chiInto (d.chi_bound m)
  have hchi := le_trans zero_le_one (d.chi_pos m)
  have hh := (d.pull_bound m).clm_apply h.openU.uniqueDiffOn hs.le
    (le_trans zero_le_one (d.pull_pos m)) (by positivity) h.smoothPullback
    (hg.comp h.smoothChi h.chiInto) hc
  convert hh using 1 <;> try rfl
  dsimp [outputFactor]
  ring
lemma LocalBounds.mean_smooth (h : LocalBounds U V s r ρ R reference F ψ Q χ e)
    (hρ : 0 < ρ) {A : Base → Tensor} (hA : ContDiffOn ℝ ∞ A U)
    (hball : InTrialBall U reference r A) (δ : ℝ) (q : ℕ) (η : ℝ) :
    ContDiffOn ℝ ∞ (meanTerm δ s F ψ Q χ e q η A) U := by
  exact h.smoothPullback.clm_apply
    ((contDiffOn_meanTensor h.smoothF h.domain (h.amplitude_smooth hρ hA hball) δ (η * s) q).comp
      h.smoothChi h.chiInto)
theorem LocalBounds.mean_estimates (h : LocalBounds U V s r ρ R reference F ψ Q χ e)
    (d : Budgets U V s F ψ Q χ e) (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ)
    {δ : ℝ} (hδ : 0 < δ) (q m : ℕ) (C : ℝ) :
    ∃ β κ : ℝ, 1 ≤ β ∧ 1 ≤ κ ∧ ∀ (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (A B : Base → Tensor) (D : ℝ), 0 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U →
      InTrialBall U reference r A → InTrialBall U reference r B →
      WeightedBound U s (m + (q + 2)) C A → WeightedBound U s (m + (q + 2)) C B →
      WeightedBound U s (m + (q + 2)) D (A - B) →
      WeightedBound U s m (η * β) (meanTerm δ s F ψ Q χ e q η A) ∧
      WeightedBound U s m (κ * η * D)
        (meanTerm δ s F ψ Q χ e q η A - meanTerm δ s F ψ Q χ e q η B) := by
  let n := m + q + 2
  obtain ⟨a, ha, hb⟩ := h.amplitude_bounds d hs hs1 hρ n C
  let Z := meanErrorConstant 4 m (d.mode n) q * (Real.sqrt 2 * 2 ^ n * d.normal n) ^ 2 * a ^ 2
  have hz : 0 ≤ Z := mul_nonneg (mul_nonneg
    (meanErrorConstant_nonneg 4 m q (le_trans zero_le_one (d.mode_pos n))) (sq_nonneg _)) (sq_nonneg _)
  refine ⟨max 1 (outputFactor d m * Z), max 1 (outputFactor d m * (2 * Z * inputFactor d n)),
    le_max_left _ _, le_max_left _ _, ?_⟩
  intro η hη hη1 A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hn : m + (q + 2) = n := by dsimp [n]; omega
  rw [hn] at hbA hbB hbD
  obtain ⟨haA, haB, haD⟩ := hb A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hsa := h.amplitude_smooth hρ hA hballA
  have hsb := h.amplitude_smooth hρ hB hballB
  have hτs : η * s ≤ s := by nlinarith
  have hcancel : η * s / s = η := mul_div_cancel_right₀ _ hs.ne'
  have hval := weighted_meanTensor h.smoothF h.domain hsa hδ (mul_pos hη hs) hs hτs hs1
    (le_trans zero_le_one (d.mode_pos n)) (le_trans zero_le_one ha)
    (le_trans zero_le_one (d.normal_pos n)) q m (d.mode_bound n) haA (d.normal_bound n)
  have hval' : WeightedBound V s m (Z * η)
      (meanTensor δ (η * s) F (phaseAmplitude ψ (coefficient Q e A)) q) := by
    convert hval using 1
    rw [hcancel]
    dsimp [Z, n]
    ring
  have hv := h.transport_bound d hs hs1 (mul_nonneg hz hη.le)
    (contDiffOn_meanTensor h.smoothF h.domain hsa δ (η * s) q) hval'
  have hdiff := weighted_meanTensor_difference h.smoothF h.domain hsa hsb hδ
    (mul_pos hη hs) hs hτs hs1 (le_trans zero_le_one (d.mode_pos n))
    (le_trans zero_le_one ha) (mul_nonneg (mul_nonneg (le_trans zero_le_one ha)
      (inputFactor_nonneg d n)) hD) (le_trans zero_le_one (d.normal_pos n)) q m
    (d.mode_bound n) haA haB haD (d.normal_bound n)
  have hdiff' : WeightedBound V s m (2 * Z * inputFactor d n * D * η)
      (fun p => meanTensor δ (η * s) F (phaseAmplitude ψ (coefficient Q e A)) q p -
        meanTensor δ (η * s) F (phaseAmplitude ψ (coefficient Q e B)) q p) := by
    convert hdiff using 1
    rw [hcancel]
    dsimp [Z, n]
    ring
  have hi := inputFactor_nonneg d n
  have hd := h.transport_bound d hs hs1 (by positivity)
    ((contDiffOn_meanTensor h.smoothF h.domain hsa δ (η * s) q).sub
      (contDiffOn_meanTensor h.smoothF h.domain hsb δ (η * s) q)) hdiff'
  constructor
  · apply hv.mono_const
    calc
      _ = η * (outputFactor d m * Z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
  · have hbound : outputFactor d m * (2 * Z * inputFactor d n * D * η) ≤
        max 1 (outputFactor d m * (2 * Z * inputFactor d n)) * η * D := by
      calc
        _ = (outputFactor d m * (2 * Z * inputFactor d n)) * (η * D) := by ring
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right 1
          (outputFactor d m * (2 * Z * inputFactor d n))) (mul_nonneg hη.le hD)
    apply (hd.mono_const hbound).congr
    intro p hp
    exact (map_sub (pullbackField χ p) _ _).symm
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean
open Set
theorem actual_local_mean_bounds {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
    {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
    (h : LocalBounds U V s r ρ R reference F ψ Q χ e)
    (d : Budgets U V s F ψ Q χ e) (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ)
    {δ : ℝ} (hδ : 0 < δ) (q : ℕ) :
    ∃ B K : ℕ → ℝ → ℝ, MeanBounds U s reference r (q + 2)
      (meanTerm δ s F ψ Q χ e q) B K := by
  choose β κ hβ hκ hb using fun m C => h.mean_estimates d hs hs1 hρ hδ q m C
  refine ⟨β, κ, ?_⟩
  constructor
  · intro m C hC
    exact hβ m C
  · intro m C hC
    exact hκ m C
  · intro η hη hη1 A hA hball
    exact h.mean_smooth hρ hA hball δ q η
  · intro η hη hη1 m C A hC hA hball hAB
    have hzero : WeightedBound U s (m + (q + 2)) 0 (A - A) := by
      apply (weightedBound_zero U s (m + (q + 2)) (F := Tensor)).congr
      intro p hp
      simp
    exact (hb m C η hη hη1 A A 0 (le_trans zero_le_one hC) le_rfl hA hA hball hball
      hAB hAB hzero).1
  · intro η hη hη1 m C D A B hC hD hA hB hballA hballB hbA hbB hbD
    exact (hb m C η hη hη1 A B D (le_trans zero_le_one hC) hD hA hB hballA hballB
      hbA hbB hbD).2
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.RootMean Set Filter
open ClosedSurfaceR4.QuadraticMean (displacement sumDisplacement)
public structure SupportedFreeChart (F : RField 4) (φ ψ : Base → ℝ) (S : Set Base) where
  U : Set Base
  V : Set Base
  χ : Base → Base
  e : Base → Base
  openU : IsOpen U
  closedS : IsClosed S
  supportU : S ⊆ U
  smoothFe : ContDiff ℝ ∞ (F ∘ e)
  domain : RealModeDomain (F ∘ e) V
  smoothχ : ContDiffOn ℝ ∞ χ U
  maps : MapsTo χ U V
  inverse : EqOn (e ∘ χ) id U
  phase : ∀ p ∈ U, (χ p).1 = φ p
  cutoff : ∀ p ∈ U, χ p ∈ tsupport ψ → p ∈ S
public def SupportedFreeChart.amplitude {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) (u : Base → ℝ) (δ τ : ℝ) (q : ℕ) : Field 4 :=
  c.U.indicator (chartFreeAmplitude δ τ (F ∘ c.e) (phaseAmplitude ψ u) q c.χ)
public structure FreeBudget {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) (u : Base → ℝ) (τ s : ℝ) (q m : ℕ) where
  K : ℝ
  C : ℝ
  N : ℝ
  J : ℝ
  D : ℝ
  nonnegK : 0 ≤ K
  nonnegC : 0 ≤ C
  nonnegN : 0 ≤ N
  oneLEJ : 1 ≤ J
  nonnegD : 0 ≤ D
  smoothAmplitude : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) c.V
  coefficients : ReconstructionCoefficientBound (fun p => complexify ((F ∘ c.e) p))
    c.V s (m + q + 1) K
  amplitude : WeightedBound c.V s (m + q + 1) C (phaseAmplitude ψ u)
  normal : WeightedBound c.V s (m + q + 1) N (freeNormal (F ∘ c.e))
  coordinate : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ c.U,
    ‖iteratedFDerivWithin ℝ j c.χ c.U p‖ ≤ J
  coordinateDerivative : ∀ v, ‖v‖ ≤ 1 → WeightedBound c.U τ m D (coordDeriv v c.χ)
public def FreeBudget.seedConstant {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : ℝ := Real.sqrt 2 * 2 ^ (m + q + 1) * b.C * b.N
public def FreeBudget.size {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : ℝ :=
  (m.factorial : ℝ) * (2 ^ m * ((1 + freeModeConstant 4 m b.K q) * b.seedConstant)) * b.J ^ m
public def FreeBudget.residual {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : ℝ :=
  4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) *
    (2 ^ m * (fullErrorConstant 4 (m + q) b.K ^ (q + 1) * (τ / s) ^ (q + 1) * b.seedConstant)) *
    b.J ^ m) * b.D) * b.D)
lemma SupportedFreeChart.amplitude_smooth {F : RField 4} {φ ψ u : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) (hu : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) c.V)
    (δ τ : ℝ) (q : ℕ) :
    ContDiff ℝ ∞ (c.amplitude u δ τ q) ∧ tsupport (c.amplitude u δ τ q) ⊆ S := by
  have hz := chartFree_vanishes c.cutoff δ τ (F ∘ c.e) u q
  exact ⟨contDiff_indicator_of_support c.openU c.closedS c.supportU
    (contDiffOn_chartFreeAmplitude c.smoothFe c.domain hu c.smoothχ c.maps δ τ q) hz,
    tsupport_indicator_subset c.closedS hz⟩
theorem SupportedFreeChart.displacement_spec {F : RField 4} {φ ψ u : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) {δ τ s : ℝ} (hδ : 0 ≤ δ)
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) {q m : ℕ}
    (b : FreeBudget c u τ s q m) :
    let X := displacement τ φ (c.amplitude u δ τ q)
    ContDiff ℝ ∞ X ∧ tsupport X ⊆ S ∧
    WeightedBound univ τ m (b.size * (δ * τ)) X ∧
    WeightedBound univ τ m (b.residual * (δ * τ)) (realLinearizedTensor F X) := by
  have hbV := weighted_freeSeed c.smoothFe c.domain hδ hτ.le hs b.nonnegC b.nonnegN
    b.smoothAmplitude b.amplitude b.normal
  have hseedpos : 0 ≤ b.seedConstant := by
    dsimp [FreeBudget.seedConstant]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) b.nonnegC) b.nonnegN
  have hh := weighted_extended_chart_free c.smoothFe c.openU c.domain c.closedS c.supportU
    c.smoothχ c.maps c.inverse b.smoothAmplitude c.cutoff δ hτ hs hτs hs1 b.nonnegK
    (mul_nonneg hseedpos (mul_nonneg hδ hτ.le)) b.oneLEJ b.nonnegD q m b.coefficients hbV
    b.coordinate b.coordinateDerivative
  dsimp only at hh ⊢
  have he : displacement τ (fun p => (c.χ p).1) (c.amplitude u δ τ q) =
      displacement τ φ (c.amplitude u δ τ q) := by
    funext p
    by_cases hp : p ∈ c.U
    · simp only [displacement, c.phase p hp]
    · have hz : c.amplitude u δ τ q p = 0 := indicator_of_notMem hp _
      rw [displacement_zero_value τ _ hz, displacement_zero_value τ _ hz]
  simp only [SupportedFreeChart.amplitude] at he ⊢
  rw [he] at hh
  refine ⟨hh.1, hh.2.1, ?_, ?_⟩
  · convert hh.2.2.1 using 1; simp only [FreeBudget.size, FreeBudget.seedConstant]; ring
  · convert hh.2.2.2 using 1; simp only [FreeBudget.residual, FreeBudget.seedConstant]; ring
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.RootMean Set Filter
open ClosedSurfaceR4.QuadraticMean (displacement sumDisplacement)
theorem finite_free_displacement {ι : Type*} [Fintype ι] {F : RField 4}
    (hF : ContDiff ℝ ∞ F) {φ ψ u : ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    {δ τ s : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (q m : ℕ) (b : ∀ i, FreeBudget (c i) (u i) τ s q m) :
    let Z := fun i => (c i).amplitude (u i) δ τ q
    let X := sumDisplacement τ φ Z
    (∀ i, ContDiff ℝ ∞ (Z i) ∧ tsupport (Z i) ⊆ S i) ∧
    ContDiff ℝ ∞ X ∧ tsupport X ⊆ ⋃ i, S i ∧
    WeightedBound univ τ m ((∑ i, (b i).size) * (δ * τ)) X ∧
    WeightedBound univ τ m ((∑ i, (b i).residual) * (δ * τ)) (realLinearizedTensor F X) := by
  classical
  dsimp only
  have hh (i) := (c i).displacement_spec hδ hτ hs hτs hs1 (b i)
  have hsm := fun i => (hh i).1
  refine ⟨fun i => (c i).amplitude_smooth (b i).smoothAmplitude δ τ q,
    ContDiff.sum (fun i _ => hsm i), ?_, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i => (c i).closedS)
    intro p hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport
      (fun hh' => hn (mem_iUnion.mpr ⟨i, (hh i).2.1 hh'⟩))
  · have hb := WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _ => (hsm i).contDiffOn) (fun i _ => (hh i).2.2.1)
    rwa [← Finset.sum_mul] at hb
  · have he (p) : realLinearizedTensor F
        (sumDisplacement τ φ (fun i => (c i).amplitude (u i) δ τ q)) p =
        ∑ i, realLinearizedTensor F (displacement τ (φ i) ((c i).amplitude (u i) δ τ q)) p :=
      realLinearized_sum_right F (fun i => (hsm i).differentiable (by simp) p)
    have hb := WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _ => contDiffOn_realLinearizedTensor isOpen_univ hF.contDiffOn (hsm i).contDiffOn)
      (fun i _ => (hh i).2.2.2)
    rw [← Finset.sum_mul] at hb
    apply hb.congr
    intro p _
    exact he p
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.RootMean Set Filter
public def FreeBudget.slowSize {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : ℝ :=
  (m.factorial : ℝ) * ((1 + freeModeConstant 4 m b.K q) * b.seedConstant) * b.J ^ m
lemma SupportedFreeChart.amplitude_bound {F : RField 4} {φ ψ u : Base → ℝ} {S : Set Base}
    (c : SupportedFreeChart F φ ψ S) {δ τ s : ℝ} (hδ : 0 ≤ δ)
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1) {q m : ℕ}
    (b : FreeBudget c u τ s q m) :
    WeightedBound univ s m (b.slowSize * (δ * τ)) (c.amplitude u δ τ q) := by
  have hv := freeSeed_isFree c.smoothFe c.domain δ τ b.smoothAmplitude
  have hd := c.domain.complexDomain c.smoothFe
  have hm := contDiffOn_modeApprox τ hd hv.smooth (f := fun _ => 0) contDiffOn_const q
  have hseedpos : 0 ≤ b.seedConstant := by
    unfold FreeBudget.seedConstant
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) b.nonnegC) b.nonnegN
  have hbV := weighted_freeSeed c.smoothFe c.domain hδ hτ.le hs b.nonnegC b.nonnegN
    b.smoothAmplitude b.amplitude b.normal
  have hbA := weighted_modeApprox_free hτ (contDiff_complexify c.smoothFe) hd hs hτs hs1
    b.nonnegK (mul_nonneg hseedpos (mul_nonneg hδ hτ.le))
    hv.smooth hv.perpX hv.perpY hv.perpSecond q m b.coefficients hbV
  have hcpos := freeModeConstant_nonneg 4 m q b.nonnegK
  have hcomp := hbA.comp_coordinates c.openU.uniqueDiffOn hd.isOpen.uniqueDiffOn hs hs1
    b.oneLEJ (by positivity) c.smoothχ hm c.maps b.coordinate
  have hJ := zero_le_one.trans b.oneLEJ
  have hz := chartFree_vanishes c.cutoff δ τ (F ∘ c.e) u q
  have hext := hcomp.indicator_of_support c.openU c.closedS c.supportU (by positivity) hz
  convert hext using 1 <;> (try simp only [FreeBudget.slowSize, FreeBudget.seedConstant]) <;> first | rfl | ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
namespace ClosedSurfaceR4
open Set Manifold
open scoped ContDiff Topology
open SmallModes RealModes RootMean
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
theorem contMDiff_indicator_of_support {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {O S : Set M} {Z : M → V}
    (hO : IsOpen O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hZ : ContMDiffOn planeModel 𝓘(ℝ, V) ∞ Z O)
    (hz : ∀ x ∈ O, x ∉ S → Z x = 0) :
    ContMDiff planeModel 𝓘(ℝ, V) ∞ (O.indicator Z) ∧
      tsupport (O.indicator Z) ⊆ S := by
  classical
  have hs : tsupport (O.indicator Z) ⊆ S := by
    apply closure_minimal _ hS
    intro x hx
    by_contra hxS
    by_cases hxO : x ∈ O
    · exact hx (by rw [indicator_of_mem hxO, hz x hxO hxS])
    · exact hx (indicator_of_notMem hxO Z)
  refine ⟨contMDiff_of_tsupport (fun x hx => ?_), hs⟩
  have hxO : x ∈ O := hSO (hs hx)
  apply ((hZ x hxO).contMDiffAt (hO.mem_nhds hxO)).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hxO] with y hy
  exact indicator_of_mem hy Z
public structure ManifoldFreeChart (F : M → Space) (S : Set M) where
  source : Set M
  target : Set SmallModes.Base
  coord : M → SmallModes.Base
  model : RField 4
  open_source : IsOpen source
  closed_support : IsClosed S
  support_source : S ⊆ source
  smooth_coord : ContMDiffOn planeModel 𝓘(ℝ, SmallModes.Base) ∞ coord source
  coord_target : MapsTo coord source target
  smooth_model : ContDiff ℝ ∞ model
  model_domain : RealModeDomain model target
  represents : EqOn (model ∘ coord) (spaceCoordinates ∘ F) source
namespace ManifoldFreeChart
variable {F : M → Space} {S : Set M}
public def increment (c : ManifoldFreeChart F S) (ψ u : SmallModes.Base → ℝ)
    (δ τ : ℝ) (q : ℕ) : M → Space :=
  c.source.indicator (fun x => spaceCoordinates.symm
    (realOsc τ (modeApprox τ (fun y => complexify (c.model y))
      (freeSeed δ τ (phaseAmplitude ψ u) c.model) (fun _ => 0) q) (c.coord x)))
theorem increment_smooth_support (c : ManifoldFreeChart F S)
    {ψ u : SmallModes.Base → ℝ}
    (hb : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) c.target)
    (hsp : ∀ x ∈ c.source, c.coord x ∈ tsupport ψ → x ∈ S)
    (δ τ : ℝ) (q : ℕ) :
    ContMDiff planeModel spaceModel ∞ (c.increment ψ u δ τ q) ∧
      tsupport (c.increment ψ u δ τ q) ⊆ S := by
  have hv := freeSeed_isFree c.smooth_model c.model_domain δ τ hb
  have hz := contDiffOn_modeApprox τ (c.model_domain.complexDomain c.smooth_model)
    hv.smooth (f := fun _ => 0) contDiffOn_const q
  have hr := contDiffOn_realOsc hz τ
  have hloc := spaceCoordinates.symm.contDiff.contMDiff.comp_contMDiffOn
    (hr.contMDiffOn.comp c.smooth_coord c.coord_target)
  apply contMDiff_indicator_of_support c.open_source c.closed_support c.support_source hloc
  intro x hx hxS
  have hxψ : c.coord x ∉ tsupport ψ := fun hp => hxS (hsp x hx hp)
  have hm : modeApprox τ (fun y => complexify (c.model y))
      (freeSeed δ τ (phaseAmplitude ψ u) c.model) (fun _ => 0) q (c.coord x) = 0 := by
    simpa only [chartFreeAmplitude, Function.comp_apply, id_eq] using
      chartFree_vanishes (U := Set.univ) (S := tsupport ψ) (χ := id)
        (fun _ _ hp => hp) δ τ c.model u q (c.coord x) (Set.mem_univ _) hxψ
  change spaceCoordinates.symm (realOsc τ (modeApprox τ
    (fun y => complexify (c.model y))
    (freeSeed δ τ (phaseAmplitude ψ u) c.model) (fun _ => 0) q) (c.coord x)) = 0
  simp only [realOsc, oscillate, hm, smul_zero]
  have hzreal : QuadraticMean.realPart (0 : Fin 4 → ℂ) = 0 := by ext i; rfl
  rw [hzreal, map_zero]
theorem increment_eq_on_source (c : ManifoldFreeChart F S)
    (ψ u : SmallModes.Base → ℝ) (δ τ : ℝ) (q : ℕ)
    {x : M} (hx : x ∈ c.source) :
    spaceCoordinates (c.increment ψ u δ τ q x) =
      realOsc τ (modeApprox τ (fun y => complexify (c.model y))
        (freeSeed δ τ (phaseAmplitude ψ u) c.model) (fun _ => 0) q) (c.coord x) := by
  rw [increment, indicator_of_mem hx, spaceCoordinates.apply_symm_apply]
theorem increment_hasCompactSupport (c : ManifoldFreeChart F S)
    (hS : IsCompact S) {ψ u : SmallModes.Base → ℝ}
    (hb : ContDiffOn ℝ ∞ (phaseAmplitude ψ u) c.target)
    (hsp : ∀ x ∈ c.source, c.coord x ∈ tsupport ψ → x ∈ S)
    (δ τ : ℝ) (q : ℕ) : HasCompactSupport (c.increment ψ u δ τ q) :=
  hS.of_isClosed_subset isClosed_closure (c.increment_smooth_support hb hsp δ τ q).2
end ManifoldFreeChart
theorem finite_free_increment_smooth_support {ι : Type*} [Fintype ι]
    {F : M → Space} {S : ι → Set M} (c : ∀ i, ManifoldFreeChart F (S i))
    (ψ u : ι → SmallModes.Base → ℝ)
    (hb : ∀ i, ContDiffOn ℝ ∞ (phaseAmplitude (ψ i) (u i)) (c i).target)
    (hsp : ∀ i x, x ∈ (c i).source → (c i).coord x ∈ tsupport (ψ i) → x ∈ S i)
    (δ τ : ℝ) (q : ℕ) :
    ContMDiff planeModel spaceModel ∞ (fun x => ∑ i, (c i).increment (ψ i) (u i) δ τ q x) ∧
      tsupport (fun x => ∑ i, (c i).increment (ψ i) (u i) δ τ q x) ⊆ ⋃ i, S i := by
  classical
  have hloc (i) := (c i).increment_smooth_support (hb i) (hsp i) δ τ q
  refine ⟨ContMDiff.sum (fun i _ => (hloc i).1), ?_⟩
  apply closure_minimal _ (isClosed_iUnion_of_finite (fun i => (c i).closed_support))
  intro x hx
  by_contra hnot
  have hz (i : ι) : (c i).increment (ψ i) (u i) δ τ q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hnot (mem_iUnion.mpr ⟨i, (hloc i).2 h⟩))
  exact hx (by simp only [hz, Finset.sum_const_zero])
end ClosedSurfaceR4
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma weightedBound_const (U : Set A) (s : ℝ) (m : ℕ) (c : E) :
    WeightedBound U s m ‖c‖ (fun _ => c) := by
  intro j _ x _
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero]
    exact le_rfl
  · rw [iteratedFDerivWithin_const_of_ne hj]
    simp [norm_nonneg c]
lemma WeightedBound.smul_real {U : Set A} (hU : UniqueDiffOn ℝ U)
    {s C D : ℝ} {m : ℕ} {c : A → ℝ} {f : A → E}
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ContDiffOn ℝ ∞ c U) (hf : ContDiffOn ℝ ∞ f U)
    (hbc : WeightedBound U s m C c) (hbf : WeightedBound U s m D f) :
    WeightedBound U s m (2 ^ m * C * D) (fun x => c x • f x) := by
  have h := hbc.bilinear hU hs hC hD hc hf hbf (ContinuousLinearMap.lsmul ℝ ℝ)
  apply h.mono_const
  exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.opNorm_lsmul_le
lemma WeightedBound.finset_prod {ι : Type*} {U : Set A} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} {m : ℕ} (hs : 0 ≤ s) (a : Finset ι) (C : ι → ℝ) (f : ι → A → ℝ)
    (hC : ∀ i ∈ a, 0 ≤ C i) (hf : ∀ i ∈ a, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ i ∈ a, WeightedBound U s m (C i) (f i)) :
    WeightedBound U s m ((2 ^ m) ^ a.card * ∏ i ∈ a, C i) (fun x => ∏ i ∈ a, f i x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using weightedBound_const U s m (1 : ℝ)
  | @insert i a hi ih =>
    have hCa : ∀ j ∈ a, 0 ≤ C j := fun j hj => hC j (Finset.mem_insert_of_mem hj)
    have hfa : ∀ j ∈ a, ContDiffOn ℝ ∞ (f j) U :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hba : ∀ j ∈ a, WeightedBound U s m (C j) (f j) :=
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hh := (hb i (Finset.mem_insert_self i a)).mul_real hU hs
      (hC i (Finset.mem_insert_self i a))
      (mul_nonneg (by positivity) (Finset.prod_nonneg hCa))
      (hf i (Finset.mem_insert_self i a)) (contDiffOn_prod hfa) (ih hCa hfa hba)
    have he : 2 ^ m * C i * ((2 ^ m) ^ a.card * ∏ j ∈ a, C j) =
        (2 ^ m) ^ (a.card + 1) * (C i * ∏ j ∈ a, C j) := by rw [pow_succ]; ring
    rw [he] at hh
    simpa only [Finset.card_insert_of_notMem hi, Finset.prod_insert hi] using hh
lemma WeightedBound.finset_prod_losses {ι : Type*} {U : Set A} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} {m : ℕ} (hs : 0 < s) (a : Finset ι) (C : ι → ℝ) (p : ι → ℕ)
    (f : ι → A → ℝ) (hC : ∀ i ∈ a, 0 ≤ C i)
    (hf : ∀ i ∈ a, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ i ∈ a, WeightedBound U s m (C i / s ^ p i) (f i)) :
    WeightedBound U s m
      (((2 ^ m) ^ a.card * ∏ i ∈ a, C i) / s ^ (∑ i ∈ a, p i))
      (fun x => ∏ i ∈ a, f i x) := by
  have h := WeightedBound.finset_prod hU hs.le a (fun i => C i / s ^ p i) f
    (fun i hi => div_nonneg (hC i hi) (pow_nonneg hs.le _)) hf hb
  simpa only [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, mul_div_assoc] using h
lemma WeightedBound.finset_sum_losses {ι : Type*} {U : Set A} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} {m p : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (a : Finset ι)
    (C : ι → ℝ) (loss : ι → ℕ) (f : ι → A → E)
    (hC : ∀ i ∈ a, 0 ≤ C i) (hp : ∀ i ∈ a, loss i ≤ p)
    (hf : ∀ i ∈ a, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ i ∈ a, WeightedBound U s m (C i / s ^ loss i) (f i)) :
    WeightedBound U s m ((∑ i ∈ a, C i) / s ^ p) (fun x => ∑ i ∈ a, f i x) := by
  have hm (i : ι) (hi : i ∈ a) : WeightedBound U s m (C i / s ^ p) (f i) := by
    apply (hb i hi).mono_const
    exact div_le_div_of_nonneg_left (hC i hi) (pow_pos hs p)
      (pow_le_pow_of_le_one hs.le hs1 (hp i hi))
  simpa only [Finset.sum_div] using
    WeightedBound.finset_sum hU hs.le a (fun i => C i / s ^ p) f hf hm
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.WeightedEstimates
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def iteratedDirectional : List A → (A → E) → A → E
  | [], f => f
  | v :: vs, f => fun x => fderiv ℝ (iteratedDirectional vs f) x v
lemma contDiffOn_iteratedDirectional {U : Set A} (hU : IsOpen U) {f : A → E}
    (hf : ContDiffOn ℝ ∞ f U) (vs : List A) :
    ContDiffOn ℝ ∞ (iteratedDirectional vs f) U := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
lemma WeightedBound.iteratedDirectional {U : Set A} (hU : IsOpen U) {f : A → E}
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hf : ContDiffOn ℝ ∞ f U)
    (vs : List A) (hv : ∀ v ∈ vs, ‖v‖ ≤ 1) (m : ℕ)
    (hb : WeightedBound U s (m + vs.length) C f) :
    WeightedBound U s m (C / s ^ vs.length) (iteratedDirectional vs f) := by
  induction vs generalizing m with
  | nil => simpa [ClosedSurfaceR4.WeightedEstimates.iteratedDirectional] using hb
  | cons v vs ih =>
    have he : m + (v :: vs).length = (m + 1) + vs.length := by simp; omega
    have ht := ih (fun w hw => hv w (List.mem_cons_of_mem v hw)) (m + 1) (he ▸ hb)
    have hd := ht.directional hU hs (contDiffOn_iteratedDirectional hU hf vs) v
    apply hd.mono_const
    have hn : ‖v‖ ≤ 1 := hv v (List.mem_cons_self ..)
    have hc : 0 ≤ C / s ^ vs.length / s := by positivity
    calc
      ‖v‖ * (C / s ^ vs.length / s) ≤ C / s ^ vs.length / s := mul_le_of_le_one_left hc hn
      _ = C / s ^ (v :: vs).length := by simp [pow_succ, div_div]
lemma weighted_higher_jet_monomial {ι : Type*} {U : Set A} (hU : IsOpen U)
    {s : ℝ} (hs : 0 < s) (a : Finset ι) (C : ι → ℝ) (vs : ι → List A)
    (f : ι → A → ℝ) (m : ℕ) (hC : ∀ i ∈ a, 0 ≤ C i)
    (hv : ∀ i ∈ a, ∀ v ∈ vs i, ‖v‖ ≤ 1)
    (hf : ∀ i ∈ a, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ i ∈ a, WeightedBound U s (m + (vs i).length) (C i) (f i)) :
    WeightedBound U s m
      (((2 ^ m) ^ a.card * ∏ i ∈ a, C i) / s ^ (∑ i ∈ a, (vs i).length))
      (fun x => ∏ i ∈ a, iteratedDirectional (vs i) (f i) x) := by
  apply WeightedBound.finset_prod_losses hU.uniqueDiffOn hs a C (fun i => (vs i).length)
    (fun i => iteratedDirectional (vs i) (f i)) hC
  · intro i hi
    exact contDiffOn_iteratedDirectional hU (hf i hi) (vs i)
  · intro i hi
    exact (hb i hi).iteratedDirectional hU hs (hC i hi) (hf i hi) (vs i) (hv i hi) m
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
public abbrev Base := Fin 2 → ℝ
public abbrev Space := Fin 4 → ℝ
public abbrev LowIndex := Fin 2 ⊕ (Fin 7 × Fin 4)
public abbrev LowJet := LowIndex → ℝ
public def coordinateVector (v : Fin 2) : Base := Pi.single v 1
public def lowWord : Fin 7 → List (Fin 2) :=
  ![[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]
public def jet (G : Base → Space) (w : List (Fin 2)) (a : Fin 4) (p : Base) : ℝ :=
  iteratedDirectional (w.map coordinateVector) (fun q => G q a) p
public def lowJet (G : Base → Space) (p : Base) : LowJet
  | Sum.inl i => p i
  | Sum.inr (w, a) => jet G (lowWord w) a p
public def lowBasis (i : LowIndex) : LowJet := Pi.single i 1
public def lowDerivative (G : Base → Space) (v : Fin 2) (p : Base) : LowJet
  | Sum.inl i => coordinateVector v i
  | Sum.inr (w, a) => jet G (v :: lowWord w) a p
lemma jet_smooth {G : Base → Space} (hG : ContDiff ℝ ∞ G) (w : List (Fin 2)) (a : Fin 4) :
    ContDiff ℝ ∞ (jet G w a) := by
  have h := contDiffOn_iteratedDirectional isOpen_univ (contDiff_pi.mp hG a).contDiffOn
    (w.map coordinateVector)
  exact contDiffOn_univ.mp h
lemma lowJet_smooth {G : Base → Space} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (lowJet G) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i => exact (ContinuousLinearMap.proj i : Base →L[ℝ] ℝ).contDiff
  | inr i => exact jet_smooth hG (lowWord i.1) i.2
lemma jet_cons (G : Base → Space) (v : Fin 2) (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    jet G (v :: w) a p = fderiv ℝ (jet G w a) p (coordinateVector v) := rfl
lemma lowJet_coordinate_derivative (G : Base → Space) (v : Fin 2) (i : LowIndex) (p : Base) :
    fderiv ℝ (fun q => lowJet G q i) p (coordinateVector v) = lowDerivative G v p i := by
  cases i with
  | inl i =>
    change fderiv ℝ (ContinuousLinearMap.proj i : Base →L[ℝ] ℝ) p (coordinateVector v) = _
    rw [(ContinuousLinearMap.proj i : Base →L[ℝ] ℝ).fderiv]
    rfl
  | inr i => rfl
lemma lowJet_derivative {G : Base → Space} (hG : ContDiff ℝ ∞ G) (v : Fin 2) (p : Base) :
    fderiv ℝ (lowJet G) p (coordinateVector v) = lowDerivative G v p := by
  ext i
  have h := congrArg (fun L : Base →L[ℝ] ℝ => L (coordinateVector v))
    (fderiv_apply ((lowJet_smooth hG).differentiable (by simp) p) i)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    lowJet_coordinate_derivative] using h.symm
lemma lowBasis_expansion (J : LowJet) : J = ∑ i : LowIndex, J i • lowBasis i := by
  ext i
  simp [lowBasis, Pi.single_apply]
theorem coefficient_chain_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) {c : LowJet → E}
    (v : Fin 2) (p : Base) (hc : DifferentiableAt ℝ c (lowJet G p)) :
    fderiv ℝ (fun q => c (lowJet G q)) p (coordinateVector v) =
      ∑ i : LowIndex, (lowDerivative G v p i) • fderiv ℝ c (lowJet G p) (lowBasis i) := by
  have hQ := (lowJet_smooth hG).differentiable (by simp) p
  change fderiv ℝ (c ∘ lowJet G) p (coordinateVector v) = _
  rw [fderiv_comp p hc hQ, ContinuousLinearMap.comp_apply, lowJet_derivative hG]
  conv_lhs => rw [lowBasis_expansion (lowDerivative G v p), map_sum]
  simp only [map_smul]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped BigOperators Matrix
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
theorem exists_dilation_weights (r : ℕ) (b : Fin (r + 1) → ℝ)
    (hb : Function.Injective b) :
    ∃ c : Fin (r + 1) → ℝ, ∀ j : Fin (r + 1),
      ∑ i, c i * b i ^ j.val = if j = 0 then 1 else 0 := by
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := (Matrix.vandermonde b).transpose
  have hdet : A.det ≠ 0 := by
    simpa only [A, Matrix.det_transpose] using Matrix.det_vandermonde_ne_zero_iff.mpr hb
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) (Pi.single 0 1)
  refine ⟨c, ?_⟩
  intro j
  have h := congrFun hc j
  simpa only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.vandermonde_apply, Pi.single_apply, mul_comm] using h
theorem exists_positive_dilation_weights (r : ℕ) :
    ∃ c : Fin (r + 1) → ℝ, ∀ j : Fin (r + 1),
      ∑ i, c i * ((i.val + 1 : ℕ) : ℝ) ^ j.val = if j = 0 then 1 else 0 := by
  apply exists_dilation_weights r
  intro i j hij
  apply Fin.ext
  exact Nat.add_right_cancel (Nat.cast_injective hij)
public def monomial (α : Fin 2 → ℕ) (x : Base) : ℝ := ∏ i, x i ^ α i
public def degree (α : Fin 2 → ℕ) : ℕ := ∑ i, α i
lemma monomial_smul (α : Fin 2 → ℕ) (a : ℝ) (x : Base) :
    monomial α (a • x) = a ^ degree α * monomial α x := by
  simp only [monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    degree, Finset.prod_pow_eq_pow_sum]
public def dilate (K : Base → ℝ) (a : ℝ) (x : Base) : ℝ := (a ^ 2)⁻¹ * K (a⁻¹ • x)
lemma moment_dilate (K : Base → ℝ) (α : Fin 2 → ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x, monomial α x * dilate K a x) = a ^ degree α * ∫ x, monomial α x * K x := by
  have hdim : Module.finrank ℝ Base = 2 := by simp [Base]
  have hm (x : Base) : monomial α x = a ^ degree α * monomial α (a⁻¹ • x) := by
    rw [← monomial_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have heq : (fun x => monomial α x * dilate K a x) =
      (fun x => (a ^ degree α / a ^ 2) *
        ((fun y => monomial α y * K y) (a⁻¹ • x))) := by
    funext x
    rw [hm x]
    unfold dilate
    ring
  rw [heq, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => monomial α x * K x) ha.le]
  rw [hdim, smul_eq_mul]
  field_simp [ha.ne']
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
lemma continuous_monomial (α : Fin 2 → ℕ) : Continuous (monomial α) := by
  unfold monomial
  fun_prop
lemma smooth_dilate {K : Base → ℝ} (hK : ContDiff ℝ ∞ K) (a : ℝ) :
    ContDiff ℝ ∞ (dilate K a) :=
  contDiff_const.mul (hK.comp (contDiff_id.const_smul a⁻¹))
lemma compact_dilate {K : Base → ℝ} (hK : HasCompactSupport K) {a : ℝ} (ha : a ≠ 0) :
    HasCompactSupport (dilate K a) := by
  let e : Base ≃ₜ Base := Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero ha))
  have h := (hK.comp_homeomorph e).mul_left (f := fun _ => (a ^ 2)⁻¹)
  exact h
lemma integrable_moment_dilate {K : Base → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (α : Fin 2 → ℕ) {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun x => monomial α x * dilate K a x) := by
  have hd : Continuous (dilate K a) :=
    continuous_const.mul (hK.comp (continuous_id.const_smul a⁻¹))
  exact ((continuous_monomial α).mul hd).integrable_of_hasCompactSupport
    (compact_dilate hKc ha).mul_left
lemma moment_sum_dilates {r : ℕ} {K : Base → ℝ}
    (hK : Continuous K) (hKc : HasCompactSupport K)
    (b c : Fin (r + 1) → ℝ) (hb : ∀ i, 0 < b i) (α : Fin 2 → ℕ) :
    (∫ x, monomial α x * (∑ i, c i * dilate K (b i) x)) =
      (∑ i, c i * b i ^ degree α) * ∫ x, monomial α x * K x := by
  have hi (i : Fin (r + 1)) : Integrable (fun x => c i * (monomial α x * dilate K (b i) x)) :=
    (integrable_moment_dilate hK hKc α (hb i).ne').const_mul (c i)
  have heq : (fun x => monomial α x * (∑ i, c i * dilate K (b i) x)) =
      (fun x => ∑ i, c i * (monomial α x * dilate K (b i) x)) := by
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul, moment_dilate K α (hb _)]
  simp only [← mul_assoc, ← Finset.sum_mul]
public def basicBump : ContDiffBump (0 : Base) := ⟨1, 2, by norm_num, by norm_num⟩
public def basicKernel : Base → ℝ := basicBump.normed volume
lemma smooth_basicKernel : ContDiff ℝ ∞ basicKernel := basicBump.contDiff_normed
lemma compact_basicKernel : HasCompactSupport basicKernel := basicBump.hasCompactSupport_normed
lemma integral_basicKernel : (∫ x, basicKernel x) = 1 := basicBump.integral_normed
theorem exists_smoothing_kernel (r : ℕ) :
    ∃ K : Base → ℝ, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      (∫ x, K x) = 1 ∧ ∀ α : Fin 2 → ℕ, 1 ≤ degree α → degree α ≤ r →
        (∫ x, monomial α x * K x) = 0 := by
  let f : Base → ℝ := basicKernel
  have hfs : ContDiff ℝ ∞ f := smooth_basicKernel
  have hfc : HasCompactSupport f := compact_basicKernel
  have hfi : (∫ x, f x) = 1 := integral_basicKernel
  let b : Fin (r + 1) → ℝ := fun i => ((i.val + 1 : ℕ) : ℝ)
  have hb (i : Fin (r + 1)) : 0 < b i := by dsimp [b]; positivity
  obtain ⟨c, hc⟩ := exists_positive_dilation_weights r
  let K : Base → ℝ := fun x => ∑ i, c i * dilate f (b i) x
  have hs : ContDiff ℝ ∞ K := ContDiff.sum (fun i _ => (contDiff_const (c := c i)).mul (smooth_dilate hfs (b i)))
  have hk : HasCompactSupport K := by
    have hh := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun i x => c i * dilate f (b i) x)
      (fun i _ => (compact_dilate hfc (hb i).ne').mul_left)
    have heq : (∑ i, fun x => c i * dilate f (b i) x) = K := by
      funext x
      simp only [K, Finset.sum_apply]
    exact heq ▸ hh
  refine ⟨K, hs, hk, ?_, ?_⟩
  · let α : Fin 2 → ℕ := fun _ => 0
    have hm := moment_sum_dilates hfs.continuous hfc b c hb α
    have hm' : (∫ x, K x) = (∑ i, c i) * ∫ x, f x := by
      simpa only [α, degree, Finset.sum_const_zero, monomial, pow_zero,
        Finset.prod_const_one, one_mul, mul_one] using hm
    rw [hfi, mul_one] at hm'
    exact hm'.trans (by simpa using hc 0)
  · intro α hα hαr
    have hm := moment_sum_dilates hfs.continuous hfc b c hb α
    let j : Fin (r + 1) := ⟨degree α, by omega⟩
    have hj : j ≠ 0 := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
    have hcancel := hc j
    simp only [ite_eq_right_iff.mpr (fun h => (hj h).elim)] at hcancel
    have heq : (∑ i, c i * b i ^ degree α) = 0 := hcancel
    exact hm.trans (by rw [heq, zero_mul])
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Convolution
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory ContinuousLinearMap
open JetPolynomial (Base)
public def kernel (r : ℕ) : Base → ℝ := Classical.choose (exists_smoothing_kernel r)
lemma kernel_smooth (r : ℕ) : ContDiff ℝ ∞ (kernel r) :=
  (Classical.choose_spec (exists_smoothing_kernel r)).1
lemma kernel_compact (r : ℕ) : HasCompactSupport (kernel r) :=
  (Classical.choose_spec (exists_smoothing_kernel r)).2.1
lemma kernel_mass (r : ℕ) : (∫ x, kernel r x) = 1 :=
  (Classical.choose_spec (exists_smoothing_kernel r)).2.2.1
lemma kernel_moment (r : ℕ) (α : Fin 2 → ℕ) (hα : 1 ≤ degree α) (hαr : degree α ≤ r) :
    (∫ x, monomial α x * kernel r x) = 0 :=
  (Classical.choose_spec (exists_smoothing_kernel r)).2.2.2 α hα hαr
lemma mass_dilate (K : Base → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, dilate K s x) = ∫ x, K x := by
  simpa only [monomial, degree, Finset.sum_const_zero, pow_zero,
    Finset.prod_const_one, one_mul] using moment_dilate K (fun _ => 0) hs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def smooth (r : ℕ) (s : ℝ) (f : Base → E) : Base → E :=
  (dilate (kernel r) s) ⋆[lsmul ℝ ℝ, volume] f
omit [CompleteSpace E] in
lemma smooth_smooth (r : ℕ) {s : ℝ} (hs : 0 < s) {f : Base → E}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (smooth r s f) :=
  (compact_dilate (kernel_compact r) hs.ne').contDiff_convolution_left (lsmul ℝ ℝ)
    (smooth_dilate (kernel_smooth r) s) hf
omit [CompleteSpace E] in
lemma smooth_add (r : ℕ) {s : ℝ} (hs : 0 < s) {f g : Base → E}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    smooth r s (f + g) = smooth r s f + smooth r s g := by
  have hc := compact_dilate (kernel_compact r) hs.ne'
  have hcont := (smooth_dilate (kernel_smooth r) s).continuous
  exact (hc.convolutionExists_left (lsmul ℝ ℝ) hcont hf).distrib_add
    (hc.convolutionExists_left (lsmul ℝ ℝ) hcont hg)
omit [CompleteSpace E] in
lemma smooth_smul (r : ℕ) (s a : ℝ) (f : Base → E) :
    smooth r s (a • f) = a • smooth r s f :=
  convolution_smul
lemma smooth_const (r : ℕ) {s : ℝ} (hs : 0 < s) (v : E) :
    smooth r s (fun _ => v) = fun _ => v := by
  funext x
  change (∫ y, dilate (kernel r) s y • v) = v
  rw [integral_smul_const, mass_dilate (kernel r) hs, kernel_mass, one_smul]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
lemma norm_dilate (K : Base → ℝ) (s : ℝ) (x : Base) :
    ‖dilate K s x‖ = dilate (fun y => ‖K y‖) s x := by
  simp only [dilate, norm_mul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (sq_nonneg s)]
lemma norm_mass_dilate (K : Base → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, ‖dilate K s x‖) = ∫ x, ‖K x‖ := by
  simp_rw [norm_dilate]
  exact mass_dilate (fun x => ‖K x‖) hs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma smooth_norm_le (r : ℕ) {s C : ℝ} (hs : 0 < s) {f : Base → E}
    (hf : ∀ x, ‖f x‖ ≤ C) (x : Base) :
    ‖smooth r s f x‖ ≤ (∫ y, ‖kernel r y‖) * C := by
  have hk := compact_dilate (kernel_compact r) hs.ne'
  have hcont := (smooth_dilate (kernel_smooth r) s).continuous
  have hi := (hcont.integrable_of_hasCompactSupport (μ := volume) hk).norm.mul_const C
  change ‖∫ y, dilate (kernel r) s y • f (x - y)‖ ≤ _
  calc
    _ ≤ ∫ y, ‖dilate (kernel r) s y‖ * C :=
      norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hf (x - y)) (norm_nonneg _))
    _ = (∫ y, ‖kernel r y‖) * C := by rw [integral_mul_const, norm_mass_dilate _ hs]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Convolution
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory ContinuousLinearMap
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma fderiv_smooth (r : ℕ) {s : ℝ} (hs : 0 < s) {f : Base → E}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : Base) :
    fderiv ℝ (smooth r s f) x = smooth r s (fderiv ℝ f) x := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  have hk : LocallyIntegrable (dilate (kernel r) s) volume :=
    (((smooth_dilate (kernel_smooth r) s).continuous).integrable_of_hasCompactSupport
      (compact_dilate (kernel_compact r) hs.ne')).locallyIntegrable
  have h := hfc.hasFDerivAt_convolution_right L hk (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) x
  have heq : ((dilate (kernel r) s) ⋆[L.precompR Base, volume] fderiv ℝ f) x =
      smooth r s (fderiv ℝ f) x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by ext v; rfl)
  exact h.fderiv.trans heq
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory WeightedEstimates
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iterated_smooth_norm_le (r : ℕ) {s : ℝ} (hs : 0 < s) (n : ℕ)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {C : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ n (smooth r s f) x‖ ≤ (∫ y, ‖kernel r y‖) * C := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact smooth_norm_le r hs hb x
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have heq : fderiv ℝ (smooth r s f) = smooth r s (fderiv ℝ f) :=
      funext (fderiv_smooth r hs hf hfc)
    rw [heq]
    apply ih (hf.fderiv_right (m := ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y
theorem smooth_weighted_bound (r : ℕ) {s t C : ℝ} (hs : 0 < s) (ht : 0 < t)
    (m : ℕ) {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : WeightedBound Set.univ t m C f) :
    WeightedBound Set.univ t m ((∫ y, ‖kernel r y‖) * C) (smooth r s f) := by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  have hd : ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ C / t ^ j := by
    intro y
    simpa only [iteratedFDerivWithin_univ] using hb.deriv_le ht hj (Set.mem_univ y)
  have h := iterated_smooth_norm_le r hs j hf hfc hd x
  calc
    _ ≤ t ^ j * ((∫ y, ‖kernel r y‖) * (C / t ^ j)) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)
    _ = _ := by field_simp
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Convolution
universe u v w
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory ContinuousLinearMap
open JetPolynomial (Base)
variable {E : Type u} {F : Type v} {H : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem convolution_iterated_norm_le (L : E →L[ℝ] F →L[ℝ] H) (n : ℕ)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {g : Base → F} (hg : Continuous g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ n (f ⋆[L, volume] g) x‖ ≤
      ‖L‖ * (∫ y, ‖iteratedFDeriv ℝ n f y‖) * C := by
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (hb 0)
  induction n generalizing E H with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    have hi := (hf.continuous.integrable_of_hasCompactSupport (μ := volume) hfc).norm
    change ‖∫ y, L (f y) (g (x - y))‖ ≤ _
    calc
      _ ≤ ∫ y, ‖L‖ * ‖f y‖ * C := by
        apply norm_integral_le_of_norm_le ((hi.const_mul ‖L‖).mul_const C)
        exact Filter.Eventually.of_forall fun y =>
          (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hb (x - y))
            (mul_nonneg (norm_nonneg L) (norm_nonneg (f y))))
      _ = _ := by rw [integral_mul_const, integral_const_mul]
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have heq : fderiv ℝ (f ⋆[L, volume] g) =
        (fderiv ℝ f ⋆[L.precompL Base, volume] g) := by
      funext y
      exact (hfc.hasFDerivAt_convolution_left L (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) hg.locallyIntegrable y).fderiv
    rw [heq]
    have h := ih (L.precompL Base) (hf.fderiv_right (m := ∞) (by simp))
      (hfc.fderiv ℝ)
    simp_rw [norm_iteratedFDeriv_fderiv] at h
    apply h.trans
    gcongr
    exact L.norm_precompL_le Base
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Convolution
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory ContinuousLinearMap
open JetPolynomial (Base)
lemma norm_iterated_dilate {K : Base → ℝ} (hK : ContDiff ℝ ∞ K)
    {s : ℝ} (hs : 0 < s) (n : ℕ) (x : Base) :
    ‖iteratedFDeriv ℝ n (dilate K s) x‖ =
      (s ^ 2)⁻¹ * (s ^ n)⁻¹ * ‖iteratedFDeriv ℝ n K (s⁻¹ • x)‖ := by
  have heq : dilate K s = (s ^ 2)⁻¹ • (fun y : Base => K (s⁻¹ • y)) := rfl
  have hc : ContDiff ℝ (n : ℕ∞ω) (fun y : Base => K (s⁻¹ • y)) :=
    (hK.comp (contDiff_id.const_smul s⁻¹)).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
  rw [heq, iteratedFDeriv_const_smul_apply (f := fun y : Base => K (s⁻¹ • y)) hc.contDiffAt]
  rw [congrFun (iteratedFDeriv_comp_const_smul s⁻¹ (hK.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top))) x]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow,
    abs_of_pos hs, inv_pow]
  ring
lemma integral_norm_iterated_dilate {K : Base → ℝ} (hK : ContDiff ℝ ∞ K)
    {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ x, ‖iteratedFDeriv ℝ n (dilate K s) x‖) =
      (s ^ n)⁻¹ * ∫ x, ‖iteratedFDeriv ℝ n K x‖ := by
  have hdim : Module.finrank ℝ Base = 2 := by simp [Base]
  simp_rw [norm_iterated_dilate hK hs]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun x => ‖iteratedFDeriv ℝ n K x‖) hs.le, hdim, smul_eq_mul]
  field_simp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem smooth_derivative_gain (r n : ℕ) {s C : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ n (smooth r s f) x‖ ≤
      (s ^ n)⁻¹ * (∫ y, ‖iteratedFDeriv ℝ n (kernel r) y‖) * C := by
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hb 0)
  have h := convolution_iterated_norm_le (lsmul ℝ ℝ)
    n (smooth_dilate (kernel_smooth r) s) (compact_dilate (kernel_compact r) hs.ne') hf hb x
  change ‖iteratedFDeriv ℝ n (smooth r s f) x‖ ≤ _ at h
  apply h.trans
  rw [integral_norm_iterated_dilate (kernel_smooth r) hs]
  calc
    _ ≤ 1 * ((s ^ n)⁻¹ * ∫ y, ‖iteratedFDeriv ℝ n (kernel r) y‖) * C := by
      gcongr
      exact opNorm_lsmul_le
    _ = _ := by rw [one_mul]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
public def firstMoment (K : Base → ℝ) : ℝ := ∫ x, ‖K x‖ * ‖x‖
lemma firstMoment_nonneg (K : Base → ℝ) : 0 ≤ firstMoment K :=
  integral_nonneg fun _x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
lemma firstMoment_dilate (K : Base → ℝ) {s : ℝ} (hs : 0 < s) :
    firstMoment (dilate K s) = s * firstMoment K := by
  have hdim : Module.finrank ℝ Base = 2 := by simp [Base]
  have hn (x : Base) : ‖x‖ = s * ‖s⁻¹ • x‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    field_simp
  have heq : (fun x => ‖dilate K s x‖ * ‖x‖) =
      fun x => (s / s ^ 2) * ((fun y => ‖K y‖ * ‖y‖) (s⁻¹ • x)) := by
    funext x
    rw [hn x, norm_dilate]
    unfold dilate
    ring
  unfold firstMoment
  rw [heq, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖K x‖ * ‖x‖) hs.le]
  rw [hdim, smul_eq_mul]
  field_simp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem smooth_sub_norm_le (r : ℕ) {s C : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (x : Base) :
    ‖f x - smooth r s f x‖ ≤ s * firstMoment (kernel r) * C := by
  let K := dilate (kernel r) s
  have hk : HasCompactSupport K := compact_dilate (kernel_compact r) hs.ne'
  have hkc : Continuous K := (smooth_dilate (kernel_smooth r) s).continuous
  have hi₁ : Integrable (fun y => K y • f x) := by
    exact ((hkc.smul continuous_const).integrable_of_hasCompactSupport
      (hk.smul_right (f' := fun _ => f x)))
  have hi₂ : Integrable (fun y => K y • f (x - y)) := by
    exact ((hkc.smul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hk.smul_right (f' := fun y => f (x - y))))
  have heq : f x - smooth r s f x = ∫ y, K y • (f x - f (x - y)) := by
    simp_rw [smul_sub]
    rw [integral_sub hi₁ hi₂, integral_smul_const]
    change f x - smooth r s f x = (∫ y, dilate (kernel r) s y) • f x - smooth r s f x
    rw [mass_dilate _ hs, kernel_mass, one_smul]
  have him : Integrable (fun y => ‖K y‖ * ‖y‖ * C) := by
    exact ((hkc.norm.mul continuous_norm).integrable_of_hasCompactSupport
      (hk.norm.mul_right (f' := fun y => ‖y‖))).mul_const C
  rw [heq]
  calc
    _ ≤ ∫ y, ‖K y‖ * ‖y‖ * C := by
      apply norm_integral_le_of_norm_le him
      exact Filter.Eventually.of_forall fun y => by
        rw [norm_smul]
        have h := Convex.norm_image_sub_le_of_norm_fderiv_le
          (s := Set.univ) (fun z _ => hf.differentiable (by simp) z)
          (fun z _ => hb z) convex_univ (Set.mem_univ (x - y)) (Set.mem_univ x)
        have hd : ‖f x - f (x - y)‖ ≤ C * ‖y‖ := by
          simpa only [sub_sub_cancel] using h
        nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (K y))]
    _ = firstMoment K * C := by rw [integral_mul_const]; rfl
    _ = s * firstMoment (kernel r) * C := by rw [firstMoment_dilate _ hs]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def residual (s : ℝ) : ℕ → (Base → E) → (Base → E)
  | 0, f => f
  | n + 1, f => residual s n f - smooth 0 s (residual s n f)
lemma smooth_compact (r : ℕ) {s : ℝ} (hs : 0 < s) {f : Base → E}
    (hfc : HasCompactSupport f) : HasCompactSupport (smooth r s f) :=
  (compact_dilate (kernel_compact r) hs.ne').convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfc
lemma residual_smooth {s : ℝ} (hs : 0 < s) (n : ℕ) {f : Base → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (residual s n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.sub (smooth_smooth 0 hs ih.continuous.locallyIntegrable)
lemma residual_compact {s : ℝ} (hs : 0 < s) (n : ℕ) {f : Base → E}
    (hfc : HasCompactSupport f) : HasCompactSupport (residual s n f) := by
  induction n with
  | zero => exact hfc
  | succ n ih => exact ih.sub (smooth_compact 0 hs ih)
lemma fderiv_residual {s : ℝ} (hs : 0 < s) (n : ℕ) {f : Base → E}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    fderiv ℝ (residual s n f) = residual s n (fderiv ℝ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    have hr := residual_smooth hs n hf
    change fderiv ℝ (residual s n f - smooth 0 s (residual s n f)) x = _
    rw [fderiv_sub (hr.differentiable (by simp) x)
      ((smooth_smooth 0 hs hr.continuous.locallyIntegrable).differentiable (by simp) x)]
    rw [fderiv_smooth 0 hs hr (residual_compact hs n hfc), ih]
    rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem residual_norm_le {s C : ℝ} (hs : 0 < s) (n : ℕ)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (x : Base) :
    ‖residual s n f x‖ ≤ (s * firstMoment (kernel 0)) ^ n * C := by
  induction n generalizing E x with
  | zero => simpa only [residual, pow_zero, one_mul, norm_iteratedFDeriv_zero] using hb x
  | succ n ih =>
    have hb' : ∀ y, ‖fderiv ℝ (residual s n f) y‖ ≤
        (s * firstMoment (kernel 0)) ^ n * C := by
      intro y
      rw [fderiv_residual hs n hf hfc]
      apply ih (hf.fderiv_right (m := ∞) (by simp)) (hfc.fderiv ℝ) (x := y)
      intro z
      rw [norm_iteratedFDeriv_fderiv]
      exact hb z
    have h := smooth_sub_norm_le 0 hs (residual_smooth hs n hf) hb' x
    change ‖residual s n f x - smooth 0 s (residual s n f) x‖ ≤ _
    apply h.trans_eq
    rw [pow_succ]
    ring
theorem iterated_residual_norm_le {s C : ℝ} (hs : 0 < s) (n m : ℕ)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (n + m) f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ m (residual s n f) x‖ ≤
      (s * firstMoment (kernel 0)) ^ n * C := by
  induction m generalizing E with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact residual_norm_le hs n hf hfc (by simpa only [Nat.add_zero] using hb) x
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_residual hs n hf hfc]
    apply ih (hf.fderiv_right (m := ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    rw [Nat.add_assoc]
    exact hb y
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem residual_bounded {s C : ℝ} (hs : 0 < s) (n : ℕ)
    {f : Base → E} (hb : ∀ x, ‖f x‖ ≤ C) (x : Base) :
    ‖residual s n f x‖ ≤ (1 + ∫ y, ‖kernel 0 y‖) ^ n * C := by
  induction n generalizing x with
  | zero => simpa only [residual, pow_zero, one_mul] using hb x
  | succ n ih =>
    change ‖residual s n f x - smooth 0 s (residual s n f) x‖ ≤ _
    calc
      _ ≤ ‖residual s n f x‖ + ‖smooth 0 s (residual s n f) x‖ := norm_sub_le _ _
      _ ≤ (1 + ∫ y, ‖kernel 0 y‖) ^ n * C +
          (∫ y, ‖kernel 0 y‖) * ((1 + ∫ y, ‖kernel 0 y‖) ^ n * C) :=
        add_le_add (ih x) (smooth_norm_le 0 hs ih x)
      _ = _ := by rw [pow_succ]; ring
theorem iterated_residual_bounded {s C : ℝ} (hs : 0 < s) (n m : ℕ)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ m (residual s n f) x‖ ≤
      (1 + ∫ y, ‖kernel 0 y‖) ^ n * C := by
  induction m generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact residual_bounded hs n hb x
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_residual hs n hf hfc]
    apply ih (hf.fderiv_right (m := ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def finiteSmooth (n : ℕ) (s : ℝ) (f : Base → E) : Base → E :=
  ∑ i ∈ Finset.range n, smooth 0 s (residual s i f)
lemma finiteSmooth_eq (n : ℕ) (s : ℝ) (f : Base → E) :
    finiteSmooth n s f = f - residual s n f := by
  induction n with
  | zero => simp [finiteSmooth, residual]
  | succ n ih =>
    unfold finiteSmooth at ih ⊢
    rw [Finset.sum_range_succ, ih]
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, residual]
    abel
lemma finiteSmooth_smooth (n : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (finiteSmooth n s f) := by
  rw [finiteSmooth_eq]
  exact hf.sub (residual_smooth hs n hf)
lemma finiteSmooth_compact (n : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Base → E} (hfc : HasCompactSupport f) : HasCompactSupport (finiteSmooth n s f) := by
  rw [finiteSmooth_eq]
  exact hfc.sub (residual_compact hs n hfc)
lemma fderiv_finiteSmooth (n : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    fderiv ℝ (finiteSmooth n s f) = finiteSmooth n s (fderiv ℝ f) := by
  rw [finiteSmooth_eq, finiteSmooth_eq]
  funext x
  rw [fderiv_sub (hf.differentiable (by simp) x)
    ((residual_smooth hs n hf).differentiable (by simp) x),
    fderiv_residual hs n hf hfc]
  rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem finiteSmooth_bounded (n m : ℕ) {s C : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ m (finiteSmooth n s f) x‖ ≤
      (1 + (1 + ∫ y, ‖kernel 0 y‖) ^ n) * C := by
  rw [finiteSmooth_eq, iteratedFDeriv_sub_apply
    ((hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (((residual_smooth hs n hf).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m (residual s n f) x‖ := norm_sub_le _ _
    _ ≤ C + (1 + ∫ y, ‖kernel 0 y‖) ^ n * C :=
      add_le_add (hb x) (iterated_residual_bounded hs n m hf hfc hb x)
    _ = _ := by ring
public def gainConstant (n m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (∫ y, ‖iteratedFDeriv ℝ m (kernel 0) y‖) *
    (1 + ∫ y, ‖kernel 0 y‖) ^ i
lemma gainConstant_nonneg (n m : ℕ) : 0 ≤ gainConstant n m := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (pow_nonneg (add_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _)) _)
theorem finiteSmooth_gain (n m : ℕ) {s C : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hb : ∀ x, ‖f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ m (finiteSmooth n s f) x‖ ≤
      (s ^ m)⁻¹ * gainConstant n m * C := by
  unfold finiteSmooth
  rw [iteratedFDeriv_sum_apply (fun i _ =>
    ((smooth_smooth 0 hs (residual_smooth hs i hf).continuous.locallyIntegrable).of_le
      (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖iteratedFDeriv ℝ m (smooth 0 s (residual s i f)) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, (s ^ m)⁻¹ *
        ((∫ y, ‖iteratedFDeriv ℝ m (kernel 0) y‖) *
          (1 + ∫ y, ‖kernel 0 y‖) ^ i) * C := by
      apply Finset.sum_le_sum
      intro i _
      have h := smooth_derivative_gain 0 m hs (residual_smooth hs i hf).continuous
        (fun y => residual_bounded hs i hb y) x
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
theorem finiteSmooth_gain_from_derivatives (n q m : ℕ) {s C : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ (q + m) (finiteSmooth n s f) x‖ ≤
      (s ^ m)⁻¹ * gainConstant n m * C := by
  induction q generalizing E with
  | zero =>
    rw [Nat.zero_add]
    simp only [norm_iteratedFDeriv_zero] at hb
    exact finiteSmooth_gain n m hs hf hb x
  | succ q ih =>
    rw [show q + 1 + m = (q + m) + 1 by omega, ← norm_iteratedFDeriv_fderiv,
      fderiv_finiteSmooth n hs hf hfc]
    apply ih (hf.fderiv_right (m := ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma residual_add_orders (s : ℝ) (n m : ℕ) (f : Base → E) :
    residual s (n + m) f = residual s n (residual s m f) := by
  induction n with
  | zero => simp only [Nat.zero_add, residual]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [residual, ih]
lemma error_finiteSmooth (n : ℕ) (s : ℝ) (f : Base → E) :
    f - finiteSmooth n s f = residual s n f := by
  rw [finiteSmooth_eq]
  abel
public def approximationConstant (r j : ℕ) : ℝ :=
  (1 + ∫ y, ‖kernel 0 y‖) ^ j * firstMoment (kernel 0) ^ (r - j)
lemma approximationConstant_nonneg (r j : ℕ) : 0 ≤ approximationConstant r j :=
  mul_nonneg
    (pow_nonneg (add_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _)) _)
    (pow_nonneg (firstMoment_nonneg _) _)
variable [CompleteSpace E]
theorem finiteSmooth_approximation (r q j : ℕ) (hj : j ≤ r)
    {s C : ℝ} (hs : 0 < s) {f : Base → E}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (q + r) f x‖ ≤ C) (x : Base) :
    ‖iteratedFDeriv ℝ (q + j) (f - finiteSmooth r s f) x‖ ≤
      approximationConstant r j * s ^ (r - j) * C := by
  rw [error_finiteSmooth]
  have heq : residual s r f = residual s j (residual s (r - j) f) := by
    rw [← residual_add_orders, Nat.add_sub_of_le hj]
  rw [heq]
  have hb' : ∀ y, ‖iteratedFDeriv ℝ (q + j) (residual s (r - j) f) y‖ ≤
      (s * firstMoment (kernel 0)) ^ (r - j) * C := by
    intro y
    apply iterated_residual_norm_le hs (r - j) (q + j) hf hfc
    intro z
    rw [show r - j + (q + j) = q + r by omega]
    exact hb z
  have h := iterated_residual_bounded hs j (q + j)
    (residual_smooth hs (r - j) hf) (residual_compact hs (r - j) hfc) hb' x
  apply h.trans_eq
  unfold approximationConstant
  rw [mul_pow]
  ring
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma residual_add (n : ℕ) {s : ℝ} (hs : 0 < s) {f g : Base → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    residual s n (f + g) = residual s n f + residual s n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [residual, ih]
    rw [smooth_add 0 hs (residual_smooth hs n hf).continuous.locallyIntegrable
      (residual_smooth hs n hg).continuous.locallyIntegrable]
    abel
lemma residual_smul (n : ℕ) (s a : ℝ) (f : Base → E) :
    residual s n (a • f) = a • residual s n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [residual, ih, smooth_smul, smul_sub]
lemma finiteSmooth_add (n : ℕ) {s : ℝ} (hs : 0 < s) {f g : Base → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    finiteSmooth n s (f + g) = finiteSmooth n s f + finiteSmooth n s g := by
  simp only [finiteSmooth_eq, residual_add n hs hf hg]
  abel
lemma finiteSmooth_smul (n : ℕ) (s a : ℝ) (f : Base → E) :
    finiteSmooth n s (a • f) = a • finiteSmooth n s f := by
  simp only [finiteSmooth_eq, residual_smul, smul_sub]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def chart (p : M) : OpenPartialHomeomorph M Base :=
  (chartAt Plane p).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toOpenPartialHomeomorph
lemma chart_source (p : M) : (chart p).source = (chartAt Plane p).source := by
  simp [chart]
variable [IsManifold planeModel ∞ M]
lemma chart_smooth (p : M) :
    ContMDiffOn planeModel 𝓘(ℝ, Base) ∞ (chart p) (chart p).source := by
  rw [chart_source]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
lemma chart_symm_smooth (p : M) :
    ContMDiffOn 𝓘(ℝ, Base) planeModel ∞ (chart p).symm (chart p).target := by
  have h := (contMDiffOn_chart_symm (I := planeModel) (x := p) (n := ∞)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contMDiff.contMDiffOn
    (fun x (hx : x ∈ (chart p).target) => by simpa [chart] using hx)
  simpa [chart] using h
public structure SmoothingAtlas (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold planeModel ∞ M] where
  centers : Finset M
  weight : centers → M → ℝ
  outer : centers → M → ℝ
  weight_smooth : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (weight i)
  weight_support : ∀ i, tsupport (weight i) ⊆ (chart (i : M)).source
  outer_smooth : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (outer i)
  outer_support : ∀ i, tsupport (outer i) ⊆ (chart (i : M)).source
  outer_one : ∀ i x, x ∈ tsupport (weight i) → outer i x = 1
  partition : ∀ x, ∑ i, (weight i x) ^ 2 = 1
variable [T2Space M] [CompactSpace M]
theorem exists_smoothingAtlas : Nonempty (SmoothingAtlas M) := by
  classical
  obtain ⟨t, ψ, hψ, hsupp, _, _, hsum⟩ :=
    PhaseGeometry.exists_finite_smooth_square_partition (E := Plane)
      (fun p : M => (chart p).source) (fun p => (chart p).open_source)
      (fun p => by rw [chart_source]; exact mem_chart_source Plane p)
  have hout : ∀ i : t, ∃ χ : M → ℝ,
      ContMDiff planeModel 𝓘(ℝ) ∞ χ ∧
      tsupport χ ⊆ (chart (i : M)).source ∧
      ∀ x ∈ tsupport (ψ i), χ x = 1 := by
    intro i
    have hc : IsCompact (tsupport (ψ i)) := (isClosed_tsupport _).isCompact
    obtain ⟨O, hO, hKO, hOc⟩ := hc.exists_isOpen_closure_subset
      ((chart (i : M)).open_source.mem_nhdsSet.mpr (hsupp i))
    obtain ⟨χ, hχ, _, hχs, hχone⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (I := planeModel) (n := (⊤ : ℕ∞))
        hO (isClosed_tsupport (ψ i)) hKO
    refine ⟨χ, hχ, ?_, fun x hx => (hχone x).mp hx⟩
    change closure (Function.support χ) ⊆ _
    rw [hχs]
    exact hOc
  choose χ hχ hχs hχone using hout
  exact ⟨⟨t, ψ, χ, hψ, hsupp, hχ, hχs, hχone, hsum⟩⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.PhaseMean Set
lemma good_smul {n : ℕ} {B : Fin 3 → RVec n} {ξ : Base} {w : ℝ}
    (hw : w ≠ 0) (h : Good B ξ) : Good B (w • ξ) := by
  constructor
  · exact smul_ne_zero hw h.1
  · have he : (-(w • ξ).2, (w • ξ).1) = w • (-ξ.2, ξ.1) := by ext <;> simp
    rw [he, secondQuadratic_smul]
    exact smul_ne_zero (pow_ne_zero 2 hw) h.2
theorem uniform_good_perturbation {X : Type*} [TopologicalSpace X] {n : ℕ}
    {K : Set X} (hK : IsCompact K) {B : X → Fin 3 → RVec n} {ξ υ : X → Base}
    (hB : Continuous B) (hξ : Continuous ξ) (hυ : Continuous υ)
    (hgood : ∀ p ∈ K, Good (B p) (ξ p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → ∀ p ∈ K, Good (B p) (ξ p + t • υ p) := by
  let U : Set (X × ℝ) := {z | Good (B z.1) (ξ z.1 + z.2 • υ z.1)}
  have hU : IsOpen U := isOpen_good (hB.comp continuous_fst)
    ((hξ.comp continuous_fst).add (continuous_snd.smul (hυ.comp continuous_fst)))
  have hKU : K ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    simp only [mem_singleton_iff] at ht
    subst t
    simpa [U] using hgood p hp
  obtain ⟨V, W, hV, hW, hKV, h0W, hprod⟩ :=
    generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨ε, hε, heW⟩ := Metric.isOpen_iff.mp hW 0 (h0W (by simp))
  refine ⟨ε, hε, fun t ht p hp => ?_⟩
  change (p, t) ∈ U
  apply hprod ⟨hKV hp, heW ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq] using ht
theorem exists_dominant_weight {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    {n : ℕ} (B : ∀ i, X i → Fin 3 → RVec n) (ξ υ : ∀ i, X i → Base)
    (hB : ∀ i, Continuous (B i)) (hξ : ∀ i, Continuous (ξ i))
    (hυ : ∀ i, Continuous (υ i)) (hgood : ∀ i p, Good (B i p) (ξ i p))
    (c : ι → ℝ) :
    ∃ w : ℝ, 0 < w ∧ ∀ i p,
      Good (B i p) (w • ξ i p + c i • υ i p) ∧
      Good (B i p) (w • ξ i p - c i • υ i p) := by
  classical
  have hsmall : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → ∀ p,
      Good (B i p) (ξ i p + t • υ i p) := by
    intro i
    obtain ⟨ε, hε, ht⟩ := uniform_good_perturbation (K := univ) isCompact_univ
      (hB i) (hξ i) (hυ i) (fun p _ => hgood i p)
    exact ⟨ε, hε, fun t htp p => ht t htp p (mem_univ p)⟩
  choose ε hε hsmall using hsmall
  let w := 1 + ∑ i, |c i| / ε i
  have hw : 0 < w := by
    dsimp [w]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hε i).le)
  have hc : ∀ i, |c i / w| < ε i := by
    intro i
    have hsum := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
      div_nonneg (abs_nonneg (c j)) (hε j).le) (Finset.mem_univ i)
    have hb : |c i| / ε i < w := by dsimp [w]; linarith
    rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw]
    have ht := (div_lt_iff₀ (hε i)).mp hb
    nlinarith
  refine ⟨w, hw, fun i p => ⟨?_, ?_⟩⟩
  · have hg := good_smul hw.ne' (hsmall i (c i / w) (hc i) p)
    convert hg using 1
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hw.ne']
  · have hg := good_smul hw.ne' (hsmall i (-(c i / w)) (by simpa using hc i) p)
    convert hg using 1
    rw [smul_add, smul_smul]
    simp only [mul_neg, mul_div_cancel₀ _ hw.ne', neg_smul, sub_eq_add_neg]
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.PhaseMean Set
theorem finite_good_weights {X : ℕ → ℕ → Type*}
    [∀ i j, TopologicalSpace (X i j)] [∀ i j, CompactSpace (X i j)] {n : ℕ}
    (B : ∀ i j, X i j → Fin 3 → RVec n) (L R : ∀ i j, X i j → Base)
    (hB : ∀ i j, Continuous (B i j)) (hL : ∀ i j, Continuous (L i j))
    (hR : ∀ i j, Continuous (R i j))
    (hgood : ∀ i j, i < j → ∀ p, Good (B i j p) (R i j p)) (N : ℕ) :
    ∃ w : ℕ → ℝ, (∀ i, i < N → 0 < w i) ∧
      ∀ i j, i < j → j < N → ∀ p,
        Good (B i j p) (w i • L i j p + w j • R i j p) ∧
        Good (B i j p) (w i • L i j p - w j • R i j p) := by
  classical
  induction N with
  | zero =>
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro i hi; omega
      · intro i j hij hj; omega
  | succ N ih =>
      obtain ⟨w, hwpos, hwgood⟩ := ih
      obtain ⟨lam, hlam, hlamgood⟩ := exists_dominant_weight
        (ι := Fin N) (X := fun i => X i N)
        (fun i => B i N) (fun i => R i N) (fun i => L i N)
        (fun i => hB i N) (fun i => hR i N) (fun i => hL i N)
        (fun i p => hgood i N i.isLt p) (fun i => w i)
      let w' : ℕ → ℝ := fun i => if i = N then lam else w i
      refine ⟨w', ?_, ?_⟩
      · intro i hi
        by_cases hiN : i = N
        · simpa [w', hiN] using hlam
        · have hiN' : i < N := by omega
          simpa [w', hiN] using hwpos i hiN'
      · intro i j hij hj p
        by_cases hjN : j = N
        · subst j
          have hiN : i ≠ N := Nat.ne_of_lt hij
          have hp := hlamgood ⟨i, hij⟩ p
          constructor
          · simpa [w', hiN, add_comm] using hp.1
          · have hn := good_neg hp.2
            simpa [w', hiN, neg_sub] using hn
        · have hjN' : j < N := by omega
          have hiN : i ≠ N := Nat.ne_of_lt (hij.trans hjN')
          simpa [w', hiN, hjN] using hwgood i j hij hjN' p
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes PhaseMean Set
lemma compact_finite_uniform_margin {X ι : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (f : ι → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (hpos : ∀ x ∈ K, ∃ i, 0 < f i x) :
    ∃ (s : Finset ι) (ε : ℝ), 0 < ε ∧ ∀ x ∈ K, ∃ i ∈ s, ε < f i x := by
  classical
  choose i hi using fun x : K => hpos x x.property
  let d (p : K) : ℝ := f (i p) p / 2
  have hd (p : K) : 0 < d p := half_pos (hi p)
  let U (p : K) : Set X := {x | d p < f (i p) x}
  have hU (p : K) : IsOpen (U p) := isOpen_lt continuous_const (hf (i p))
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩, ?_⟩
    change f (i ⟨x,hx⟩) x / 2 < f (i ⟨x,hx⟩) x
    linarith [hi ⟨x,hx⟩]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  by_cases htn : t.Nonempty
  · let ε : ℝ := t.inf' htn d
    have hε : 0 < ε := (Finset.lt_inf'_iff htn).mpr (fun p _ => hd p)
    refine ⟨t.image i, ε, hε, ?_⟩
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (ht hx)
    refine ⟨i p, Finset.mem_image.mpr ⟨p,hp,rfl⟩, ?_⟩
    exact lt_of_le_of_lt (Finset.inf'_le d hp) hxp
  · refine ⟨∅, 1, zero_lt_one, ?_⟩
    intro x hx
    obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (ht hx)
    exact (htn ⟨p,hp⟩).elim
public structure PhaseBasis where
  ξ : Fin 3 → Base
  Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ
  decomposition : ∀ H, ∑ i, Q i H • covectorSquare (ξ i) = H
  nonzero : ∀ i, ξ i ≠ 0
public abbrev PhaseInput (n : ℕ) := (Fin 3 → RVec n) × PhaseMean.Tensor
public def PhaseBasis.margin {n : ℕ} (P : PhaseBasis) (z : PhaseInput n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 =>
    min (P.Q i z.2) ‖secondQuadratic z.1 (-(P.ξ i).2, (P.ξ i).1)‖)
lemma PhaseBasis.margin_lt_iff {n : ℕ} (P : PhaseBasis) (z : PhaseInput n) (ε : ℝ) :
    ε < P.margin z ↔ ∀ i, ε < P.Q i z.2 ∧
      ε < ‖secondQuadratic z.1 (-(P.ξ i).2, (P.ξ i).1)‖ := by
  simp [PhaseBasis.margin, Finset.lt_inf'_iff, lt_min_iff]
lemma PhaseBasis.margin_continuous {n : ℕ} (P : PhaseBasis) :
    Continuous (P.margin (n := n)) := by
  apply Continuous.finset_inf'_apply
  intro i _
  exact ((P.Q i).continuous.comp continuous_snd).min
    (continuous_secondQuadratic.comp (continuous_fst.prodMk continuous_const)).norm
lemma positive_input_has_basis {n : ℕ} {z : PhaseInput n}
    (hB : z.1 ≠ 0) (hH0 : 0 < z.2 0) (hdet : 0 < z.2 0 * z.2 2 - (z.2 1)^2) :
    ∃ P : PhaseBasis, 0 < P.margin z := by
  obtain ⟨ξ,Q,hdec,hpos,hgood,_⟩ := positive_good_phase_data hB hH0 hdet
  let P : PhaseBasis := ⟨ξ,Q,hdec,fun i => (hgood i).1⟩
  refine ⟨P,(P.margin_lt_iff z 0).mpr (fun i => ?_)⟩
  exact ⟨hpos i, norm_pos_iff.mpr (hgood i).2⟩
theorem compact_positive_phase_bases {n : ℕ} {K : Set (PhaseInput n)}
    (hK : IsCompact K)
    (hB : ∀ z ∈ K, z.1 ≠ 0)
    (hH0 : ∀ z ∈ K, 0 < z.2 0)
    (hdet : ∀ z ∈ K, 0 < z.2 0 * z.2 2 - (z.2 1)^2) :
    ∃ (s : Finset PhaseBasis) (ε : ℝ), 0 < ε ∧ ∀ z ∈ K,
      ∃ P ∈ s, ∀ i, ε < P.Q i z.2 ∧
        ε < ‖secondQuadratic z.1 (-(P.ξ i).2, (P.ξ i).1)‖ := by
  obtain ⟨s,ε,hε,hs⟩ := compact_finite_uniform_margin hK
    (fun P : PhaseBasis => P.margin) (fun P => P.margin_continuous)
    (fun z hz => positive_input_has_basis (hB z hz) (hH0 z hz) (hdet z hz))
  refine ⟨s,ε,hε,fun z hz => ?_⟩
  obtain ⟨P,hP,hpm⟩ := hs z hz
  exact ⟨P,hP,(P.margin_lt_iff z ε).mp hpm⟩
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes PhaseMean Set
lemma secondQuadratic_smul_form {n : ℕ} (B : Fin 3 → RVec n) (v : Base) (a : ℝ) :
    secondQuadratic (a • B) v = a • secondQuadratic B v := by
  ext i
  simp only [secondQuadratic, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma good_smul_form_iff {n : ℕ} {B : Fin 3 → RVec n} {ξ : Base} {a : ℝ}
    (ha : a ≠ 0) : Good (a • B) ξ ↔ Good B ξ := by
  constructor
  · rintro ⟨hξ,hq⟩
    refine ⟨hξ,fun hz => hq ?_⟩
    rw [secondQuadratic_smul_form,hz,smul_zero]
  · rintro ⟨hξ,hq⟩
    exact ⟨hξ,by rw [secondQuadratic_smul_form]; exact smul_ne_zero ha hq⟩
theorem normalized_positive_phase_bases {n : ℕ} {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0 * H 2 - (H 1)^2) :
    ∃ (s : Finset PhaseBasis) (ε : ℝ), 0 < ε ∧
      ∀ (B : Fin 3 → RVec n) (H : PhaseMean.Tensor), B ≠ 0 → H ∈ T →
      ∃ P ∈ s, ∀ i, ε < P.Q i H ∧
        ε * ‖B‖ < ‖secondQuadratic B (-(P.ξ i).2, (P.ξ i).1)‖ := by
  let K : Set (PhaseInput n) := Metric.sphere 0 1 ×ˢ T
  have hK : IsCompact K := (isCompact_sphere (0 : Fin 3 → RVec n) 1).prod hT
  have hnorm (z : PhaseInput n) (hz : z ∈ K) : ‖z.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz.1
  obtain ⟨s,ε,hε,hs⟩ := compact_positive_phase_bases hK
    (fun z hz => norm_ne_zero_iff.mp (by rw [hnorm z hz]; norm_num))
    (fun z hz => hT0 z.2 hz.2) (fun z hz => hTd z.2 hz.2)
  refine ⟨s,ε,hε,fun B H hB hH => ?_⟩
  have hn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hunit : ‖(‖B‖⁻¹ : ℝ) • B‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  have hz : ((‖B‖⁻¹ : ℝ) • B,H) ∈ K :=
    ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hunit, hH⟩
  obtain ⟨P,hPs,hP⟩ := hs _ hz
  refine ⟨P,hPs,fun i => ⟨(hP i).1,?_⟩⟩
  have hi := (hP i).2
  simp only [secondQuadratic_smul_form, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hn] at hi
  have ht := mul_lt_mul_of_pos_right hi hn
  simpa only [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel₀ hn.ne', mul_one, one_mul] using ht
theorem uniform_normalized_phase_margin {n : ℕ} {ξ : Base} (hξ : ξ ≠ 0)
    {ε C : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B : Fin 3 → RVec n) (υ : Base),
      ‖B‖ = 1 → ε ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖ → ‖υ‖ ≤ C →
      ∀ t : ℝ, |t| < δ → Good B (ξ + t • υ) := by
  let K₀ : Set (Fin 3 → RVec n) :=
    Metric.sphere 0 1 ∩ {B | ε ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖}
  have hk₀ : IsCompact K₀ := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const
      (continuous_secondQuadratic.comp (continuous_id.prodMk continuous_const)).norm)
  let K : Set ((Fin 3 → RVec n) × Base) := K₀ ×ˢ Metric.closedBall 0 C
  have hk : IsCompact K := hk₀.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hd⟩ := uniform_good_perturbation hk continuous_fst continuous_const continuous_snd
    (fun p hp => ⟨hξ, norm_pos_iff.mp (hε.trans_le hp.1.2)⟩)
  refine ⟨δ,hδ,fun B υ hB hmargin hυ t ht => hd t ht (B,υ) ?_⟩
  exact ⟨⟨by simpa [Metric.mem_sphere, dist_zero_right] using hB, hmargin⟩,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hυ⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma dominant_power_ratio {ε a : ℝ} (ha : 1 ≤ a) (haε : 1 < ε * a)
    {i j : ℕ} (hij : i < j) : |a^i / a^j| < ε := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hp : a^(i+1) ≤ a^j := pow_le_pow_right₀ ha hij
  have ht : a^i / a^j ≤ 1 / a := by
    rw [div_le_div_iff₀ (pow_pos ha0 j) ha0]
    simpa [pow_succ] using hp
  have hε : 1 / a < ε := by
    rw [div_lt_iff₀ ha0]
    exact haε
  rw [abs_of_pos (div_pos (pow_pos ha0 i) (pow_pos ha0 j))]
  exact ht.trans_lt hε
lemma power_weight_pairs {n : ℕ} {B : Fin 3 → RVec n} {ξ υ : Base}
    {ε a : ℝ} (ha : 1 ≤ a) (haε : 1 < ε * a)
    (hmargin : ∀ t : ℝ, |t| < ε → Good B (ξ + t • υ))
    {i j : ℕ} (hij : i < j) :
    Good B (a^i • υ + a^j • ξ) ∧ Good B (a^i • υ - a^j • ξ) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hp := dominant_power_ratio ha haε hij
  have hplus := good_smul (pow_ne_zero j ha0.ne') (hmargin (a^i/a^j) hp)
  have hminus := good_smul (pow_ne_zero j ha0.ne')
    (hmargin (-(a^i/a^j)) (by simpa using hp))
  constructor
  · convert hplus using 1
    rw [smul_add, smul_smul, mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    exact add_comm _ _
  · have hn := good_neg hminus
    convert hn using 1
    rw [smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    simp only [neg_smul, neg_add_rev, neg_neg, sub_eq_add_neg]
theorem bounded_label_weights {ι X : Type*} {n N : ℕ} (label : ι → Fin N)
    (B : X → Fin 3 → RVec n) (ξ : ι → X → Base) (overlap : ι → ι → X → Prop)
    {ε : ℝ} (hε : 0 < ε)
    (hlabels : ∀ i j x, overlap i j x → (label i).val < (label j).val)
    (hmargin : ∀ i j x, overlap i j x → ∀ t : ℝ, |t| < ε →
      Good (B x) (ξ j x + t • ξ i x)) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ≤ (1 + 1/ε)^N) ∧
      (∀ i j x, overlap i j x →
        Good (B x) (w i • ξ i x + w j • ξ j x) ∧
        Good (B x) (w i • ξ i x - w j • ξ j x)) := by
  let a : ℝ := 1 + 1/ε
  have ha : 1 ≤ a := by dsimp [a]; linarith [one_div_pos.mpr hε]
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haε : 1 < ε * a := by
    dsimp [a]
    rw [mul_add, mul_one, mul_one_div_cancel hε.ne']
    linarith
  refine ⟨fun i => a^(label i).val, fun i => pow_pos ha0 _, ?_, ?_⟩
  · intro i
    exact pow_le_pow_right₀ ha (label i).isLt.le
  · intro i j x hx
    exact power_weight_pairs ha haε (hmargin i j x hx) (hlabels i j x hx)
theorem bounded_label_weights_symmetric {ι X : Type*} {n N : ℕ} (label : ι → Fin N)
    (B : X → Fin 3 → RVec n) (ξ : ι → X → Base) (overlap : ι → ι → X → Prop)
    {ε : ℝ} (hε : 0 < ε)
    (hsym : ∀ i j x, overlap i j x → overlap j i x)
    (hlabels : ∀ i j x, overlap i j x → label i ≠ label j)
    (hmargin : ∀ i j x, overlap i j x → ∀ t : ℝ, |t| < ε →
      Good (B x) (ξ j x + t • ξ i x)) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ≤ (1 + 1/ε)^N) ∧
      (∀ i j x, overlap i j x →
        Good (B x) (w i • ξ i x + w j • ξ j x) ∧
        Good (B x) (w i • ξ i x - w j • ξ j x)) := by
  let ordered (i j : ι) (x : X) := overlap i j x ∧ (label i).val < (label j).val
  obtain ⟨w,hwp,hwb,hw⟩ := bounded_label_weights label B ξ ordered hε
    (fun _ _ _ h => h.2) (fun i j x h => hmargin i j x h.1)
  refine ⟨w,hwp,hwb,fun i j x hij => ?_⟩
  have hne : (label i).val ≠ (label j).val :=
    fun he => hlabels i j x hij (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hw i j x ⟨hij,hlt⟩
  · obtain ⟨hp,hm⟩ := hw j i x ⟨hsym i j x hij,hgt⟩
    exact ⟨by simpa only [add_comm] using hp,
      by simpa only [neg_sub] using good_neg hm⟩
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes Set Metric
theorem universal_normalized_phase_margin {n : ℕ} {ε C : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B : Fin 3 → RVec n) (ξ υ : Base),
      ‖B‖ = 1 → ‖ξ‖ ≤ C → ‖υ‖ ≤ C →
      ε ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖ →
      ∀ t : ℝ, |t| < δ → Good B (ξ+t • υ) := by
  let K₀ : Set ((Fin 3 → RVec n) × Base) :=
    (sphere 0 1 ×ˢ closedBall 0 C) ∩
      {p | ε ≤ ‖secondQuadratic p.1 (-p.2.2,p.2.1)‖}
  have hc : Continuous (fun p : (Fin 3 → RVec n) × Base =>
      secondQuadratic p.1 (-p.2.2,p.2.1)) :=
    continuous_secondQuadratic.comp
      (continuous_fst.prodMk ((continuous_snd.snd.neg).prodMk continuous_snd.fst))
  have hK₀ : IsCompact K₀ := ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const hc.norm)
  let K : Set (((Fin 3 → RVec n) × Base) × Base) := K₀ ×ˢ closedBall 0 C
  have hgood (p : ((Fin 3 → RVec n) × Base) × Base) (hp : p ∈ K) : Good p.1.1 p.1.2 := by
    have hn : secondQuadratic p.1.1 (-p.1.2.2,p.1.2.1) ≠ 0 :=
      norm_pos_iff.mp (hε.trans_le hp.1.2)
    refine ⟨?_,hn⟩
    intro hz
    apply hn
    simp [hz,secondQuadratic]
  obtain ⟨δ,hδ,hd⟩ := uniform_good_perturbation (K := K)
    (hK₀.prod (isCompact_closedBall _ _)) continuous_fst.fst continuous_fst.snd continuous_snd hgood
  refine ⟨δ,hδ,fun B ξ υ hB hξ hυ hm t ht => hd t ht ((B,ξ),υ) ?_⟩
  exact ⟨⟨⟨by simpa [mem_sphere,dist_zero_right] using hB,
    by simpa [mem_closedBall,dist_zero_right] using hξ⟩,hm⟩,
    by simpa [mem_closedBall,dist_zero_right] using hυ⟩
theorem universal_relative_phase_margin {n : ℕ} {ε C : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B : Fin 3 → RVec n) (ξ υ : Base),
      B ≠ 0 → ‖ξ‖ ≤ C → ‖υ‖ ≤ C →
      ε * ‖B‖ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖ →
      ∀ t : ℝ, |t| < δ → Good B (ξ+t • υ) := by
  obtain ⟨δ,hδ,hd⟩ := universal_normalized_phase_margin (n := n) (C := C) hε
  refine ⟨δ,hδ,fun B ξ υ hB hξ hυ hm t ht => ?_⟩
  have hn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hu : ‖(‖B‖⁻¹ : ℝ) • B‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  have hm' : ε ≤ ‖secondQuadratic ((‖B‖⁻¹ : ℝ) • B) (-ξ.2,ξ.1)‖ := by
    rw [secondQuadratic_smul_form,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn]
    have hl := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hn.le)
    simpa [mul_assoc,← mul_assoc (‖B‖⁻¹) ε,mul_comm (‖B‖⁻¹) ε,
      mul_assoc,inv_mul_cancel₀ hn.ne'] using hl
  exact (good_smul_form_iff (inv_ne_zero hn.ne')).mp (hd _ ξ υ hu hξ hυ hm' t ht)
theorem uniform_bounded_coframe_weights {n N : ℕ} {ε C : ℝ} (hε : 0 < ε) :
    ∃ W : ℝ, 0 < W ∧ ∀ (ι X : Type*) (label : ι → Fin N)
      (B : X → Fin 3 → RVec n) (ξ : ι → X → Base) (support : ι → Set X),
      (∀ i x, x ∈ support i → ‖ξ i x‖ ≤ C) →
      (∀ i x, x ∈ support i → B x ≠ 0 ∧ ε*‖B x‖ ≤ ‖secondQuadratic (B x) (-(ξ i x).2,(ξ i x).1)‖) →
      (∀ i j x, i ≠ j → x ∈ support i → x ∈ support j → label i ≠ label j) →
      ∃ w : ι → ℝ, (∀ i, 0 < w i ∧ w i ≤ W) ∧
        ∀ i j x, i ≠ j → x ∈ support i → x ∈ support j →
          Good (B x) (w i • ξ i x+w j • ξ j x) ∧
          Good (B x) (w i • ξ i x-w j • ξ j x) := by
  obtain ⟨δ,hδ,hd⟩ := universal_relative_phase_margin (n := n) (C := C) hε
  refine ⟨(1+1/δ)^N,by positivity,fun ι X label B ξ S hC hm hl => ?_⟩
  let O (i j : ι) (x : X) := i ≠ j ∧ x ∈ S i ∧ x ∈ S j
  obtain ⟨w,hwp,hwb,hw⟩ := bounded_label_weights_symmetric label B ξ O hδ
    (fun i j x hij => ⟨hij.1.symm,hij.2.2,hij.2.1⟩)
    (fun i j x hij => hl i j x hij.1 hij.2.1 hij.2.2)
    (fun i j x hij t ht => hd (B x) (ξ j x) (ξ i x) (hm j x hij.2.2).1
      (hC j x hij.2.2) (hC i x hij.2.1) (hm j x hij.2.2).2 t ht)
  exact ⟨w,fun i => ⟨hwp i,hwb i⟩,fun i j x hij hi hj => hw i j x ⟨hij,hi,hj⟩⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes Set Metric
theorem universal_normalized_length_margin {n : ℕ} {ε C : ℝ} (hε : 0 < ε) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ (B : Fin 3 → RVec n) (ξ υ : Base),
      ‖B‖ = 1 → ‖ξ‖ ≤ C → ‖υ‖ ≤ C →
      ε ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖ →
      ∀ t : ℝ, |t| ≤ δ → κ ≤ ‖secondQuadratic B (-(ξ+t • υ).2,(ξ+t • υ).1)‖ := by
  obtain ⟨d,hd,hgood⟩ := universal_normalized_phase_margin (n := n) (C := C) hε
  let δ := d/2
  have hδ : 0 < δ := half_pos hd
  let K₀ : Set ((Fin 3 → RVec n) × Base) :=
    (sphere 0 1 ×ˢ closedBall 0 C) ∩ {p | ε ≤ ‖secondQuadratic p.1 (-p.2.2,p.2.1)‖}
  have hc : Continuous (fun p : (Fin 3 → RVec n) × Base =>
      secondQuadratic p.1 (-p.2.2,p.2.1)) :=
    continuous_secondQuadratic.comp
      (continuous_fst.prodMk ((continuous_snd.snd.neg).prodMk continuous_snd.fst))
  have hK₀ : IsCompact K₀ := ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const hc.norm)
  let K : Set (((Fin 3 → RVec n) × Base) × (Base × ℝ)) :=
    K₀ ×ˢ (closedBall 0 C ×ˢ Icc (-δ) δ)
  have hK : IsCompact K := hK₀.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  let f : (((Fin 3 → RVec n) × Base) × (Base × ℝ)) → ℝ := fun p =>
    ‖secondQuadratic p.1.1 (-(p.1.2+p.2.2 • p.2.1).2,(p.1.2+p.2.2 • p.2.1).1)‖
  have hg : Continuous (fun p : (((Fin 3 → RVec n) × Base) × (Base × ℝ)) =>
      (p.1.1, (-(p.1.2+p.2.2 • p.2.1).2,(p.1.2+p.2.2 • p.2.1).1))) := by fun_prop
  have hf : Continuous f := (continuous_secondQuadratic.comp hg).norm
  have hpos : ∀ p ∈ K, 0 < f p := by
    intro p hp
    have hb : ‖p.1.1‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hp.1.1.1
    have hξ : ‖p.1.2‖ ≤ C := by simpa only [mem_closedBall,dist_zero_right] using hp.1.1.2
    have hυ : ‖p.2.1‖ ≤ C := by simpa only [mem_closedBall,dist_zero_right] using hp.2.1
    have ht : |p.2.2| < d := (abs_le.mpr hp.2.2).trans_lt (by dsimp [δ]; linarith)
    exact norm_pos_iff.mpr (hgood p.1.1 p.1.2 p.2.1 hb hξ hυ hp.1.2 p.2.2 ht).2
  obtain ⟨κ,hκ,hb⟩ := hK.exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,κ,hδ,hκ,fun B ξ υ hB hξ hυ hm t ht => ?_⟩
  apply hb ((B,ξ),(υ,t))
  exact ⟨⟨⟨by simpa [mem_sphere,dist_zero_right] using hB,
    by simpa [mem_closedBall,dist_zero_right] using hξ⟩,hm⟩,
    by simpa [mem_closedBall,dist_zero_right] using hυ,abs_le.mp ht⟩
theorem universal_relative_length_margin {n : ℕ} {ε C : ℝ} (hε : 0 < ε) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ (B : Fin 3 → RVec n) (ξ υ : Base),
      B ≠ 0 → ‖ξ‖ ≤ C → ‖υ‖ ≤ C →
      ε*‖B‖ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖ →
      ∀ t : ℝ, |t| ≤ δ → κ*‖B‖ ≤ ‖secondQuadratic B (-(ξ+t • υ).2,(ξ+t • υ).1)‖ := by
  obtain ⟨δ,κ,hδ,hκ,hm⟩ := universal_normalized_length_margin (n := n) (C := C) hε
  refine ⟨δ,κ,hδ,hκ,fun B ξ υ hB hξ hυ hmargin t ht => ?_⟩
  have hn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hu : ‖(‖B‖⁻¹ : ℝ) • B‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  have hmargin' : ε ≤ ‖secondQuadratic ((‖B‖⁻¹ : ℝ) • B) (-ξ.2,ξ.1)‖ := by
    rw [secondQuadratic_smul_form,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn]
    have hl := mul_le_mul_of_nonneg_left hmargin (inv_nonneg.mpr hn.le)
    simpa [mul_assoc,← mul_assoc (‖B‖⁻¹) ε,mul_comm (‖B‖⁻¹) ε,
      mul_assoc,inv_mul_cancel₀ hn.ne'] using hl
  have hh := hm _ ξ υ hu hξ hυ hmargin' t ht
  rw [secondQuadratic_smul_form,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn] at hh
  have hl := mul_le_mul_of_nonneg_left hh hn.le
  simpa [← mul_assoc,mul_inv_cancel₀ hn.ne',mul_comm κ ‖B‖] using hl
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma norm_secondQuadratic_rotated_smul {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base) (a : ℝ) :
    ‖secondQuadratic B (-(a • ξ).2,(a • ξ).1)‖ =
      a^2*‖secondQuadratic B (-ξ.2,ξ.1)‖ := by
  have he : (-(a • ξ).2,(a • ξ).1) = a • (-ξ.2,ξ.1) := by
    ext <;> simp [mul_neg]
  rw [he,secondQuadratic_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]
lemma norm_secondQuadratic_rotated_neg {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base) :
    ‖secondQuadratic B (-(-ξ).2,(-ξ).1)‖ = ‖secondQuadratic B (-ξ.2,ξ.1)‖ := by
  simpa only [neg_one_smul,neg_sq,one_pow,one_mul] using
    norm_secondQuadratic_rotated_smul B ξ (-1)
lemma power_weight_length_pairs {n : ℕ} (B : Fin 3 → RVec n) (ξ υ : Base)
    {δ a κ : ℝ} (ha : 1 ≤ a) (haδ : 1 < δ*a)
    (hmargin : ∀ t : ℝ, |t| < δ → κ*‖B‖ ≤ ‖secondQuadratic B (-(ξ+t • υ).2,(ξ+t • υ).1)‖)
    {i j : ℕ} (hij : i < j) :
    κ*‖B‖ ≤ ‖secondQuadratic B (-(a^i • υ+a^j • ξ).2,(a^i • υ+a^j • ξ).1)‖ ∧
    κ*‖B‖ ≤ ‖secondQuadratic B (-(a^i • υ-a^j • ξ).2,(a^i • υ-a^j • ξ).1)‖ := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hp := dominant_power_ratio ha haδ hij
  have hpj : 1 ≤ a^j := one_le_pow₀ ha
  have hsq : 1 ≤ (a^j)^2 := by nlinarith
  have lift (v : Base) : ‖secondQuadratic B (-v.2,v.1)‖ ≤
      ‖secondQuadratic B (-(a^j • v).2,(a^j • v).1)‖ := by
    rw [norm_secondQuadratic_rotated_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (norm_nonneg (secondQuadratic B (-v.2,v.1)))
  have heplus : a^j • (ξ+(a^i/a^j) • υ) = a^i • υ+a^j • ξ := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    exact add_comm _ _
  have heminus : a^j • (ξ+(-(a^i/a^j)) • υ) = -(a^i • υ-a^j • ξ) := by
    rw [smul_add,smul_smul,mul_neg,mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    simp only [neg_smul]
    abel
  constructor
  · have hh := (hmargin _ hp).trans (lift _)
    simpa only [heplus] using hh
  · have hh := (hmargin (-(a^i/a^j)) (by simpa only [abs_neg] using hp)).trans (lift _)
    simpa only [heminus,norm_secondQuadratic_rotated_neg] using hh
lemma good_of_direction_length_pos {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base)
    (h : 0 < ‖secondQuadratic B (-ξ.2,ξ.1)‖) : Good B ξ := by
  refine ⟨?_, norm_pos_iff.mp h⟩
  intro hξ
  simp [hξ,secondQuadratic] at h
theorem quantitative_labeled_phase_lengths_with_catalog {ι X : Type*} {n N : ℕ}
    (label : ι → Fin N) {ε C : ℝ} (hε : 0 < ε) :
    ∃ stock : Finset ℝ, ∃ W κ : ℝ, 0 < W ∧ 0 < κ ∧
      ∀ (B : X → Fin 3 → RVec n) (ξ : ι → X → Base) (active : ι → X → Prop),
      (∀ i j x, i ≠ j → active i x → active j x → label i ≠ label j) →
      (∀ i x, active i x → B x ≠ 0 ∧ ‖ξ i x‖ ≤ C ∧
        ε*‖B x‖ ≤ ‖secondQuadratic (B x) (-(ξ i x).2,(ξ i x).1)‖) →
      ∃ w : ι → ℝ, (∀ i, w i ∈ stock) ∧ (∀ i, 1 ≤ w i ∧ w i ≤ W) ∧
      ∀ i j x, i ≠ j → active i x → active j x →
        κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
        κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ ∧
        Good (B x) (w i • ξ i x+w j • ξ j x) ∧ Good (B x) (w i • ξ i x-w j • ξ j x) := by
  classical
  obtain ⟨δ,κ,hδ,hκ,hm⟩ := universal_relative_length_margin (n := n) (C := C) hε
  let a : ℝ := 1+1/δ
  have ha : 1 ≤ a := by dsimp [a]; linarith [one_div_pos.mpr hδ]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have haδ : 1 < δ*a := by
    dsimp [a]
    rw [mul_add,mul_one,mul_one_div_cancel hδ.ne']
    linarith
  let stock : Finset ℝ := Finset.univ.image (fun j : Fin N => a^j.val)
  refine ⟨stock,a^N,κ,pow_pos ha0 N,hκ,?_⟩
  intro B ξ active hlabels hdata
  let w : ι → ℝ := fun i => a^(label i).val
  refine ⟨w,(fun i => Finset.mem_image.mpr ⟨label i,Finset.mem_univ _,rfl⟩),fun i => ⟨one_le_pow₀ ha,pow_le_pow_right₀ ha (label i).isLt.le⟩,?_⟩
  intro i j x hij hi hj
  have hw (i j : ι) (hi : active i x) (hj : active j x) (hl : (label i).val < (label j).val) :
      κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
      κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ := by
    exact power_weight_length_pairs (B x) (ξ j x) (ξ i x) ha haδ
      (fun t ht => hm (B x) (ξ j x) (ξ i x) (hdata j x hj).1
        (hdata j x hj).2.1 (hdata i x hi).2.1 (hdata j x hj).2.2 t ht.le) hl
  have hlengths :
      κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
      κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ := by
    have hne : (label i).val ≠ (label j).val := fun he => hlabels i j x hij hi hj (Fin.ext he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw i j hi hj hlt
    · obtain ⟨hp,hm⟩ := hw j i hj hi hgt
      constructor
      · simpa only [add_comm] using hp
      · have he : w j • ξ j x-w i • ξ i x = -(w i • ξ i x-w j • ξ j x) := by abel
        simpa only [he,norm_secondQuadratic_rotated_neg] using hm
  have hn : 0 < κ*‖B x‖ := mul_pos hκ (norm_pos_iff.mpr (hdata i x hi).1)
  exact ⟨hlengths.1,hlengths.2,good_of_direction_length_pos _ _ (hn.trans_le hlengths.1),
    good_of_direction_length_pos _ _ (hn.trans_le hlengths.2)⟩
theorem quantitative_labeled_phase_lengths {ι X : Type*} {n N : ℕ}
    (label : ι → Fin N) {ε C : ℝ} (hε : 0 < ε) :
    ∃ W κ : ℝ, 0 < W ∧ 0 < κ ∧
      ∀ (B : X → Fin 3 → RVec n) (ξ : ι → X → Base) (active : ι → X → Prop),
      (∀ i j x, i ≠ j → active i x → active j x → label i ≠ label j) →
      (∀ i x, active i x → B x ≠ 0 ∧ ‖ξ i x‖ ≤ C ∧
        ε*‖B x‖ ≤ ‖secondQuadratic (B x) (-(ξ i x).2,(ξ i x).1)‖) →
      ∃ w : ι → ℝ, (∀ i, 1 ≤ w i ∧ w i ≤ W) ∧
      ∀ i j x, i ≠ j → active i x → active j x →
        κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
        κ*‖B x‖ ≤ ‖secondQuadratic (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ ∧
        Good (B x) (w i • ξ i x+w j • ξ j x) ∧ Good (B x) (w i • ξ i x-w j • ξ j x) := by
  obtain ⟨stock,W,κ,hW,hκ,h⟩ := quantitative_labeled_phase_lengths_with_catalog
    (n := n) (C := C) label hε
  refine ⟨W,κ,hW,hκ,?_⟩
  intro B ξ active hlabels hdata
  obtain ⟨w,_,hw,hm⟩ := h B ξ active hlabels hdata
  exact ⟨w,hw,hm⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry
lemma norm_pullCovector_le (A : Base →L[ℝ] Base) (ξ : Base) :
    ‖pullCovector A ξ‖ ≤ 2*‖A‖*‖ξ‖ := by
  have hd : ‖dx‖ = 1 := by simp [dx,Prod.norm_def]
  have he : ‖dy‖ = 1 := by simp [dy,Prod.norm_def]
  have bound (v : Base) (hv : ‖v‖ = 1) : |ξ.1*(A v).1+ξ.2*(A v).2| ≤ 2*‖A‖*‖ξ‖ := by
    have hA : ‖A v‖ ≤ ‖A‖ := by simpa only [hv,mul_one] using A.le_opNorm v
    have h1 : |ξ.1*(A v).1| ≤ ‖ξ‖*‖A‖ := by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_fst_le ξ)
        ((show |(A v).1| ≤ ‖A v‖ by simpa using norm_fst_le (A v)).trans hA) (abs_nonneg _) (norm_nonneg _)
    have h2 : |ξ.2*(A v).2| ≤ ‖ξ‖*‖A‖ := by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_snd_le ξ)
        ((show |(A v).2| ≤ ‖A v‖ by simpa using norm_snd_le (A v)).trans hA) (abs_nonneg _) (norm_nonneg _)
    linarith [abs_add_le (ξ.1*(A v).1) (ξ.2*(A v).2)]
  change max ‖ξ.1*(A dx).1+ξ.2*(A dx).2‖ ‖ξ.1*(A dy).1+ξ.2*(A dy).2‖ ≤ _
  simpa only [Real.norm_eq_abs,max_le_iff] using And.intro (bound dx hd) (bound dy he)
theorem quantitative_chart_phase_margin {F : RField 4} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (ξ p : Base)
    {d C ε : ℝ} (hd : 0 < d) (hC : 0 < C) (hε : 0 < ε)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : d ≤ |coordDet (fderiv ℝ φ p)|) (hA : ‖fderiv ℝ φ p‖ ≤ C)
    (hB : realSecondTensor F (φ p) ≠ 0)
    (hmargin : ε*‖realSecondTensor F (φ p)‖ ≤
      ‖secondQuadratic (realSecondTensor F (φ p)) (-ξ.2,ξ.1)‖) :
    ‖pullCovector (fderiv ℝ φ p) ξ‖ ≤ 2*C*‖ξ‖ ∧
    d^2*ε/(4*C ^ 2)*‖realSecondTensor (F ∘ φ) p‖ ≤
      ‖secondQuadratic (realSecondTensor (F ∘ φ) p)
        (-(pullCovector (fderiv ℝ φ p) ξ).2,(pullCovector (fderiv ℝ φ p) ξ).1)‖ ∧
    Good (realSecondTensor (F ∘ φ) p) (pullCovector (fderiv ℝ φ p) ξ) ∧
    realSecondTensor (F ∘ φ) p ≠ 0 := by
  have hdet0 : coordDet (fderiv ℝ φ p) ≠ 0 := abs_pos.mp (hd.trans_le hdet)
  have hsq : d^2 ≤ (coordDet (fderiv ℝ φ p))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hd.le hdet 2
  have hbc : ‖realSecondTensor (F ∘ φ) p‖ ≤ 4*‖realSecondTensor F (φ p)‖*C ^ 2 := by
    apply (norm_realSecondTensor_comp_smooth hF hφ p hD hdet0).trans
    gcongr
  have hlength := norm_phase_length_comp_smooth hF hφ ξ p hD hdet0
  have hbound : d^2*ε/(4*C ^ 2)*‖realSecondTensor (F ∘ φ) p‖ ≤
      ‖secondQuadratic (realSecondTensor (F ∘ φ) p)
        (-(pullCovector (fderiv ℝ φ p) ξ).2,(pullCovector (fderiv ℝ φ p) ξ).1)‖ := by
    rw [hlength]
    calc
      _ ≤ d^2*ε/(4*C ^ 2)*(4*‖realSecondTensor F (φ p)‖*C ^ 2) := by gcongr
      _ = d^2*(ε*‖realSecondTensor F (φ p)‖) := by field_simp
      _ ≤ d^2*‖secondQuadratic (realSecondTensor F (φ p)) (-ξ.2,ξ.1)‖ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  have hpos : 0 < ‖secondQuadratic (realSecondTensor (F ∘ φ) p)
        (-(pullCovector (fderiv ℝ φ p) ξ).2,(pullCovector (fderiv ℝ φ p) ξ).1)‖ := by
    rw [hlength]
    exact mul_pos (sq_pos_of_ne_zero hdet0) ((mul_pos hε (norm_pos_iff.mpr hB)).trans_le hmargin)
  refine ⟨(norm_pullCovector_le _ _).trans ?_,hbound,good_of_direction_length_pos _ _ hpos,?_⟩
  · gcongr
  · intro hz
    simp only [hz,secondQuadratic,Pi.zero_apply,smul_zero,add_zero,norm_zero] at hpos
    exact lt_irrefl 0 hpos
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry Set Filter
lemma gramDet_comp_smooth {F : RField 4} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (p : Base) :
    NormalFrame.gramDet (coordDeriv dx (F ∘ φ) p) (coordDeriv dy (F ∘ φ) p) =
    ((fderiv ℝ φ p dx).1*(fderiv ℝ φ p dy).2-
      (fderiv ℝ φ p dx).2*(fderiv ℝ φ p dy).1)^2 *
      NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) := by
  rw [coordDeriv_comp_smooth hF hφ,coordDeriv_comp_smooth hF hφ]
  change NormalFrame.gramDet (coordDeriv (fderiv ℝ φ p dx) F (φ p))
    (coordDeriv (fderiv ℝ φ p dy) F (φ p)) = _
  rw [coordDeriv_eq_basis F (fderiv ℝ φ p dx),coordDeriv_eq_basis F (fderiv ℝ φ p dy),
    gramDet_change_basis]
theorem realSecondForm_comp_on {F : RField 4} {φ : Base → Base}
    {U V : Set Base} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U)
    {p : Base} (hp : p ∈ U) (hφp : φ p ∈ V) (v w : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : (fderiv ℝ φ p dx).1*(fderiv ℝ φ p dy).2-
      (fderiv ℝ φ p dx).2*(fderiv ℝ φ p dy).1 ≠ 0) :
    realSecondForm (F ∘ φ) v w p =
      realSecondForm F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p) := by
  obtain ⟨G,hG,_,_,heG⟩ := smooth_extension_near hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩ := smooth_extension_near hU hφ.contMDiffOn hp
  have ep := heΦ.eq_of_nhds
  have eD := heΦ.fderiv_eq (𝕜 := ℝ)
  have hc : ContinuousAt φ p := (hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp : G ∘ Φ =ᶠ[𝓝 p] F ∘ φ := by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG : NormalFrame.gramDet (coordDeriv dx G (Φ p)) (coordDeriv dy G (Φ p)) ≠ 0 := by
    rw [ep,(coordDeriv_eventuallyEq heG dx).eq_of_nhds,
      (coordDeriv_eventuallyEq heG dy).eq_of_nhds]
    exact hD
  have hdetΦ : (fderiv ℝ Φ p dx).1*(fderiv ℝ Φ p dy).2-
      (fderiv ℝ Φ p dx).2*(fderiv ℝ Φ p dy).1 ≠ 0 := by rwa [eD]
  have h := realSecondForm_comp_smooth hG.contDiff hΦ.contDiff v w p hDG hdetΦ
  rw [(realSecondForm_eventuallyEq hecomp v w).eq_of_nhds,eD,ep] at h
  rw [(realSecondForm_eventuallyEq heG _ _).eq_of_nhds] at h
  exact h
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry Set Filter
theorem quantitative_chart_phase_margin_on {F : RField 4} {φ : Base → Base}
    {U V : Set Base} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U)
    {p : Base} (hp : p ∈ U) (hφp : φ p ∈ V) (ξ : Base)
    {d C ε : ℝ} (hd : 0 < d) (hC : 0 < C) (hε : 0 < ε)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : d ≤ |coordDet (fderiv ℝ φ p)|) (hA : ‖fderiv ℝ φ p‖ ≤ C)
    (hB : realSecondTensor F (φ p) ≠ 0)
    (hmargin : ε*‖realSecondTensor F (φ p)‖ ≤
      ‖secondQuadratic (realSecondTensor F (φ p)) (-ξ.2,ξ.1)‖) :
    ‖pullCovector (fderiv ℝ φ p) ξ‖ ≤ 2*C*‖ξ‖ ∧
    d^2*ε/(4*C ^ 2)*‖realSecondTensor (F ∘ φ) p‖ ≤
      ‖secondQuadratic (realSecondTensor (F ∘ φ) p)
        (-(pullCovector (fderiv ℝ φ p) ξ).2,(pullCovector (fderiv ℝ φ p) ξ).1)‖ ∧
    Good (realSecondTensor (F ∘ φ) p) (pullCovector (fderiv ℝ φ p) ξ) ∧
    realSecondTensor (F ∘ φ) p ≠ 0 := by
  obtain ⟨G,hG,_,_,heG⟩ := smooth_extension_near hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩ := smooth_extension_near hU hφ.contMDiffOn hp
  have ep := heΦ.eq_of_nhds
  have eD := heΦ.fderiv_eq (𝕜 := ℝ)
  have hc : ContinuousAt φ p := (hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp : G ∘ Φ =ᶠ[𝓝 p] F ∘ φ := by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG : NormalFrame.gramDet (coordDeriv dx G (Φ p)) (coordDeriv dy G (Φ p)) ≠ 0 := by
    rw [ep,(coordDeriv_eventuallyEq heG dx).eq_of_nhds,
      (coordDeriv_eventuallyEq heG dy).eq_of_nhds]
    exact hD
  have hTG := (realSecondTensor_eventuallyEq heG).eq_of_nhds
  have hTF := (realSecondTensor_eventuallyEq hecomp).eq_of_nhds
  have h := quantitative_chart_phase_margin hG.contDiff hΦ.contDiff ξ p hd hC hε hDG
    (by simpa only [eD] using hdet) (by simpa only [eD] using hA)
    (by simpa only [ep,hTG] using hB) (by simpa only [ep,hTG] using hmargin)
  simpa only [eD,hTF] using h
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma coordinateMap_transition (F : M → Space) (q p : M)
    {x : SmallModes.Base} (hx : x ∈ (coordinateTransition q p).source) :
    coordinateMap F q (coordinateTransition q p x) = coordinateMap F p x := by
  change spaceCoordinates (F (coordinateInverse q (coordinateTransition q p x))) =
    spaceCoordinates (F (coordinateInverse p x))
  rw [← coordinateChart_symm_apply, ← coordinateChart_symm_apply]
  change spaceCoordinates (F ((coordinateChart q).symm
    (coordinateChart q ((coordinateChart p).symm x)))) = _
  have hqx : (coordinateChart p).symm x ∈ (coordinateChart q).source := hx.2
  rw [(coordinateChart q).left_inv hqx]
omit [IsManifold planeModel ∞ M] in
lemma coordinateMap_transition_eventuallyEq (F : M → Space) (q p : M)
    {x : SmallModes.Base} (hx : x ∈ (coordinateTransition q p).source) :
    coordinateMap F q ∘ coordinateTransition q p =ᶠ[𝓝 x] coordinateMap F p := by
  filter_upwards [(coordinateTransition q p).open_source.mem_nhds hx] with y hy
  exact coordinateMap_transition F q p hy
theorem actual_chart_phase_margin {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (q p : M)
    {x : SmallModes.Base} (hx : x ∈ (coordinateTransition q p).source) (ξ : SmallModes.Base)
    {d L ε : ℝ} (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hD : NormalFrame.gramDet (coordDeriv dx (coordinateMap F q) (coordinateTransition q p x))
      (coordDeriv dy (coordinateMap F q) (coordinateTransition q p x)) ≠ 0)
    (hdet : d ≤ |coordDet (fderiv ℝ (coordinateTransition q p) x)|)
    (hA : ‖fderiv ℝ (coordinateTransition q p) x‖ ≤ L)
    (hB : realSecondTensor (coordinateMap F q) (coordinateTransition q p x) ≠ 0)
    (hmargin : ε*‖realSecondTensor (coordinateMap F q) (coordinateTransition q p x)‖ ≤
      ‖secondQuadratic (realSecondTensor (coordinateMap F q) (coordinateTransition q p x)) (-ξ.2,ξ.1)‖) :
    ‖pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ‖ ≤ 2*L*‖ξ‖ ∧
    d^2*ε/(4*L^2)*‖realSecondTensor (coordinateMap F p) x‖ ≤
      ‖secondQuadratic (realSecondTensor (coordinateMap F p) x)
        (-(pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ).2,
          (pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ).1)‖ ∧
    Good (realSecondTensor (coordinateMap F p) x)
      (pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ) ∧
    realSecondTensor (coordinateMap F p) x ≠ 0 := by
  have hy : coordinateTransition q p x ∈ coordinateDomain q := by
    rw [← coordinateChart_target]
    exact (coordinateChart q).map_source hx.2
  have ht := quantitative_chart_phase_margin_on
    (coordinateTransition q p).open_source (coordinateDomain_open q)
    (coordinateMap_smoothOn hF q) (coordinateTransition_smoothOn q p)
    hx hy ξ hd hL hε hD hdet hA hB hmargin
  have he := (realSecondTensor_eventuallyEq
    (coordinateMap_transition_eventuallyEq F q p hx)).eq_of_nhds
  simpa only [he] using ht
end ClosedSurfaceR4
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma coordinateChart_compact_image {K : Set M} (hK : IsCompact K) (p : M)
    (hKs : K ⊆ (coordinateChart p).source) :
    IsCompact (coordinateChart p '' K) := hK.image_of_continuousOn ((coordinateChart p).continuousOn.mono hKs)
omit [IsManifold planeModel ∞ M] in
lemma coordinateChart_image_overlap {K : Set M} (q p : M)
    (hKp : K ⊆ (coordinateChart p).source) (hKq : K ⊆ (coordinateChart q).source) :
    coordinateChart p '' K ⊆ (coordinateTransition q p).source := by
  rintro x ⟨a,ha,rfl⟩
  constructor
  · exact (coordinateChart p).map_source (hKp ha)
  · change (coordinateChart p).symm (coordinateChart p a) ∈ (coordinateChart q).source
    rw [(coordinateChart p).left_inv (hKp ha)]
    exact hKq ha
theorem compact_overlap_phase_margin {K : Set M} (hK : IsCompact K) (q p : M)
    (hKp : K ⊆ (coordinateChart p).source) (hKq : K ⊆ (coordinateChart q).source) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ∀ x ∈ coordinateChart p '' K, ∀ ξ : SmallModes.Base, ∀ ε : ℝ, 0 < ε →
      NormalFrame.gramDet (coordDeriv dx (coordinateMap F q) (coordinateTransition q p x))
        (coordDeriv dy (coordinateMap F q) (coordinateTransition q p x)) ≠ 0 →
      realSecondTensor (coordinateMap F q) (coordinateTransition q p x) ≠ 0 →
      ε*‖realSecondTensor (coordinateMap F q) (coordinateTransition q p x)‖ ≤
        ‖secondQuadratic (realSecondTensor (coordinateMap F q) (coordinateTransition q p x)) (-ξ.2,ξ.1)‖ →
      ‖pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ‖ ≤ L*‖ξ‖ ∧
      η*ε*‖realSecondTensor (coordinateMap F p) x‖ ≤
        ‖secondQuadratic (realSecondTensor (coordinateMap F p) x)
          (-(pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ).2,
            (pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ).1)‖ ∧
      Good (realSecondTensor (coordinateMap F p) x)
        (pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ) ∧
      realSecondTensor (coordinateMap F p) x ≠ 0 := by
  obtain ⟨d,L,hd,hL,hbound⟩ := coordinateTransition_compact_bounds q p
    (coordinateChart_compact_image hK p hKp) (coordinateChart_image_overlap q p hKp hKq)
  refine ⟨d^2/(4*L^2),2*L,div_pos (sq_pos_of_pos hd)
    (mul_pos (by norm_num) (sq_pos_of_pos hL)),mul_pos (by norm_num) hL,?_⟩
  intro F hF x hx ξ ε hε hD hB hm
  have h := actual_chart_phase_margin hF q p
    (coordinateChart_image_overlap q p hKp hKq hx) ξ hd hL hε hD
    (hbound x hx).1 (hbound x hx).2 hB hm
  have he : d^2/(4*L^2)*ε = d^2*ε/(4*L^2) := by ring
  simpa only [he] using h
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def phaseLinear (ξ : SmallModes.Base) : SmallModes.Base →L[ℝ] ℝ :=
  ξ.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + ξ.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
lemma phaseLinear_apply (ξ x : SmallModes.Base) : phaseLinear ξ x = ξ.1*x.1+ξ.2*x.2 := rfl
public def atlasPhase (p : M) (ξ : SmallModes.Base) : M → ℝ := phaseLinear ξ ∘ coordinateChart p
lemma atlasPhase_smoothOn (p : M) (ξ : SmallModes.Base) :
    ContMDiffOn planeModel 𝓘(ℝ) ∞ (atlasPhase p ξ) (coordinateChart p).source :=
  (phaseLinear ξ).contDiff.contMDiff.comp_contMDiffOn (coordinateChart_smoothOn p)
public def phaseDerivative (f : SmallModes.Base → ℝ) (x : SmallModes.Base) : SmallModes.Base :=
  (fderiv ℝ f x dx,fderiv ℝ f x dy)
lemma phaseDerivative_linear_comp {φ : SmallModes.Base → SmallModes.Base}
    {x : SmallModes.Base} (hφ : DifferentiableAt ℝ φ x) (ξ : SmallModes.Base) :
    phaseDerivative (phaseLinear ξ ∘ φ) x = pullCovector (fderiv ℝ φ x) ξ := by
  have hd := ((phaseLinear ξ).hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  unfold phaseDerivative
  rw [hd]
  rfl
theorem actual_phase_differential (q p : M) (ξ : SmallModes.Base)
    {x : SmallModes.Base} (hx : x ∈ (coordinateTransition q p).source) :
    phaseDerivative (atlasPhase q ξ ∘ (coordinateChart p).symm) x =
      pullCovector (fderiv ℝ (coordinateTransition q p) x) ξ := by
  change phaseDerivative (phaseLinear ξ ∘ coordinateTransition q p) x = _
  have hc := ((coordinateTransition_smoothOn q p) x hx).contDiffAt
    ((coordinateTransition q p).open_source.mem_nhds hx)
  exact phaseDerivative_linear_comp (hc.differentiableAt (by simp)) ξ
omit [IsManifold planeModel ∞ M] in
lemma coordinateTransition_apply_chart (q p : M) {a : M}
    (ha : a ∈ (coordinateChart p).source) :
    coordinateTransition q p (coordinateChart p a) = coordinateChart q a := by
  change coordinateChart q ((coordinateChart p).symm (coordinateChart p a)) = _
  rw [(coordinateChart p).left_inv ha]
omit [IsManifold planeModel ∞ M] in
lemma coordinateTransition_mem_chart (q p : M) {a : M}
    (hap : a ∈ (coordinateChart p).source) (haq : a ∈ (coordinateChart q).source) :
    coordinateChart p a ∈ (coordinateTransition q p).source := by
  constructor
  · exact (coordinateChart p).map_source hap
  · change (coordinateChart p).symm (coordinateChart p a) ∈ (coordinateChart q).source
    rwa [(coordinateChart p).left_inv hap]
public def atlasPhaseCovector (q p : M) (ξ : SmallModes.Base) (a : M) : SmallModes.Base :=
  phaseDerivative (atlasPhase q ξ ∘ (coordinateChart p).symm) (coordinateChart p a)
theorem actual_phase_margin_at {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (q p : M) {a : M}
    (hap : a ∈ (coordinateChart p).source) (haq : a ∈ (coordinateChart q).source)
    (ξ : SmallModes.Base) {d L ε : ℝ} (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hD : NormalFrame.gramDet (coordDeriv dx (coordinateMap F q) (coordinateChart q a))
      (coordDeriv dy (coordinateMap F q) (coordinateChart q a)) ≠ 0)
    (hdet : d ≤ |coordDet (fderiv ℝ (coordinateTransition q p) (coordinateChart p a))|)
    (hA : ‖fderiv ℝ (coordinateTransition q p) (coordinateChart p a)‖ ≤ L)
    (hB : realSecondTensor (coordinateMap F q) (coordinateChart q a) ≠ 0)
    (hmargin : ε*‖realSecondTensor (coordinateMap F q) (coordinateChart q a)‖ ≤
      ‖secondQuadratic (realSecondTensor (coordinateMap F q) (coordinateChart q a)) (-ξ.2,ξ.1)‖) :
    ‖atlasPhaseCovector q p ξ a‖ ≤ 2*L*‖ξ‖ ∧
    d^2*ε/(4*L^2)*‖realSecondTensor (coordinateMap F p) (coordinateChart p a)‖ ≤
      ‖secondQuadratic (realSecondTensor (coordinateMap F p) (coordinateChart p a))
        (-(atlasPhaseCovector q p ξ a).2,(atlasPhaseCovector q p ξ a).1)‖ ∧
    Good (realSecondTensor (coordinateMap F p) (coordinateChart p a))
      (atlasPhaseCovector q p ξ a) ∧
    realSecondTensor (coordinateMap F p) (coordinateChart p a) ≠ 0 := by
  have hx := coordinateTransition_mem_chart q p hap haq
  have he := coordinateTransition_apply_chart q p hap
  have h := actual_chart_phase_margin hF q p hx ξ hd hL hε
    (by simpa only [he] using hD) hdet hA
    (by simpa only [he] using hB) (by simpa only [he] using hmargin)
  unfold atlasPhaseCovector
  rw [actual_phase_differential q p ξ hx]
  exact h
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open ClosedSurfaceR4.SmallModes Set
public def phaseCoframe (ξ : Base) : Base →ₗ[ℝ] Base where
  toFun p := (ξ.1 * p.1 + ξ.2 * p.2, -ξ.2 * p.1 + ξ.1 * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
public def phaseCoframeInv (ξ : Base) : Base →ₗ[ℝ] Base where
  toFun p := ((ξ.1 * p.1 - ξ.2 * p.2) / (ξ.1^2 + ξ.2^2),
    (ξ.2 * p.1 + ξ.1 * p.2) / (ξ.1^2 + ξ.2^2))
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
lemma covector_length_sq_pos {ξ : Base} (hξ : ξ ≠ 0) : 0 < ξ.1^2 + ξ.2^2 := by
  by_contra h
  have ha : ξ.1 = 0 := by nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2]
  have hb : ξ.2 = 0 := by nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2]
  exact hξ (Prod.ext ha hb)
lemma phaseCoframe_left_inv {ξ : Base} (hξ : ξ ≠ 0) :
    Function.LeftInverse (phaseCoframeInv ξ) (phaseCoframe ξ) := by
  intro p
  have hd := (covector_length_sq_pos hξ).ne'
  ext <;> simp only [phaseCoframe, phaseCoframeInv, LinearMap.coe_mk, AddHom.coe_mk] <;>
    field_simp <;> ring
lemma phaseCoframe_right_inv {ξ : Base} (hξ : ξ ≠ 0) :
    Function.RightInverse (phaseCoframeInv ξ) (phaseCoframe ξ) := by
  intro p
  have hd := (covector_length_sq_pos hξ).ne'
  ext <;> simp only [phaseCoframe, phaseCoframeInv, LinearMap.coe_mk, AddHom.coe_mk] <;>
    field_simp <;> ring
public def phaseEquiv (ξ : Base) (hξ : ξ ≠ 0) : Base ≃L[ℝ] Base :=
  (LinearEquiv.ofLinearMap (phaseCoframe ξ) (phaseCoframeInv ξ)
    (LinearMap.ext (phaseCoframe_right_inv hξ))
    (LinearMap.ext (phaseCoframe_left_inv hξ))).toContinuousLinearEquiv
@[simp] lemma phaseEquiv_apply (ξ : Base) (hξ : ξ ≠ 0) (p : Base) :
    phaseEquiv ξ hξ p = (ξ.1 * p.1 + ξ.2 * p.2, -ξ.2 * p.1 + ξ.1 * p.2) := rfl
@[simp] lemma phaseEquiv_symm_apply (ξ : Base) (hξ : ξ ≠ 0) (p : Base) :
    (phaseEquiv ξ hξ).symm p = ((ξ.1 * p.1 - ξ.2 * p.2) / (ξ.1^2 + ξ.2^2),
      (ξ.2 * p.1 + ξ.1 * p.2) / (ξ.1^2 + ξ.2^2)) := rfl
theorem exists_phase_complement {ξ : Base} (hξ : ξ ≠ 0) :
    ∃ χ : Base ≃L[ℝ] Base,
      (∀ p, (χ p).1 = ξ.1 * p.1 + ξ.2 * p.2) ∧
      χ.symm (0,1) = (ξ.1^2 + ξ.2^2)⁻¹ • (-ξ.2, ξ.1) := by
  refine ⟨phaseEquiv ξ hξ, fun p => rfl, ?_⟩
  ext <;> simp [div_eq_mul_inv, mul_comm]
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry Set
open scoped ContDiff
lemma phaseInverse_det {ξ : Base} (hξ : ξ ≠ 0) :
    (((phaseEquiv ξ hξ).symm dx).1 * ((phaseEquiv ξ hξ).symm dy).2 -
      ((phaseEquiv ξ hξ).symm dx).2 * ((phaseEquiv ξ hξ).symm dy).1) ≠ 0 := by
  have hd : ξ.1 ^ 2 + ξ.2 ^ 2 ≠ 0 := (covector_length_sq_pos hξ).ne'
  have he :
      (((phaseEquiv ξ hξ).symm dx).1 * ((phaseEquiv ξ hξ).symm dy).2 -
        ((phaseEquiv ξ hξ).symm dx).2 * ((phaseEquiv ξ hξ).symm dy).1) =
        (ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹ := by
    simp only [phaseEquiv_symm_apply, dx, dy]
    field_simp
    ring
  rw [he]
  exact inv_ne_zero hd
lemma phaseInverse_dy {ξ : Base} (hξ : ξ ≠ 0) :
    (phaseEquiv ξ hξ).symm dy = (ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹ • (-ξ.2, ξ.1) := by
  ext <;> simp [dy, div_eq_mul_inv, mul_comm]
theorem realSecond_phase {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {ξ : Base} (hξ : ξ ≠ 0) (p : Base)
    (hImm : Function.Injective (fderiv ℝ F ((phaseEquiv ξ hξ).symm p))) :
    realSecond (F ∘ (phaseEquiv ξ hξ).symm) p =
      ((ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹) ^ 2 •
        secondQuadratic (realSecondTensor F ((phaseEquiv ξ hξ).symm p)) (-ξ.2, ξ.1) := by
  change realSecondForm (F ∘ (phaseEquiv ξ hξ).symm) dy dy p = _
  have he := realSecondForm_comp_linear hF (phaseEquiv ξ hξ).symm.toContinuousLinearMap
    dy dy p (gramDet_ne_zero_of_injective _ hImm) (phaseInverse_det hξ)
  simp only [ContinuousLinearEquiv.coe_coe] at he
  rw [he]
  rw [phaseInverse_dy, realSecondForm_quadratic hF, secondQuadratic_smul]
theorem realModeDomain_phase {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {O : Set Base} (hO : IsOpen O) {ξ : Base} (hξ : ξ ≠ 0)
    (hImm : ∀ p ∈ O, Function.Injective (fderiv ℝ F p))
    (hgood : ∀ p ∈ O, Good (realSecondTensor F p) ξ) :
    RealModeDomain (F ∘ (phaseEquiv ξ hξ).symm) ((phaseEquiv ξ hξ) '' O) := by
  refine ⟨(phaseEquiv ξ hξ).isOpenMap O hO, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    apply gramDet_ne_zero_of_injective
    rw [fderiv_comp _ (hF.differentiable (by simp) _)
      (phaseEquiv ξ hξ).symm.differentiableAt]
    simpa only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      (hImm p hp).comp (phaseEquiv ξ hξ).symm.injective
  · rintro _ ⟨p, hp, rfl⟩
    have hi : Function.Injective (fderiv ℝ F
        ((phaseEquiv ξ hξ).symm ((phaseEquiv ξ hξ) p))) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hImm p hp
    rw [realSecond_phase hF hξ _ hi, ContinuousLinearEquiv.symm_apply_apply]
    exact smul_ne_zero (pow_ne_zero 2 (inv_ne_zero (covector_length_sq_pos hξ).ne'))
      (hgood p hp).2
public def supportedFreeChartOfPhase {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {O S : Set Base} (hO : IsOpen O) (hS : IsClosed S) (hSO : S ⊆ O)
    {ξ : Base} (hξ : ξ ≠ 0) (ψ : Base → ℝ)
    (hImm : ∀ p ∈ O, Function.Injective (fderiv ℝ F p))
    (hgood : ∀ p ∈ O, Good (realSecondTensor F p) ξ)
    (hsupp : ∀ p ∈ O, phaseEquiv ξ hξ p ∈ tsupport ψ → p ∈ S) :
    SupportedFreeChart F (fun p => ξ.1 * p.1 + ξ.2 * p.2) ψ S where
  U := O
  V := (phaseEquiv ξ hξ) '' O
  χ := phaseEquiv ξ hξ
  e := (phaseEquiv ξ hξ).symm
  openU := hO
  closedS := hS
  supportU := hSO
  smoothFe := hF.comp (phaseEquiv ξ hξ).symm.contDiff
  domain := realModeDomain_phase hF hO hξ hImm hgood
  smoothχ := (phaseEquiv ξ hξ).contDiff.contDiffOn
  maps := fun p hp => ⟨p, hp, rfl⟩
  inverse := fun _ _ => (phaseEquiv ξ hξ).symm_apply_apply _
  phase := fun _ _ => rfl
  cutoff := hsupp
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def linearPhaseChart (ξ : Base) (hξ : ξ ≠ 0) (U : Set Base) (hU : IsOpen U) :
    OpenPartialHomeomorph Base Base where
  toFun := phaseEquiv ξ hξ
  invFun := (phaseEquiv ξ hξ).symm
  source := U
  target := (phaseEquiv ξ hξ) '' U
  map_source' := fun x hx => ⟨x,hx,rfl⟩
  map_target' := by
    rintro y ⟨x,hx,rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  left_inv' := fun x _ => (phaseEquiv ξ hξ).symm_apply_apply x
  right_inv' := fun x _ => (phaseEquiv ξ hξ).apply_symm_apply x
  open_source := hU
  open_target := (phaseEquiv ξ hξ).isOpenMap U hU
  continuousOn_toFun := (phaseEquiv ξ hξ).continuous.continuousOn
  continuousOn_invFun := (phaseEquiv ξ hξ).symm.continuous.continuousOn
@[simp] lemma linearPhaseChart_source (ξ : Base) (hξ : ξ ≠ 0) (U : Set Base) (hU : IsOpen U) :
    (linearPhaseChart ξ hξ U hU).source = U := rfl
@[simp] lemma linearPhaseChart_target (ξ : Base) (hξ : ξ ≠ 0) (U : Set Base) (hU : IsOpen U) :
    (linearPhaseChart ξ hξ U hU).target = (phaseEquiv ξ hξ) '' U := rfl
@[simp] lemma linearPhaseChart_apply (ξ : Base) (hξ : ξ ≠ 0) (U : Set Base) (hU : IsOpen U)
    (x : Base) : linearPhaseChart ξ hξ U hU x = phaseEquiv ξ hξ x := rfl
@[simp] lemma linearPhaseChart_symm_apply (ξ : Base) (hξ : ξ ≠ 0) (U : Set Base) (hU : IsOpen U)
    (x : Base) : (linearPhaseChart ξ hξ U hU).symm x = (phaseEquiv ξ hξ).symm x := rfl
lemma linearPhaseChart_smooth (ξ : Base) (hξ : ξ ≠ 0) (U : Set Base) (hU : IsOpen U) :
    ContDiff ℝ ∞ (linearPhaseChart ξ hξ U hU) ∧
      ContDiff ℝ ∞ (linearPhaseChart ξ hξ U hU).symm :=
  ⟨(phaseEquiv ξ hξ).contDiff,(phaseEquiv ξ hξ).symm.contDiff⟩
lemma linearPhaseChart_phase (ξ : Base) (hξ : ξ ≠ 0) (U : Set Base) (hU : IsOpen U)
    (x : Base) : (linearPhaseChart ξ hξ U hU x).1 = phaseLinear ξ x := rfl
lemma linearPhaseChart_modeDomain {F : RealModes.RField 4} (hF : ContDiff ℝ ∞ F)
    {U : Set Base} (hU : IsOpen U) {ξ : Base} (hξ : ξ ≠ 0)
    (hImm : ∀ x ∈ U, Function.Injective (fderiv ℝ F x))
    (hgood : ∀ x ∈ U, Good (RealModes.realSecondTensor F x) ξ) :
    RealModes.RealModeDomain (F ∘ (linearPhaseChart ξ hξ U hU).symm)
      (linearPhaseChart ξ hξ U hU).target :=
  RealModes.realModeDomain_phase hF hU hξ hImm hgood
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
lemma phaseLinear_phaseDerivative (φ : Base → ℝ) (p : Base) :
    phaseLinear (phaseDerivative φ p) = fderiv ℝ φ p := by
  apply ContinuousLinearMap.ext
  intro v
  have he : v = v.1 • dx + v.2 • dy := by ext <;> simp [dx,dy]
  conv_rhs => rw [he]
  simp only [map_add,map_smul,smul_eq_mul,phaseLinear_apply,phaseDerivative]
  ring
theorem exists_smooth_phase_chart {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {p : Base} (hp : phaseDerivative φ p ≠ 0) :
    ∃ e : OpenPartialHomeomorph Base Base, p ∈ e.source ∧
      (∀ x, (e x).1 = φ x) ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let L := phaseEquiv (phaseDerivative φ p) hp
  let f : Base → Base := fun x => (φ x,(L x).2)
  have hf : ContDiff ℝ ∞ f := hφ.prodMk (contDiff_snd.comp L.contDiff)
  have hφ' : HasFDerivAt φ (phaseLinear (phaseDerivative φ p)) p := by
    rw [phaseLinear_phaseDerivative]
    exact (hφ.differentiable (by simp) p).hasFDerivAt
  have hf' : HasFDerivAt f L.toContinuousLinearMap p := by
    have hprod := hφ'.prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p L.hasFDerivAt)
    have heq : (phaseLinear (phaseDerivative φ p)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap) = L.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [heq] at hprod
    exact hprod
  let e₀ := hf.contDiffAt.toOpenPartialHomeomorph f hf' (by simp)
  let W := {x : Base | IsUnit (fderiv ℝ f x)}
  have hW : IsOpen W := Units.isOpen.preimage (hf.continuous_fderiv (by simp))
  have hpW : p ∈ W := by
    change IsUnit (fderiv ℝ f p)
    rw [hf'.fderiv]
    exact L.toUnit.isUnit
  let e := e₀.restrOpen W hW
  have he : (e : Base → Base) = f := rfl
  refine ⟨e,?_,?_,?_,?_⟩
  · exact ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp),hpW⟩
  · exact fun x => rfl
  · simpa only [he] using hf
  · intro y hy
    have hunit : IsUnit (fderiv ℝ f (e.symm y)) := (e.map_target hy).2
    obtain ⟨u,hu⟩ := hunit
    let D := ContinuousLinearEquiv.ofUnit u
    have hd : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he]
      have hfd := (hf.differentiable (by simp) (e.symm y)).hasFDerivAt
      rw [← hu] at hfd
      exact hfd
    exact (e.contDiffAt_symm hy hd (by rw [he]; exact hf.contDiffAt)).contDiffWithinAt
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def convexQuadraticPhase (ell : Base) (L : ℝ) (p : Base) : ℝ :=
  phaseLinear ell p + (L / 2) * (p.1^2 + p.2^2)
lemma convexQuadraticPhase_smooth (ell : Base) (L : ℝ) :
    ContDiff ℝ ∞ (convexQuadraticPhase ell L) := by
  exact (phaseLinear ell).contDiff.add
    (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
lemma convexQuadraticPhase_hasFDerivAt (ell : Base) (L : ℝ) (p : Base) :
    HasFDerivAt (convexQuadraticPhase ell L) (phaseLinear (ell + L • p)) p := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hh := (phaseLinear ell).hasFDerivAt (x := p) |>.add
    (((h1.pow 2).add (h2.pow 2)).const_mul (L / 2))
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, phaseLinear_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    two_smul, smul_eq_mul]
  ring
lemma convexQuadraticPhase_coordDeriv (ell : Base) (L : ℝ) (p v : Base) :
    coordDeriv v (convexQuadraticPhase ell L) p = phaseLinear (ell + L • p) v := by
  exact congrArg (fun f : Base →L[ℝ] ℝ => f v)
    (convexQuadraticPhase_hasFDerivAt ell L p).fderiv
lemma convexQuadraticPhase_phaseDerivative (ell : Base) (L : ℝ) (p : Base) :
    phaseDerivative (convexQuadraticPhase ell L) p = ell + L • p := by
  unfold phaseDerivative
  rw [(convexQuadraticPhase_hasFDerivAt ell L p).fderiv]
  ext <;> simp [phaseLinear_apply, dx, dy]
lemma convexQuadraticPhase_regular {ell p : Base} {L : ℝ} (hL : 0 ≤ L)
    (hp : L * ‖p‖ < ‖ell‖) : phaseDerivative (convexQuadraticPhase ell L) p ≠ 0 := by
  rw [convexQuadraticPhase_phaseDerivative]
  intro he
  have heq : ell = -(L • p) := eq_neg_of_add_eq_zero_left he
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL] at hp
  exact (lt_irrefl _ hp)
theorem convexQuadraticPhase_chart {ell p : Base} {L : ℝ} (hL : 0 ≤ L)
    (hp : L * ‖p‖ < ‖ell‖) :
    ∃ e : OpenPartialHomeomorph Base Base, p ∈ e.source ∧
      (∀ x, (e x).1 = convexQuadraticPhase ell L x) ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  exists_smooth_phase_chart (convexQuadraticPhase_smooth ell L)
    (convexQuadraticPhase_regular hL hp)
lemma convexQuadraticPhase_second (ell : Base) (L : ℝ) (p v w : Base) :
    coordDeriv v (coordDeriv w (convexQuadraticPhase ell L)) p =
      L * (v.1*w.1 + v.2*w.2) := by
  have he : coordDeriv w (convexQuadraticPhase ell L) =
      fun p => phaseLinear ell w + L * phaseLinear w p := by
    funext q
    rw [convexQuadraticPhase_coordDeriv]
    simp only [phaseLinear_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [he]
  have hh := (hasFDerivAt_const (phaseLinear ell w) p).add
    ((phaseLinear w).hasFDerivAt (x := p) |>.const_mul L)
  change (fderiv ℝ ((fun _ : Base => phaseLinear ell w) +
    fun p => L * phaseLinear w p) p) v = _
  rw [hh.fderiv]
  simp only [smul_apply, smul_eq_mul, zero_add, phaseLinear_apply]
  ring
public abbrev MetricFirstJet := PhaseMean.Tensor × (Base →L[ℝ] PhaseMean.Tensor)
public def metricJetDet (J : MetricFirstJet) : ℝ := J.1 0 * J.1 2 - (J.1 1)^2
public def metricConnectionAt (J : MetricFirstJet) : Fin 3 → Base :=
  let a : Fin 3 → ℝ := ![J.2 dx 0 / 2, J.2 dy 0 / 2, J.2 dy 1 - J.2 dx 2 / 2]
  let b : Fin 3 → ℝ := ![J.2 dx 1 - J.2 dy 0 / 2, J.2 dx 2 / 2, J.2 dy 2 / 2]
  fun i => ((J.1 2 * a i - J.1 1 * b i) / metricJetDet J,
    (J.1 0 * b i - J.1 1 * a i) / metricJetDet J)
lemma metricConnectionAt_contDiffAt {J : MetricFirstJet} (hJ : metricJetDet J ≠ 0) :
    ContDiffAt ℝ ∞ metricConnectionAt J := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;>
    simp only [metricConnectionAt, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    unfold metricJetDet at * <;> fun_prop (disch := exact hJ)
theorem compact_metricConnection_bound {K : Set MetricFirstJet} (hK : IsCompact K)
    (hdet : ∀ J ∈ K, metricJetDet J ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ J ∈ K, ∀ i, ‖metricConnectionAt J i‖ ≤ B := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (fun J hJ => (metricConnectionAt_contDiffAt (hdet J hJ)).continuousAt.continuousWithinAt)
  refine ⟨max 0 B, le_max_left _ _, fun J hJ i => ?_⟩
  exact (norm_le_pi_norm _ i).trans ((hB J hJ).trans (le_max_right _ _))
public def connectionContract (Gamma : Fin 3 → Base) (v w : Base) : Base :=
  (v.1*w.1) • Gamma 0 + (v.1*w.2 + v.2*w.1) • Gamma 1 + (v.2*w.2) • Gamma 2
public def coordinateMetricHessian (h : Base → PhaseMean.Tensor) (phi : Base → ℝ)
    (p v w : Base) : ℝ :=
  coordDeriv v (coordDeriv w phi) p -
    phaseLinear (phaseDerivative phi p) (connectionContract (metricConnectionAt (h p,fderiv ℝ h p)) v w)
lemma convexQuadraticPhase_hessian (h : Base → PhaseMean.Tensor) (ell : Base) (L : ℝ)
    (p v w : Base) :
    coordinateMetricHessian h (convexQuadraticPhase ell L) p v w =
      L * (v.1*w.1 + v.2*w.2) - phaseLinear (ell + L • p)
        (connectionContract (metricConnectionAt (h p,fderiv ℝ h p)) v w) := by
  rw [coordinateMetricHessian, convexQuadraticPhase_second,
    convexQuadraticPhase_phaseDerivative]
lemma coordinateMetricHessian_fst_dy (h : Base → PhaseMean.Tensor) (p : Base) :
    coordinateMetricHessian h (Prod.fst : Base → ℝ) p dy dy =
      -(metricConnectionAt (h p,fderiv ℝ h p) 2).1 := by
  have he : convexQuadraticPhase dx 0 = (Prod.fst : Base → ℝ) := by
    funext q
    simp [convexQuadraticPhase, phaseLinear_apply, dx]
  have hh := convexQuadraticPhase_hessian h dx 0 p dy dy
  rw [he] at hh
  simpa [connectionContract, phaseLinear_apply, dx, dy] using hh
private lemma abs_quadratic_combination {a b c B x y : ℝ} (hB : 0 ≤ B)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
    |x^2*a + (x*y+y*x)*b + y^2*c| ≤ 2*B*(x^2+y^2) := by
  have hm : x*y+y*x = 2*x*y := by ring
  rw [hm]
  have h1 : |x^2*a| ≤ x^2*B := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg x)
  have h2 : |2*x*y*b| ≤ 2 * |x| * |y| * B := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : |y^2*c| ≤ y^2*B := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg y)
  have hxy : 2 * |x| * |y| ≤ x^2+y^2 := by
    nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hmB := mul_le_mul_of_nonneg_right hxy hB
  have htri := (abs_add_le (x^2*a+2*x*y*b) (y^2*c)).trans
    (add_le_add (abs_add_le (x^2*a) (2*x*y*b)) le_rfl)
  nlinarith
lemma connectionContract_diagonal_bound {Gamma : Fin 3 → Base} {B : ℝ}
    (hB : 0 ≤ B) (hGamma : ∀ i, ‖Gamma i‖ ≤ B) (v : Base) :
    |(connectionContract Gamma v v).1| ≤ 2*B*(v.1^2+v.2^2) ∧
      |(connectionContract Gamma v v).2| ≤ 2*B*(v.1^2+v.2^2) := by
  have h1 (i : Fin 3) : |(Gamma i).1| ≤ B := by
    exact (norm_fst_le (Gamma i)).trans (hGamma i)
  have h2 (i : Fin 3) : |(Gamma i).2| ≤ B := by
    exact (norm_snd_le (Gamma i)).trans (hGamma i)
  constructor
  · simpa only [connectionContract, Prod.fst_add, Prod.smul_fst, smul_eq_mul, pow_two] using
      (abs_quadratic_combination (x := v.1) (y := v.2) hB (h1 0) (h1 1) (h1 2))
  · simpa only [connectionContract, Prod.snd_add, Prod.smul_snd, smul_eq_mul, pow_two] using
      (abs_quadratic_combination (x := v.1) (y := v.2) hB (h2 0) (h2 1) (h2 2))
theorem convexQuadraticPhase_hessian_lower {h : Base → PhaseMean.Tensor}
    {ell p : Base} {L B K r : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hK : ‖ell‖ ≤ K) (hp : ‖p‖ ≤ r)
    (hGamma : ∀ i, ‖metricConnectionAt (h p,fderiv ℝ h p) i‖ ≤ B)
    (v : Base) :
    (L - 4*B*(K+L*r)) * (v.1^2+v.2^2) ≤
      coordinateMetricHessian h (convexQuadraticPhase ell L) p v v := by
  have hg1 : |ell.1+L*p.1| ≤ K+L*r := by
    calc
      _ ≤ |ell.1|+|L*p.1| := abs_add_le _ _
      _ ≤ K+L*r := by
        rw [abs_mul, abs_of_nonneg hL]
        exact add_le_add ((norm_fst_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_fst_le p).trans hp) hL)
  have hg2 : |ell.2+L*p.2| ≤ K+L*r := by
    calc
      _ ≤ |ell.2|+|L*p.2| := abs_add_le _ _
      _ ≤ K+L*r := by
        rw [abs_mul, abs_of_nonneg hL]
        exact add_le_add ((norm_snd_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_snd_le p).trans hp) hL)
  obtain ⟨hc1,hc2⟩ := connectionContract_diagonal_bound hB hGamma v
  let C := connectionContract (metricConnectionAt (h p,fderiv ℝ h p)) v v
  have hdot : |phaseLinear (ell+L • p) C| ≤ 4*B*(K+L*r)*(v.1^2+v.2^2) := by
    have hk : 0 ≤ K+L*r := (abs_nonneg _).trans hg1
    calc
      _ ≤ |ell.1+L*p.1| * |C.1| + |ell.2+L*p.2| * |C.2| := by
        simpa only [phaseLinear_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, abs_mul] using
          abs_add_le ((ell.1+L*p.1)*C.1) ((ell.2+L*p.2)*C.2)
      _ ≤ (K+L*r)*(2*B*(v.1^2+v.2^2)) +
          (K+L*r)*(2*B*(v.1^2+v.2^2)) :=
        add_le_add (mul_le_mul hg1 hc1 (abs_nonneg _) hk)
          (mul_le_mul hg2 hc2 (abs_nonneg _) hk)
      _ = _ := by ring
  rw [convexQuadraticPhase_hessian]
  have hh := (le_abs_self (phaseLinear (ell+L • p) C)).trans hdot
  dsimp only [C] at hh
  nlinarith
theorem exists_uniform_convex_quadratic_phases {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ (h : Base → PhaseMean.Tensor) (ell p : Base), ‖ell‖ ≤ K → ‖p‖ ≤ r →
        (∀ i, ‖metricConnectionAt (h p,fderiv ℝ h p) i‖ ≤ B) →
        ∀ v : Base, (L/2)*(v.1^2+v.2^2) ≤
          coordinateMetricHessian h (convexQuadraticPhase ell L) p v v := by
  let L := 16*(B+1)*(K+1)
  let r := (16*(B+1))⁻¹
  have hBp : 0 < 16*(B+1) := by positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : 0 < r := inv_pos.mpr hBp
  have hLr : L*r = K+1 := by
    dsimp [L,r]
    field_simp [hBp.ne']
  have hsmall : 4*B*(K+L*r) ≤ L/2 := by
    rw [hLr]
    dsimp [L]
    nlinarith
  refine ⟨L,r,hL,hr,fun h ell p hell hp hGamma v => ?_⟩
  have hb := convexQuadraticPhase_hessian_lower hL.le hB hell hp hGamma v
  nlinarith [mul_le_mul_of_nonneg_right hsmall (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2))]
theorem compact_uniform_convex_quadratic_phases {J : Set MetricFirstJet}
    (hJ : IsCompact J) (hdet : ∀ j ∈ J, metricJetDet j ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ (h : Base → PhaseMean.Tensor) (ell p : Base), ‖ell‖ ≤ K → ‖p‖ ≤ r →
        (h p,fderiv ℝ h p) ∈ J → ∀ v : Base,
        (L/2)*(v.1^2+v.2^2) ≤
          coordinateMetricHessian h (convexQuadraticPhase ell L) p v v := by
  obtain ⟨B,hB,hbound⟩ := compact_metricConnection_bound hJ hdet
  obtain ⟨L,r,hL,hr,hphase⟩ := exists_uniform_convex_quadratic_phases hB hK
  exact ⟨L,r,hL,hr,fun h ell p hell hp hj v => hphase h ell p hell hp (hbound _ hj) v⟩
theorem finite_uniform_convex_phase_charts {J : Set MetricFirstJet}
    (hJ : IsCompact J) (hdet : ∀ j ∈ J, metricJetDet j ≠ 0)
    (ell : Fin 3 → Base) (hell : ∀ i, ell i ≠ 0) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ (h : Base → PhaseMean.Tensor) (p : Base), ‖p‖ ≤ r →
        (h p,fderiv ℝ h p) ∈ J → ∀ i,
          (∀ v : Base, v ≠ 0 →
            0 < coordinateMetricHessian h (convexQuadraticPhase (ell i) L) p v v) ∧
          ∃ e : OpenPartialHomeomorph Base Base, p ∈ e.source ∧
            (∀ x, (e x).1 = convexQuadraticPhase (ell i) L x) ∧
            ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨L,r,hL,hr,hphase⟩ := compact_uniform_convex_quadratic_phases hJ hdet (norm_nonneg ell)
  let a := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 => ‖ell i‖)
  have ha : 0 < a := (Finset.lt_inf'_iff _).mpr
    (fun i _ => norm_pos_iff.mpr (hell i))
  let r' := min r (a/(2*L))
  have hr' : 0 < r' := lt_min hr (div_pos ha (mul_pos (by norm_num) hL))
  refine ⟨L,r',hL,hr',fun h p hp hj i => ?_⟩
  have hp' : ‖p‖ ≤ r := hp.trans (min_le_left _ _)
  have ha_i : a ≤ ‖ell i‖ := Finset.inf'_le _ (Finset.mem_univ i)
  have hregular : L*‖p‖ < ‖ell i‖ := by
    have hsmall : L*‖p‖ ≤ a/2 := by
      calc
        _ ≤ L*(a/(2*L)) := mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _ = a/2 := by field_simp [hL.ne']
    linarith
  refine ⟨?_,convexQuadraticPhase_chart hL.le hregular⟩
  intro v hv
  have hq0 : v.1^2+v.2^2 ≠ 0 := by
    intro hz
    have ⟨hv1,hv2⟩ : v.1 = 0 ∧ v.2 = 0 := ⟨by nlinarith, by nlinarith⟩
    exact hv (Prod.ext hv1 hv2)
  have hq : 0 < v.1^2+v.2^2 := lt_of_le_of_ne
    (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2)) (Ne.symm hq0)
  exact (mul_pos (half_pos hL) hq).trans_le
    (hphase h (ell i) p (norm_le_pi_norm ell i) hp' hj v)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Function Filter
open scoped Topology
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def circularRadiusSquared (c p : Base) : ℝ := (p.1-c.1)^2 + (p.2-c.2)^2
public def circularFlatBump (c : Base) (r : ℝ) (p : Base) : ℝ :=
  expNegInvGlue (r^2 - circularRadiusSquared c p)
lemma circularRadiusSquared_smooth (c : Base) :
    ContDiff ℝ ∞ (circularRadiusSquared c) := by
  unfold circularRadiusSquared
  fun_prop
lemma circularFlatBump_joint_smooth :
    ContDiff ℝ ∞ (fun z : (Base × ℝ) × Base => circularFlatBump z.1.1 z.1.2 z.2) := by
  apply expNegInvGlue.contDiff.comp
  unfold circularRadiusSquared
  fun_prop
lemma circularFlatBump_smooth (c : Base) (r : ℝ) :
    ContDiff ℝ ∞ (circularFlatBump c r) := by
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (circularRadiusSquared_smooth c))
lemma circularFlatBump_nonneg (c : Base) (r : ℝ) (p : Base) :
    0 ≤ circularFlatBump c r p := expNegInvGlue.nonneg _
lemma circularFlatBump_zero_iff (c : Base) (r : ℝ) (p : Base) :
    circularFlatBump c r p = 0 ↔ r^2 ≤ circularRadiusSquared c p := by
  simp only [circularFlatBump, expNegInvGlue.zero_iff_nonpos, sub_nonpos]
lemma circularFlatBump_pos_iff (c : Base) (r : ℝ) (p : Base) :
    0 < circularFlatBump c r p ↔ circularRadiusSquared c p < r^2 := by
  constructor
  · intro hp
    apply lt_of_not_ge
    intro hge
    exact (ne_of_gt hp) ((circularFlatBump_zero_iff c r p).mpr hge)
  · intro hp
    exact expNegInvGlue.pos_of_pos (sub_pos.mpr hp)
lemma circularFlatBump_support (c : Base) (r : ℝ) :
    support (circularFlatBump c r) = {p | circularRadiusSquared c p < r^2} := by
  ext p
  change ¬ circularFlatBump c r p = 0 ↔ circularRadiusSquared c p < r^2
  rw [circularFlatBump_zero_iff,not_le]
lemma circularRadiusSquared_le_norm {c p : Base} {r : ℝ}
    (hp : circularRadiusSquared c p ≤ r^2) : ‖p-c‖ ≤ |r| := by
  have h₁ : |p.1-c.1| ≤ |r| := by
    apply sq_le_sq.mp
    unfold circularRadiusSquared at hp
    nlinarith [sq_nonneg (p.2-c.2)]
  have h₂ : |p.2-c.2| ≤ |r| := by
    apply sq_le_sq.mp
    unfold circularRadiusSquared at hp
    nlinarith [sq_nonneg (p.1-c.1)]
  simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
    using And.intro h₁ h₂
lemma circularFlatBump_hasCompactSupport (c : Base) (r : ℝ) :
    HasCompactSupport (circularFlatBump c r) := by
  apply (isCompact_closedBall c |r|).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro p hp
    rw [circularFlatBump_support] at hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact circularRadiusSquared_le_norm hp.le
  · exact Metric.isClosed_closedBall
lemma circularRadiusSquared_derivative (c p v : Base) :
    coordDeriv v (circularRadiusSquared c) p =
      2*((p.1-c.1)*v.1 + (p.2-c.2)*v.2) := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p) |>.sub_const c.1
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p) |>.sub_const c.2
  have hd := (h₁.pow 2).add (h₂.pow 2)
  have he : circularRadiusSquared c =
      ((fun x : Base => ((ContinuousLinearMap.fst ℝ ℝ ℝ) x-c.1)^2) +
        fun x : Base => ((ContinuousLinearMap.snd ℝ ℝ ℝ) x-c.2)^2) := rfl
  change (fderiv ℝ (circularRadiusSquared c) p) v = _
  rw [he,hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', two_smul, smul_eq_mul]
  ring
lemma circularRadiusSquared_boundary_regular (c : Base) {r : ℝ} (hr : 0 < r)
    {p : Base} (hp : circularRadiusSquared c p = r^2) :
    phaseDerivative (circularRadiusSquared c) p ≠ 0 := by
  intro hz
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  change coordDeriv dx (circularRadiusSquared c) p = 0 at hx
  change coordDeriv dy (circularRadiusSquared c) p = 0 at hy
  rw [circularRadiusSquared_derivative] at hx hy
  simp only [dx, dy] at hx hy
  unfold circularRadiusSquared at hp
  nlinarith [sq_pos_of_pos hr]
lemma circularFlatBump_spatial_derivative (q : Base × ℝ) (p : Base) :
    fderiv ℝ (circularFlatBump q.1 q.2) p =
      (fderiv ℝ (fun z : (Base × ℝ) × Base => circularFlatBump z.1.1 z.1.2 z.2) (q,p)).comp
        (ContinuousLinearMap.inr ℝ (Base × ℝ) Base) := by
  have hi : HasFDerivAt (fun x : Base => (q,x))
      (ContinuousLinearMap.inr ℝ (Base × ℝ) Base) p := by
    exact (hasFDerivAt_const q p).prodMk (hasFDerivAt_id p)
  exact (circularFlatBump_joint_smooth.differentiable (by simp) (q,p) |>.hasFDerivAt.comp p hi).fderiv
lemma circularFlatBump_spatial_derivative_continuous :
    Continuous (fun z : (Base × ℝ) × Base => fderiv ℝ (circularFlatBump z.1.1 z.1.2) z.2) := by
  have hc := (circularFlatBump_joint_smooth.continuous_fderiv (by simp)).clm_comp
    (continuous_const : Continuous (fun _ : (Base × ℝ) × Base =>
      ContinuousLinearMap.inr ℝ (Base × ℝ) Base))
  simpa only [circularFlatBump_spatial_derivative] using hc
private lemma compact_parameter_nearby {E : Type*} [NormedAddCommGroup E]
    (f : (Base × ℝ) × Base → E) (hf : Continuous f)
    {K : Set Base} (hK : IsCompact K) (q : Base × ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ q' : Base × ℝ, ‖q'-q‖ < delta → ∀ p ∈ K,
      ‖f (q',p)-f (q,p)‖ < eps := by
  have hc : Continuous (fun z : (Base × ℝ) × Base => ‖f z-f (q,z.2)‖) :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm
  have hev : ∀ᶠ q' in 𝓝 q, ∀ p ∈ K, ‖f (q',p)-f (q,p)‖ < eps := by
    apply hK.eventually_forall_of_forall_eventually
    intro p _
    have he : ‖f (q,p)-f (q,p)‖ < eps := by simpa only [sub_self,norm_zero] using heps
    exact (hc.continuousAt (x := (q,p))).eventually (gt_mem_nhds he)
  obtain ⟨delta,hdelta,hnear⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨delta,hdelta,fun q' hq' => hnear (by simpa only [dist_eq_norm] using hq')⟩
theorem circularFlatBump_compact_C1 {K : Set Base} (hK : IsCompact K)
    (q : Base × ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ q' : Base × ℝ, ‖q'-q‖ < delta → ∀ p ∈ K,
      |circularFlatBump q'.1 q'.2 p - circularFlatBump q.1 q.2 p| < eps ∧
      ‖fderiv ℝ (circularFlatBump q'.1 q'.2) p -
        fderiv ℝ (circularFlatBump q.1 q.2) p‖ < eps := by
  let f : (Base × ℝ) × Base → ℝ × (Base →L[ℝ] ℝ) := fun z =>
    (circularFlatBump z.1.1 z.1.2 z.2, fderiv ℝ (circularFlatBump z.1.1 z.1.2) z.2)
  have hf : Continuous f :=
    circularFlatBump_joint_smooth.continuous.prodMk circularFlatBump_spatial_derivative_continuous
  obtain ⟨delta,hdelta,hnear⟩ := compact_parameter_nearby f hf hK q heps
  refine ⟨delta,hdelta,fun q' hq' p hp => ?_⟩
  have hh := hnear q' hq' p hp
  constructor
  · exact (norm_fst_le (f (q',p)-f (q,p))).trans_lt hh
  · exact (norm_snd_le (f (q',p)-f (q,p))).trans_lt hh
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def circularCoordinateRegion (p : M) (r : ℝ) : Set SmallModes.Base :=
  {x | circularRadiusSquared (coordinateChart p p) x ≤ r^2}
public def circularCoordinateDisk (p : M) (r : ℝ) : Set M :=
  (coordinateChart p).source ∩
    (coordinateChart p) ⁻¹' {x | circularRadiusSquared (coordinateChart p p) x < r^2}
public def circularDiskClosure (p : M) (r : ℝ) : Set M :=
  (coordinateChart p).symm '' circularCoordinateRegion p r
public def circularManifoldBump (p : M) (r : ℝ) : M → ℝ :=
  (coordinateChart p).source.indicator
    (fun x => circularFlatBump (coordinateChart p p) r (coordinateChart p x))
lemma circularCoordinateRegion_compact (p : M) (r : ℝ) :
    IsCompact (circularCoordinateRegion p r) := by
  apply (isCompact_closedBall (coordinateChart p p) |r|).of_isClosed_subset
    (isClosed_le (circularRadiusSquared_smooth _).continuous continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact circularRadiusSquared_le_norm hx
lemma circularManifoldBump_nonneg (p x : M) (r : ℝ) :
    0 ≤ circularManifoldBump p r x := by
  classical
  by_cases hx : x ∈ (coordinateChart p).source
  · rw [circularManifoldBump,indicator_of_mem hx]
    exact circularFlatBump_nonneg _ _ _
  · rw [circularManifoldBump,indicator_of_notMem hx]
lemma circularManifoldBump_pos_iff (p x : M) (r : ℝ) :
    0 < circularManifoldBump p r x ↔ x ∈ circularCoordinateDisk p r := by
  classical
  by_cases hx : x ∈ (coordinateChart p).source
  · simp only [circularManifoldBump,indicator_of_mem hx,circularCoordinateDisk,
      mem_inter_iff,hx,true_and,mem_preimage,Set.mem_ofPred_eq,circularFlatBump_pos_iff]
  · simp only [circularManifoldBump,indicator_of_notMem hx,circularCoordinateDisk,
      mem_inter_iff,hx,false_and,lt_self_iff_false]
variable [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma circularCoordinateDisk_open (p : M) (r : ℝ) :
    IsOpen (circularCoordinateDisk p r) := by
  exact (coordinateChart p).continuousOn.isOpen_inter_preimage
    (coordinateChart p).open_source
    (isOpen_lt (circularRadiusSquared_smooth _).continuous continuous_const)
omit [IsManifold planeModel ∞ M] in
lemma mem_circularCoordinateDisk (p : M) {r : ℝ} (hr : 0 < r) :
    p ∈ circularCoordinateDisk p r := by
  refine ⟨?_,?_⟩
  · rw [coordinateChart_source]
    exact mem_chart_source Plane p
  · change circularRadiusSquared (coordinateChart p p) (coordinateChart p p) < r^2
    simpa only [circularRadiusSquared,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] using
      sq_pos_of_pos hr
variable [T2Space M]
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularDiskClosure_compact (p : M) (r : ℝ)
    (hregion : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    IsCompact (circularDiskClosure p r) :=
  (circularCoordinateRegion_compact p r).image_of_continuousOn
    ((coordinateChart p).continuousOn_symm.mono hregion)
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularDiskClosure_source (p : M) (r : ℝ)
    (hregion : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    circularDiskClosure p r ⊆ (coordinateChart p).source := by
  rintro x ⟨y,hy,rfl⟩
  exact (coordinateChart p).map_target (hregion hy)
lemma circularManifoldBump_smooth_support (p : M) (r : ℝ)
    (hregion : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (circularManifoldBump p r) ∧
      tsupport (circularManifoldBump p r) ⊆ circularDiskClosure p r := by
  apply contMDiff_indicator_of_support (coordinateChart p).open_source
    (circularDiskClosure_compact p r hregion).isClosed
    (circularDiskClosure_source p r hregion)
    ((circularFlatBump_smooth _ r).contMDiff.comp_contMDiffOn (coordinateChart_smoothOn p))
  intro x hx hnot
  apply (circularFlatBump_zero_iff _ r _).mpr
  by_contra hlt
  apply hnot
  refine ⟨coordinateChart p x,?_,(coordinateChart p).left_inv hx⟩
  exact (not_le.mp hlt).le
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma exists_circularCoordinateDisk_subordinate (p : M) {V : Set M}
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ r : ℝ, 0 < r ∧
      circularCoordinateRegion p r ⊆ (coordinateChart p).target ∧
      circularDiskClosure p r ⊆ V := by
  let e := coordinateChart p
  have hpS : p ∈ e.source := by rw [coordinateChart_source]; exact mem_chart_source Plane p
  have hU : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have hc : e p ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source hpS,by simpa only [mem_preimage,e.left_inv hpS] using hpV⟩
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp hU (e p) hc
  have hsmall : ∀ x ∈ circularCoordinateRegion p (eps/2),
      x ∈ e.target ∩ e.symm ⁻¹' V := by
    intro x hx
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    have hb := circularRadiusSquared_le_norm hx
    rw [abs_of_pos (half_pos heps)] at hb
    exact hb.trans_lt (by linarith)
  refine ⟨eps/2,half_pos heps,fun x hx => (hsmall x hx).1,?_⟩
  rintro x ⟨y,hy,rfl⟩
  exact (hsmall y hy).2
variable [CompactSpace M]
theorem exists_finite_circular_cutoffs (V : M → Set M)
    (hV : ∀ p, IsOpen (V p)) (hpV : ∀ p, p ∈ V p) :
    ∃ (t : Finset M) (r : t → ℝ),
      (∀ i : t, 0 < r i) ∧
      (∀ i : t, circularCoordinateRegion (i : M) (r i) ⊆ (coordinateChart (i : M)).target) ∧
      (∀ i : t, circularDiskClosure (i : M) (r i) ⊆ V i) ∧
      (∀ x : M, ∃ i : t, x ∈ circularCoordinateDisk (i : M) (r i)) ∧
      (∀ i : t, ContMDiff planeModel 𝓘(ℝ) ∞ (circularManifoldBump (i : M) (r i))) ∧
      (∀ i : t, tsupport (circularManifoldBump (i : M) (r i)) ⊆ V i) := by
  classical
  choose r hr ht hv using fun p => exists_circularCoordinateDisk_subordinate p (hV p) (hpV p)
  have hc : (univ : Set M) ⊆ ⋃ p, circularCoordinateDisk p (r p) := by
    intro p _
    exact mem_iUnion.mpr ⟨p,mem_circularCoordinateDisk p (hr p)⟩
  obtain ⟨t,hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun p => circularCoordinateDisk p (r p))
    (fun p => circularCoordinateDisk_open p (r p)) hc
  refine ⟨t,fun i => r i,fun i => hr i,fun i => ht i,fun i => hv i,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨⟨i,hi⟩,hxi⟩
  · intro i
    exact (circularManifoldBump_smooth_support (i : M) (r i) (ht i)).1
  · intro i
    exact (circularManifoldBump_smooth_support (i : M) (r i) (ht i)).2.trans (hv i)
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
theorem normalize_finite_positive_cutoffs {ι : Type*} [Fintype ι]
    (f : ι → M → ℝ) (hf : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (f i))
    (hnon : ∀ i x, 0 ≤ f i x) (hcover : ∀ x, ∃ i, 0 < f i x) :
    ∃ w : ι → M → ℝ,
      (∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (w i)) ∧
      (∀ i x, 0 ≤ w i x) ∧ (∀ i x, 0 < w i x ↔ 0 < f i x) ∧
      (∀ i, tsupport (w i) = tsupport (f i)) ∧
      ∀ x, ∑ i, (w i x)^2 = 1 := by
  classical
  let sigma : M → ℝ := fun x => ∑ i, (f i x)^2
  have hpos (x : M) : 0 < sigma x := by
    obtain ⟨i,hi⟩ := hcover x
    exact (sq_pos_of_pos hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (f j x)) (Finset.mem_univ i))
  have hsigma : ContMDiff planeModel 𝓘(ℝ) ∞ sigma :=
    contMDiff_finsetSum (fun i _ => (hf i).pow 2)
  have hsqrt : ContMDiff planeModel 𝓘(ℝ) ∞ (fun x => Real.sqrt (sigma x)) := by
    intro x
    exact (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hsigma x)
  let w : ι → M → ℝ := fun i x => f i x / Real.sqrt (sigma x)
  have hwpos (i : ι) (x : M) : 0 < w i x ↔ 0 < f i x :=
    div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (hpos x))
  refine ⟨w,fun i => (hf i).div₀ hsqrt (fun x => (Real.sqrt_pos.mpr (hpos x)).ne'),
    fun i x => div_nonneg (hnon i x) (Real.sqrt_nonneg _),hwpos,?_,?_⟩
  · intro i
    change closure (Function.support (w i)) = closure (Function.support (f i))
    congr 1
    ext x
    change w i x ≠ 0 ↔ f i x ≠ 0
    change f i x / Real.sqrt (sigma x) ≠ 0 ↔ f i x ≠ 0
    rw [div_ne_zero_iff]
    exact and_iff_left (Real.sqrt_pos.mpr (hpos x)).ne'
  · intro x
    calc
      ∑ i, (w i x)^2 = (∑ i, (f i x)^2) / (Real.sqrt (sigma x))^2 := by
        simp only [w,div_pow,Finset.sum_div]
      _ = sigma x / sigma x := by rw [Real.sq_sqrt (hpos x).le]
      _ = 1 := div_self (hpos x).ne'
theorem exists_circular_smoothingAtlas (V : M → Set M)
    (hV : ∀ p, IsOpen (V p)) (hpV : ∀ p, p ∈ V p) :
    ∃ (A : SmoothingAtlas M) (r : A.centers → ℝ),
      (∀ i : A.centers, 0 < r i) ∧
      (∀ i : A.centers, circularCoordinateRegion (i : M) (r i) ⊆ (coordinateChart (i : M)).target) ∧
      (∀ i : A.centers, circularDiskClosure (i : M) (r i) ⊆ V i) ∧
      (∀ i x, 0 ≤ A.weight i x) ∧
      (∀ i x, 0 < A.weight i x ↔ x ∈ circularCoordinateDisk (i : M) (r i)) ∧
      (∀ i, tsupport (A.weight i) ⊆ V i) ∧
      ∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1) := by
  classical
  obtain ⟨t,r,hr,hregion,hinside,hcover,hsmooth,hsupport⟩ :=
    exists_finite_circular_cutoffs V hV hpV
  let f : t → M → ℝ := fun i => circularManifoldBump (i : M) (r i)
  obtain ⟨w,hw,hwnon,hwpos,hwsupport,hpart⟩ := normalize_finite_positive_cutoffs f hsmooth
    (fun i x => circularManifoldBump_nonneg (i : M) x (r i)) (fun x => by
      obtain ⟨i,hi⟩ := hcover x
      exact ⟨i,(circularManifoldBump_pos_iff (i : M) x (r i)).mpr hi⟩)
  have hwchart (i : t) : tsupport (w i) ⊆ (chart (i : M)).source := by
    rw [hwsupport i]
    intro x hx
    have hxC := (circularManifoldBump_smooth_support (i : M) (r i) (hregion i)).2 hx
    have hxS := circularDiskClosure_source (i : M) (r i) (hregion i) hxC
    simpa only [coordinateChart_source,chart_source] using hxS
  have hwV (i : t) : tsupport (w i) ⊆ V i := by
    rw [hwsupport i]
    exact hsupport i
  have hout : ∀ i : t, ∃ chi : M → ℝ,
      ContMDiff planeModel 𝓘(ℝ) ∞ chi ∧
      tsupport chi ⊆ (chart (i : M)).source ∧
      ∀ x ∈ tsupport (w i), chi =ᶠ[𝓝 x] (fun _ => 1) := by
    intro i
    have hc : IsCompact (tsupport (w i)) := (isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩ := hc.exists_isOpen_closure_subset
      ((chart (i : M)).open_source.mem_nhdsSet.mpr (hwchart i))
    obtain ⟨O,hO,hKO,hOc⟩ := hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨chi,hchi,_,hchis,hchione⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (I := planeModel) (n := (⊤ : ℕ∞))
        hB isClosed_closure hOc
    refine ⟨chi,hchi,?_,?_⟩
    · change closure (Function.support chi) ⊆ _
      rw [hchis]
      exact hBc
    · intro x hx
      filter_upwards [hO.mem_nhds (hKO hx)] with y hy
      exact (hchione y).mp (subset_closure hy)
  choose chi hchi hchis hchione using hout
  let A : SmoothingAtlas M :=
    ⟨t,w,chi,hw,hwchart,hchi,hchis,fun i x hx => (hchione i x hx).eq_of_nhds,hpart⟩
  refine ⟨A,r,hr,hregion,hinside,hwnon,?_,hwV,hchione⟩
  intro i x
  exact (hwpos i x).trans (circularManifoldBump_pos_iff (i : M) x (r i))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularCoordinateRegion_mono (p : M) {r R : ℝ} (h : r^2 ≤ R^2) :
    circularCoordinateRegion p r ⊆ circularCoordinateRegion p R := by
  intro x hx
  exact hx.trans h
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularDiskClosure_mono (p : M) {r R : ℝ} (h : r^2 ≤ R^2) :
    circularDiskClosure p r ⊆ circularDiskClosure p R :=
  image_mono (circularCoordinateRegion_mono p h)
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularManifoldBump_zero_off_larger_disk (p : M) {r R : ℝ} (hr : r^2 ≤ R^2)
    {x : M} (hx : x ∉ circularDiskClosure p R) : circularManifoldBump p r x = 0 := by
  classical
  by_cases hs : x ∈ (coordinateChart p).source
  · rw [circularManifoldBump,indicator_of_mem hs]
    apply (circularFlatBump_zero_iff _ _ _).mpr
    by_contra hn
    apply hx
    exact ⟨coordinateChart p x, (not_le.mp hn).le.trans hr,
      (coordinateChart p).left_inv hs⟩
  · simp only [circularManifoldBump,indicator_of_notMem hs]
omit [IsManifold planeModel ∞ M] in
lemma circularManifoldBump_joint_continuousAt (p : M) {R r : ℝ}
    (hregion : circularCoordinateRegion p R ⊆ (coordinateChart p).target)
    (hr : |r| < R) (x : M) :
    ContinuousAt (fun z : ℝ × M => circularManifoldBump p z.1 z.2) (r,x) := by
  classical
  by_cases hs : x ∈ (coordinateChart p).source
  · have hc := ((coordinateChart p).continuousOn.continuousAt
      ((coordinateChart p).open_source.mem_nhds hs)).comp (x := (r,x))
        continuous_snd.continuousAt
    have hg : ContinuousAt (fun z : ℝ × M =>
        ((coordinateChart p p,z.1),coordinateChart p z.2)) (r,x) :=
      (continuousAt_const.prodMk continuous_fst.continuousAt).prodMk hc
    have hf := circularFlatBump_joint_smooth.continuous.continuousAt.comp (x := (r,x)) hg
    apply hf.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      ((coordinateChart p).open_source.mem_nhds hs)] with z hz
    exact indicator_of_mem hz _
  · have hK := circularDiskClosure_compact p R hregion
    have hx : x ∉ circularDiskClosure p R := fun hx =>
      hs (circularDiskClosure_source p R hregion hx)
    have hrad : r^2 < R^2 := by
      have hR : 0 < R := (abs_nonneg r).trans_lt hr
      nlinarith [sq_abs r, abs_nonneg r]
    have hn : ∀ᶠ z : ℝ × M in 𝓝 (r,x), z.1^2 < R^2 :=
      ((continuous_fst.pow 2).continuousAt).eventually (gt_mem_nhds hrad)
    have hk : ∀ᶠ z : ℝ × M in 𝓝 (r,x), z.2 ∉ circularDiskClosure p R :=
      (show ContinuousAt (Prod.snd : ℝ × M → M) (r,x) from continuous_snd.continuousAt).eventually
        (hK.isClosed.isOpen_compl.mem_nhds hx)
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ × M => (0 : ℝ)) (r,x)).congr_of_eventuallyEq
    filter_upwards [hn,hk] with z hz hzK
    exact circularManifoldBump_zero_off_larger_disk p hz.le hzK
variable [CompactSpace M]
theorem circularManifoldBump_uniform_perturbation (p : M) {R r : ℝ}
    (hregion : circularCoordinateRegion p R ⊆ (coordinateChart p).target)
    (hr : |r| < R) {eps : ℝ} (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ r' : ℝ, |r'-r| < delta →
      |r'| < R ∧ ContMDiff planeModel 𝓘(ℝ) ∞ (circularManifoldBump p r') ∧
      tsupport (circularManifoldBump p r') ⊆ circularDiskClosure p R ∧
      ∀ x : M, |circularManifoldBump p r' x-circularManifoldBump p r x| < eps := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  have hsq : r^2 ≤ R^2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hreg := (circularCoordinateRegion_mono p hsq).trans hregion
  have hb := (circularManifoldBump_smooth_support p r hreg).1.continuous
  have hv : ∀ᶠ r' in 𝓝 r, ∀ x : M,
      |circularManifoldBump p r' x-circularManifoldBump p r x| < eps := by
    have hv' : ∀ᶠ r' in 𝓝 r, ∀ x ∈ (univ : Set M),
        |circularManifoldBump p r' x-circularManifoldBump p r x| < eps := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hc := ((circularManifoldBump_joint_continuousAt p hregion hr x).sub
        (hb.comp continuous_snd).continuousAt).abs
      have hzero : |circularManifoldBump p r x-circularManifoldBump p r x| < eps := by
        simpa only [sub_self,abs_zero] using heps
      exact hc.eventually (gt_mem_nhds hzero)
    exact hv'.mono (fun r' hh x => hh x (mem_univ x))
  have hrad : ∀ᶠ r' in 𝓝 r, |r'| < R :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds hr)
  obtain ⟨delta,hdelta,hnear⟩ := Metric.eventually_nhds_iff.mp (hrad.and hv)
  refine ⟨delta,hdelta,fun r' hr' => ?_⟩
  have hh := hnear (y := r') (by simpa only [Real.dist_eq] using hr')
  have hsq' : r'^2 ≤ R^2 := by nlinarith [sq_abs r',abs_nonneg r',hh.1]
  have hreg' := (circularCoordinateRegion_mono p hsq').trans hregion
  have hs := circularManifoldBump_smooth_support p r' hreg'
  exact ⟨hh.1,hs.1,hs.2.trans (circularDiskClosure_mono p hsq'),hh.2⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularManifoldBump_mono_sq (p x : M) {r R : ℝ} (h : r^2 ≤ R^2) :
    circularManifoldBump p r x ≤ circularManifoldBump p R x := by
  classical
  by_cases hx : x ∈ (coordinateChart p).source
  · simp only [circularManifoldBump,indicator_of_mem hx,circularFlatBump]
    exact expNegInvGlue.monotone (sub_le_sub_right h _)
  · simp only [circularManifoldBump,indicator_of_notMem hx,le_refl]
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularDiskClosure_subset_disk (p : M) {r R : ℝ} (h : r^2 < R^2)
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    circularDiskClosure p r ⊆ circularCoordinateDisk p R := by
  rintro x ⟨y,hy,rfl⟩
  refine ⟨(coordinateChart p).map_target (hreg hy),?_⟩
  change circularRadiusSquared (coordinateChart p p)
    (coordinateChart p ((coordinateChart p).symm y)) < R^2
  rw [(coordinateChart p).right_inv (hreg hy)]
  exact hy.trans_lt h
public def shrinkingCircularWeight (p : M) (w : M → ℝ) (r0 r : ℝ) (x : M) : ℝ :=
  w x * (circularManifoldBump p r x / circularManifoldBump p r0 x)
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma shrinkingCircularWeight_nonneg_le (p : M) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) {r0 r : ℝ} (hr : r^2 ≤ r0^2) (x : M) :
    0 ≤ shrinkingCircularWeight p w r0 r x ∧ shrinkingCircularWeight p w r0 r x ≤ w x := by
  have hb := circularManifoldBump_mono_sq p x hr
  have hn := circularManifoldBump_nonneg p x r
  have hd := circularManifoldBump_nonneg p x r0
  refine ⟨mul_nonneg (hw x) (div_nonneg hn hd),?_⟩
  by_cases hp : 0 < circularManifoldBump p r0 x
  · exact mul_le_of_le_one_right (hw x) ((div_le_one hp).mpr hb)
  · have hz : circularManifoldBump p r0 x = 0 := le_antisymm (not_lt.mp hp) hd
    simpa only [shrinkingCircularWeight,hz,div_zero,mul_zero] using hw x
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma shrinkingCircularWeight_reference (p : M) (w : M → ℝ) (r0 : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hpos : ∀ x, 0 < w x ↔ x ∈ circularCoordinateDisk p r0) :
    shrinkingCircularWeight p w r0 r0 = w := by
  funext x
  by_cases hb : circularManifoldBump p r0 x = 0
  · have hz : w x = 0 := le_antisymm (le_of_not_gt (fun hp =>
      ((circularManifoldBump_pos_iff p x r0).mpr ((hpos x).mp hp)).ne' hb)) (hw x)
    simp only [shrinkingCircularWeight,hz,zero_mul]
  · simp only [shrinkingCircularWeight,div_self hb,mul_one]
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma shrinkingCircularWeight_pos_iff (p : M) (w : M → ℝ)
    (_hw : ∀ x, 0 ≤ w x) {r0 r : ℝ} (hr : r^2 ≤ r0^2)
    (hpos : ∀ x, 0 < w x ↔ x ∈ circularCoordinateDisk p r0) (x : M) :
    0 < shrinkingCircularWeight p w r0 r x ↔ x ∈ circularCoordinateDisk p r := by
  constructor
  · intro h
    apply (circularManifoldBump_pos_iff p x r).mp
    apply lt_of_le_of_ne (circularManifoldBump_nonneg p x r)
    intro hb
    have hz : shrinkingCircularWeight p w r0 r x = 0 := by
      simp only [shrinkingCircularWeight,← hb,zero_div,mul_zero]
    exact h.ne' hz
  · intro hx
    have hb := (circularManifoldBump_pos_iff p x r).mpr hx
    have hb0 := hb.trans_le (circularManifoldBump_mono_sq p x hr)
    have hw0 := (hpos x).mpr ((circularManifoldBump_pos_iff p x r0).mp hb0)
    exact mul_pos hw0 (div_pos hb hb0)
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma shrinkingCircularWeight_support (p : M) (w : M → ℝ) (r0 r : ℝ) :
    tsupport (shrinkingCircularWeight p w r0 r) ⊆ tsupport (circularManifoldBump p r) := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support,not_not] at hx ⊢
  simp only [shrinkingCircularWeight,hx,zero_div,mul_zero]
theorem shrinkingCircularWeight_smooth (p : M) (w : M → ℝ)
    (hw : ContMDiff planeModel 𝓘(ℝ) ∞ w) {r0 r : ℝ}
    (hreg0 : circularCoordinateRegion p r0 ⊆ (coordinateChart p).target)
    (hr : r^2 < r0^2) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (shrinkingCircularWeight p w r0 r) ∧
      tsupport (shrinkingCircularWeight p w r0 r) ⊆ circularDiskClosure p r := by
  have hreg := (circularCoordinateRegion_mono p hr.le).trans hreg0
  have hb := circularManifoldBump_smooth_support p r hreg
  have hb0 := circularManifoldBump_smooth_support p r0 hreg0
  have hs := (shrinkingCircularWeight_support p w r0 r).trans hb.2
  refine ⟨?_,hs⟩
  apply contMDiff_of_tsupport
  intro x hx
  have hd := (circularDiskClosure_subset_disk p hr hreg) (hs hx)
  have hp := (circularManifoldBump_pos_iff p x r0).mpr hd
  exact (hw x).mul ((hb.1 x).div₀ (hb0.1 x) hp.ne')
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularManifoldBump_joint_continuousAt_of_source (p : M) (r : ℝ) {x : M}
    (hx : x ∈ (coordinateChart p).source) :
    ContinuousAt (fun z : ℝ × M => circularManifoldBump p z.1 z.2) (r,x) := by
  classical
  have hc := ((coordinateChart p).continuousOn.continuousAt
    ((coordinateChart p).open_source.mem_nhds hx)).comp (x := (r,x))
      continuous_snd.continuousAt
  have hg : ContinuousAt (fun z : ℝ × M =>
      ((coordinateChart p p,z.1),coordinateChart p z.2)) (r,x) :=
    (continuousAt_const.prodMk continuous_fst.continuousAt).prodMk hc
  have hf := circularFlatBump_joint_smooth.continuous.continuousAt.comp (x := (r,x)) hg
  apply hf.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    ((coordinateChart p).open_source.mem_nhds hx)] with z hz
  exact indicator_of_mem hz _
public def shrinkingRadius (r0 r : ℝ) : ℝ := max 0 (min r0 r)
lemma shrinkingRadius_bounds {r0 : ℝ} (hr0 : 0 ≤ r0) (r : ℝ) :
    0 ≤ shrinkingRadius r0 r ∧ shrinkingRadius r0 r ≤ r0 := by
  exact ⟨le_max_left _ _,max_le hr0 (min_le_left _ _)⟩
lemma shrinkingRadius_of_mem {r0 r : ℝ} (hr : 0 ≤ r) (hr0 : r ≤ r0) :
    shrinkingRadius r0 r = r := by
  simp only [shrinkingRadius,min_eq_right hr0,max_eq_right hr]
lemma shrinkingRadius_continuous (r0 : ℝ) : Continuous (shrinkingRadius r0) :=
  continuous_const.max (continuous_const.min continuous_id)
theorem shrinkingCircularWeight_joint_continuousAt_reference (p : M) (w : M → ℝ)
    (hw : ContMDiff planeModel 𝓘(ℝ) ∞ w) (hnon : ∀ x, 0 ≤ w x) {r0 : ℝ}
    (hr0 : 0 < r0)
    (hreg0 : circularCoordinateRegion p r0 ⊆ (coordinateChart p).target)
    (hpos : ∀ x, 0 < w x ↔ x ∈ circularCoordinateDisk p r0) (x : M) :
    ContinuousAt (fun z : ℝ × M =>
      shrinkingCircularWeight p w r0 (shrinkingRadius r0 z.1) z.2) (r0,x) := by
  have hclip := shrinkingRadius_of_mem hr0.le (le_refl r0)
  have href := congrFun (shrinkingCircularWeight_reference p w r0 hnon hpos) x
  have hb := (circularManifoldBump_smooth_support p r0 hreg0).1.continuous
  by_cases hp : 0 < circularManifoldBump p r0 x
  · have hx := ((circularManifoldBump_pos_iff p x r0).mp hp).1
    have hc : ContinuousAt (fun z : ℝ × M => (shrinkingRadius r0 z.1,z.2)) (r0,x) :=
      (((shrinkingRadius_continuous r0).comp continuous_fst).prodMk continuous_snd).continuousAt
    have ho : ContinuousAt (fun z : ℝ × M => circularManifoldBump p z.1 z.2)
        (shrinkingRadius r0 r0,x) := by
      rw [hclip]
      exact circularManifoldBump_joint_continuousAt_of_source p r0 hx
    have hn := ho.comp (x := (r0,x)) hc
    exact (hw.continuous.comp continuous_snd).continuousAt.mul
      (hn.div (hb.comp continuous_snd).continuousAt hp.ne')
  · have hz : w x = 0 := le_antisymm (le_of_not_gt (fun hwx => hp
      ((circularManifoldBump_pos_iff p x r0).mpr ((hpos x).mp hwx)))) (hnon x)
    have hu : Tendsto (fun z : ℝ × M => w z.2) (𝓝 (r0,x)) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℝ × M => w z.2) (r0,x) :=
        (hw.continuous.comp continuous_snd).continuousAt
      change Tendsto (fun z : ℝ × M => w z.2) (𝓝 (r0,x)) (𝓝 (w x)) at hc
      rw [hz] at hc
      exact hc
    have hs : Tendsto (fun z : ℝ × M =>
        shrinkingCircularWeight p w r0 (shrinkingRadius r0 z.1) z.2)
        (𝓝 (r0,x)) (𝓝 0) := by
      apply tendsto_const_nhds.squeeze hu
      · intro z
        have hc := shrinkingRadius_bounds hr0.le z.1
        exact (shrinkingCircularWeight_nonneg_le p w hnon
          (show (shrinkingRadius r0 z.1)^2 ≤ r0^2 by nlinarith) z.2).1
      · intro z
        have hc := shrinkingRadius_bounds hr0.le z.1
        exact (shrinkingCircularWeight_nonneg_le p w hnon
          (show (shrinkingRadius r0 z.1)^2 ≤ r0^2 by nlinarith) z.2).2
    simpa only [ContinuousAt,hclip,href,hz] using hs
variable [CompactSpace M]
theorem shrinkingCircularWeight_uniform_perturbation (p : M) (w : M → ℝ)
    (hw : ContMDiff planeModel 𝓘(ℝ) ∞ w) (hnon : ∀ x, 0 ≤ w x) {r0 : ℝ}
    (hr0 : 0 < r0)
    (hreg0 : circularCoordinateRegion p r0 ⊆ (coordinateChart p).target)
    (hpos : ∀ x, 0 < w x ↔ x ∈ circularCoordinateDisk p r0)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ r0 / 2 ∧ ∀ r : ℝ,
      r0-delta < r → r < r0 →
      ContMDiff planeModel 𝓘(ℝ) ∞ (shrinkingCircularWeight p w r0 r) ∧
      (∀ x, 0 < shrinkingCircularWeight p w r0 r x ↔ x ∈ circularCoordinateDisk p r) ∧
      tsupport (shrinkingCircularWeight p w r0 r) ⊆ circularDiskClosure p r ∧
      ∀ x, |shrinkingCircularWeight p w r0 r x-w x| < eps := by
  have hv : ∀ᶠ r in 𝓝 r0, ∀ x : M,
      |shrinkingCircularWeight p w r0 (shrinkingRadius r0 r) x-w x| < eps := by
    have hv' : ∀ᶠ r in 𝓝 r0, ∀ x ∈ (univ : Set M),
        |shrinkingCircularWeight p w r0 (shrinkingRadius r0 r) x-w x| < eps := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hc := ((shrinkingCircularWeight_joint_continuousAt_reference
        p w hw hnon hr0 hreg0 hpos x).sub
        (hw.continuous.comp continuous_snd).continuousAt).abs
      have hz : |shrinkingCircularWeight p w r0 (shrinkingRadius r0 r0) x-w x| < eps := by
        rw [shrinkingRadius_of_mem hr0.le le_rfl,
          shrinkingCircularWeight_reference p w r0 hnon hpos,sub_self,abs_zero]
        exact heps
      exact hc.eventually (gt_mem_nhds hz)
    exact hv'.mono (fun r hh x => hh x (mem_univ x))
  obtain ⟨d,hd,hnear⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨min d (r0/2),lt_min hd (half_pos hr0),min_le_right _ _,?_⟩
  intro r hr hrmax
  have hrpos : 0 < r := by have := min_le_right d (r0/2); linarith
  have hs : r^2 < r0^2 := by nlinarith
  have hsm := shrinkingCircularWeight_smooth p w hw hreg0 hs
  refine ⟨hsm.1,shrinkingCircularWeight_pos_iff p w hnon hs.le hpos,hsm.2,?_⟩
  have habs : |r-r0| < d := by
    rw [abs_of_neg (sub_neg.mpr hrmax)]
    have := min_le_left d (r0/2)
    linarith
  simpa only [shrinkingRadius_of_mem hrpos.le hrmax.le] using
    hnear (y := r) (by simpa only [Real.dist_eq] using habs)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
variable {ι : Type*} [Fintype ι]
theorem independent_shrinking_weights (p : ι → M) (w : ι → M → ℝ) (r0 : ι → ℝ)
    (hw : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (w i))
    (hnon : ∀ i x, 0 ≤ w i x) (hr0 : ∀ i, 0 < r0 i)
    (hreg : ∀ i, circularCoordinateRegion (p i) (r0 i) ⊆ (coordinateChart (p i)).target)
    (hpos : ∀ i x, 0 < w i x ↔ x ∈ circularCoordinateDisk (p i) (r0 i))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ (∀ i, delta ≤ r0 i / 2) ∧ ∀ r : ι → ℝ,
      (∀ i, r0 i-delta < r i ∧ r i < r0 i) →
      (∀ i, 0 < r i) ∧
      (∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (shrinkingCircularWeight (p i) (w i) (r0 i) (r i))) ∧
      (∀ i x, 0 < shrinkingCircularWeight (p i) (w i) (r0 i) (r i) x ↔
        x ∈ circularCoordinateDisk (p i) (r i)) ∧
      (∀ i, tsupport (shrinkingCircularWeight (p i) (w i) (r0 i) (r i)) ⊆
        circularDiskClosure (p i) (r i)) ∧
      (∀ i x, |shrinkingCircularWeight (p i) (w i) (r0 i) (r i) x-w i x| < eps) := by
  classical
  choose d hd hdR hnear using fun i => shrinkingCircularWeight_uniform_perturbation
    (p i) (w i) (hw i) (hnon i) (hr0 i) (hreg i) (hpos i) heps
  obtain ⟨delta,hdelta,_,hsmall⟩ := finite_positive_threshold d hd
  refine ⟨delta,hdelta,(fun i => (hsmall i).trans (hdR i)),?_⟩
  intro r hr
  have hri (i : ι) : r0 i-d i < r i := by
    have := hsmall i
    linarith [(hr i).1]
  have hres (i : ι) := hnear i (r i) (hri i) (hr i).2
  refine ⟨?_,fun i => (hres i).1,fun i => (hres i).2.1,
    fun i => (hres i).2.2.1,fun i => (hres i).2.2.2⟩
  intro i
  linarith [hdR i,hr0 i,hri i]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem exists_shrinkingWeight_multiplier (p : M) (w : M → ℝ)
    (hw : ContMDiff planeModel 𝓘(ℝ) ∞ w) {r0 R : ℝ}
    (hreg0 : circularCoordinateRegion p r0 ⊆ (coordinateChart p).target)
    (hR : R^2 < r0^2) :
    ∃ a : M → ℝ, ContMDiff planeModel 𝓘(ℝ) ∞ a ∧
      tsupport a ⊆ circularCoordinateDisk p r0 ∧
      ∀ r : ℝ, r^2 ≤ R^2 → shrinkingCircularWeight p w r0 r =
        fun x => a x * circularManifoldBump p r x := by
  have hreg := (circularCoordinateRegion_mono p hR.le).trans hreg0
  have hK := circularDiskClosure_compact p R hreg
  have hKO := circularDiskClosure_subset_disk p hR hreg
  obtain ⟨B,hB,hKB,hBc⟩ := hK.exists_isOpen_closure_subset
    ((circularCoordinateDisk_open p r0).mem_nhdsSet.mpr hKO)
  obtain ⟨chi,hchi,_,hsupp,hchiK⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := planeModel) (n := (⊤ : ℕ∞))
      hB hK.isClosed hKB
  let a : M → ℝ := fun x => chi x * (w x / circularManifoldBump p r0 x)
  have haS : tsupport a ⊆ circularCoordinateDisk p r0 := by
    apply Subset.trans (b := tsupport chi)
    · apply closure_mono
      intro x hx hzero
      exact hx (by simp only [a,hzero,zero_mul])
    · change closure (Function.support chi) ⊆ _
      rw [hsupp]
      exact hBc
  have ha : ContMDiff planeModel 𝓘(ℝ) ∞ a := by
    apply contMDiff_of_tsupport
    intro x hx
    have hp := (circularManifoldBump_pos_iff p x r0).mpr (haS hx)
    exact (hchi x).mul ((hw x).div₀
      ((circularManifoldBump_smooth_support p r0 hreg0).1 x) hp.ne')
  refine ⟨a,ha,haS,?_⟩
  intro r hr
  funext x
  by_cases hz : circularManifoldBump p r x = 0
  · simp only [shrinkingCircularWeight,hz,zero_div,mul_zero]
  · have hreg' := (circularCoordinateRegion_mono p hr).trans hreg
    have hx := (circularManifoldBump_smooth_support p r hreg').2 (subset_tsupport _ hz)
    have hchi1 := (hchiK x).mp (circularDiskClosure_mono p hr hx)
    simp only [a,hchi1,one_mul,shrinkingCircularWeight]
    ring
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.CollarVelocity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma compact_open_thickening {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter isOpen_ball).mem_nhdsSet.mpr (subset_inter hKU hr))
  refine ⟨V, hV, hKV, ?_, fun x hx => (hVU hx).1⟩
  exact (isCompact_closedBall (0 : E) r).of_isClosed_subset isClosed_closure
    (fun x hx => ball_subset_closedBall (hVU hx).2)
theorem compact_cutoff {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ U ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨V, hV, hKV, hVc, hVU⟩ := compact_open_thickening hK hU hKU
  have hχex : ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ range χ ⊆ Icc 0 1 ∧
      Function.support χ = V ∧ ∀ x, χ x = 1 ↔ x ∈ K := by
    obtain ⟨f₀, hf₀s, hf₀, hf₀r⟩ := hV.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    obtain ⟨g₀, hg₀s, hg₀, hg₀r⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    have hpos : ∀ x, f₀ x + g₀ x ≠ 0 := fun x hx => by
      have hf0 : f₀ x = 0 := by linarith [(hf₀r ⟨x, rfl⟩).1, (hg₀r ⟨x, rfl⟩).1]
      have hg0 : g₀ x = 0 := by linarith [(hf₀r ⟨x, rfl⟩).1, (hg₀r ⟨x, rfl⟩).1]
      have hnv : x ∉ V := by rw [← hf₀s]; exact not_not.mpr hf0
      have hnk : x ∉ Kᶜ := by rw [← hg₀s]; exact not_not.mpr hg0
      exact hnv (hKV (not_not.mp hnk))
    refine ⟨fun x => f₀ x / (f₀ x + g₀ x), hf₀.div (hf₀.add hg₀) hpos, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      have ha : 0 < f₀ x + g₀ x := lt_of_le_of_ne (add_nonneg (hf₀r ⟨x, rfl⟩).1 (hg₀r ⟨x, rfl⟩).1) (Ne.symm (hpos x))
      exact ⟨div_nonneg (hf₀r ⟨x, rfl⟩).1 ha.le, (div_le_one ha).mpr (le_add_of_nonneg_right (hg₀r ⟨x, rfl⟩).1)⟩
    · ext x
      simp only [Function.mem_support, ne_eq, div_eq_zero_iff, hpos x, or_false]
      exact (hf₀s ▸ Iff.rfl : x ∈ Function.support f₀ ↔ x ∈ V)
    · intro x
      constructor
      · intro h1
        have hfg : f₀ x = f₀ x + g₀ x := (div_eq_one_iff_eq (hpos x)).mp h1
        have hg0 : g₀ x = 0 := by linarith
        have hnk : x ∉ Kᶜ := by rw [← hg₀s]; exact not_not.mpr hg0
        exact not_not.mp hnk
      · intro hx
        have hg0 : g₀ x = 0 := by by_contra h; exact (hg₀s ▸ h : x ∈ Kᶜ) hx
        simp only [hg0, add_zero]
        exact div_self (by simpa [hg0] using hpos x)
  obtain ⟨χ, hχ, hχr, hχs, hχone⟩ := hχex
  have hs : tsupport χ = closure V := by
    change closure (Function.support χ) = closure V
    rw [hχs]
  refine ⟨χ, hχ, ?_, fun x => hχr (mem_range_self x), ?_, ?_⟩
  · change IsCompact (tsupport χ)
    rw [hs]
    exact hVc
  · rw [hs]
    exact hVU
  · exact fun x hx => (hχone x).mpr hx
theorem nested_compact_cutoffs {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ∃ φ χ : E → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ χ ∧
        HasCompactSupport φ ∧ HasCompactSupport χ ∧
        (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        tsupport χ ⊆ U ∧ tsupport φ ⊆ U ∧
        (∀ x ∈ W, φ x = 1) ∧ (∀ x ∈ tsupport φ, χ x = 1) := by
  obtain ⟨V, hV, hKV, hVc, hVU⟩ := compact_open_thickening hK hU hKU
  obtain ⟨W, hW, hKW, hWc, hWV⟩ := compact_open_thickening hK hV hKV
  obtain ⟨φ, hφ, hφc, hφr, hφs, hφone⟩ := compact_cutoff hWc hV hWV
  obtain ⟨χ, hχ, hχc, hχr, hχs, hχone⟩ := compact_cutoff hVc hU hVU
  refine ⟨W, hW, hKW, ?_, φ, χ, hφ, hχ, hφc, hχc, hφr, hχr, hχs,
    hφs.trans (subset_closure.trans hVU), ?_, ?_⟩
  · exact subset_closure.trans (hWV.trans (subset_closure.trans hVU))
  · exact fun x hx => hφone x (subset_closure hx)
  · exact fun x hx => hχone x (subset_closure (hφs hx))
omit [FiniteDimensional ℝ E] in
lemma supported_local_mul {χ f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiffOn ℝ ∞ f U) (hs : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have hn : x ∉ tsupport χ := fun h => hx (hs h)
    have hz := notMem_tsupport_iff_eventuallyEq.mp hn
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    exact (congrArg (fun t : ℝ => t * f y) hy).trans (zero_mul _)
omit [FiniteDimensional ℝ E] in
lemma supported_local_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : E → ℝ} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiffOn ℝ ∞ f U) (hs : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hn : x ∉ tsupport χ := fun h => hx (hs h)
    have hz := notMem_tsupport_iff_eventuallyEq.mp hn
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    exact (congrArg (fun t : ℝ => t • f y) hy).trans (zero_smul ℝ _)
theorem compact_smooth_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f W := by
  obtain ⟨W, hW, hKW, hWU, φ, χ, hφ, _, _, _, _, _, _, hφs, hφone, _⟩ :=
    nested_compact_cutoffs hK hU hKU
  exact ⟨W, hW, hKW, hWU, fun x => φ x • f x,
    supported_local_smul hU hφ hf hφs, fun x hx => by simp only [hφone x hx, one_smul]⟩
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def localize (p : M) (ψ : M → ℝ) (f : M → V) : Base → V :=
  (chart p).target.indicator (fun x => (ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x))
lemma localize_chart (p : M) (ψ : M → ℝ) (f : M → V) {x : M}
    (hx : x ∈ (chart p).source) :
    localize p ψ f (chart p x) = (ψ x) ^ 2 • f x := by
  rw [localize, indicator_of_mem ((chart p).map_source hx), (chart p).left_inv hx]
lemma localize_zero_off_image (p : M) (ψ : M → ℝ) (f : M → V) {x : Base}
    (hx : x ∉ (chart p) '' tsupport ψ) : localize p ψ f x = 0 := by
  by_cases ht : x ∈ (chart p).target
  · have hψ : ψ ((chart p).symm x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      exact hx ⟨(chart p).symm x, hp, (chart p).right_inv ht⟩
    simp only [localize, indicator_of_mem ht, hψ, zero_pow (by decide : 2 ≠ 0), zero_smul]
  · exact indicator_of_notMem ht _
variable [CompactSpace M]
lemma localize_tsupport (p : M) {ψ : M → ℝ} (hψ : tsupport ψ ⊆ (chart p).source)
    (f : M → V) : tsupport (localize p ψ f) ⊆ (chart p) '' tsupport ψ := by
  have hK : IsCompact ((chart p) '' tsupport ψ) :=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn ((chart p).continuousOn.mono hψ)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (localize_zero_off_image p ψ f hn)
lemma localize_compact (p : M) {ψ : M → ℝ} (hψ : tsupport ψ ⊆ (chart p).source)
    (f : M → V) : HasCompactSupport (localize p ψ f) :=
  ((isClosed_tsupport ψ).isCompact.image_of_continuousOn
    ((chart p).continuousOn.mono hψ)).of_isClosed_subset (isClosed_tsupport _) (localize_tsupport p hψ f)
lemma localize_tsupport_inter (p : M) {ψ : M → ℝ}
    (hψ : tsupport ψ ⊆ (chart p).source) (f : M → V) :
    tsupport (localize p ψ f) ⊆ (chart p) '' (tsupport ψ ∩ tsupport f) := by
  have hsub : tsupport ψ ∩ tsupport f ⊆ (chart p).source := fun _ hx => hψ hx.1
  have hK : IsCompact ((chart p) '' (tsupport ψ ∩ tsupport f)) :=
    ((isClosed_tsupport ψ).inter (isClosed_tsupport f)).isCompact.image_of_continuousOn
      ((chart p).continuousOn.mono hsub)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_cases ht : x ∈ (chart p).target
  · by_contra hn
    have heq : localize p ψ f x = 0 := by
      by_cases ha : ψ ((chart p).symm x) = 0
      · simp [localize, ht, ha]
      by_cases hb : f ((chart p).symm x) = 0
      · simp [localize, ht, hb]
      exact False.elim (hn ⟨(chart p).symm x,
        ⟨subset_tsupport ψ ha, subset_tsupport f hb⟩, (chart p).right_inv ht⟩)
    exact hx heq
  · exact False.elim (hx (indicator_of_notMem ht _))
variable [IsManifold planeModel ∞ M]
lemma localize_smooth (p : M) {ψ : M → ℝ} (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ)
    (hsupp : tsupport ψ ⊆ (chart p).source) {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ, V) ∞ f) : ContDiff ℝ ∞ (localize p ψ f) := by
  have hlocal : ContDiffOn ℝ ∞
      (fun x => (ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target := by
    exact (((hψ.comp_contMDiffOn (chart_symm_smooth p)).pow 2).smul
      (hf.comp_contMDiffOn (chart_symm_smooth p))).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (localize p ψ f)
  case neg => exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hxI := localize_tsupport p hsupp f hx
  obtain ⟨y, hy, hxy⟩ := hxI
  have hxT : x ∈ (chart p).target := hxy ▸ (chart p).map_source (hsupp hy)
  apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
  filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
  exact indicator_of_mem hz _
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def restore (p : M) (χ : M → ℝ) (h : Base → V) : M → V :=
  (chart p).source.indicator (fun x => χ x • h (chart p x))
lemma restore_smooth (p : M) {χ : M → ℝ}
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (chart p).source) {h : Base → V} (hh : ContDiff ℝ ∞ h) :
    ContMDiff planeModel 𝓘(ℝ, V) ∞ (restore p χ h) := by
  apply (contMDiff_indicator_of_support (chart p).open_source
    (isClosed_tsupport χ) hs
    (hχ.contMDiffOn.smul (hh.contMDiff.comp_contMDiffOn (chart_smooth p))) ?_).1
  intro x _ hx
  change χ x • h (chart p x) = 0
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
omit [IsManifold planeModel ∞ M] in
lemma restore_sub (p : M) (χ : M → ℝ) (h k : Base → V) :
    restore p χ (h - k) = restore p χ h - restore p χ k := by
  funext x
  by_cases hx : x ∈ (chart p).source <;>
    simp [restore, hx, smul_sub]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def smooth (r : ℕ) (s : ℝ) (f : M → V) : M → V :=
  ∑ i : A.centers, restore (i : M) (A.outer i) (finiteSmooth r s (localize (i : M) (A.weight i) f))
public def error (r : ℕ) (s : ℝ) (f : M → V) : M → V :=
  ∑ i : A.centers, restore (i : M) (A.outer i) (residual s r (localize (i : M) (A.weight i) f))
variable [CompactSpace M]
lemma smooth_smooth (r : ℕ) {s : ℝ} (hs : 0 < s) {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ, V) ∞ f) :
    ContMDiff planeModel 𝓘(ℝ, V) ∞ (A.smooth r s f) := by
  have heq : A.smooth r s f = fun x => ∑ i : A.centers,
      restore (i : M) (A.outer i) (finiteSmooth r s (localize (i : M) (A.weight i) f)) x := by
    funext x
    simp only [smooth, Finset.sum_apply]
  rw [heq]
  apply ContMDiff.sum
  intro i _
  exact restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    (finiteSmooth_smooth r hs (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf))
omit [CompactSpace M] in
lemma restore_localize (i : A.centers) (f : M → V) (x : M) :
    restore (i : M) (A.outer i) (localize (i : M) (A.weight i) f) x =
      (A.weight i x) ^ 2 • f x := by
  by_cases hx : x ∈ (chart (i : M)).source
  · rw [restore, indicator_of_mem hx, localize_chart _ _ _ hx]
    by_cases hzero : A.weight i x = 0
    · simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_smul, smul_zero]
    · rw [A.outer_one i x (subset_tsupport _ hzero), one_smul]
  · have hz : A.weight i x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (A.weight_support i h))
    simp only [restore, indicator_of_notMem hx, hz, zero_pow (by decide : 2 ≠ 0), zero_smul]
omit [CompactSpace M] in
lemma sum_restore_localize (f : M → V) :
    (∑ i : A.centers, restore (i : M) (A.outer i) (localize (i : M) (A.weight i) f)) = f := by
  funext x
  simp only [Finset.sum_apply, A.restore_localize]
  rw [← Finset.sum_smul, A.partition, one_smul]
omit [CompactSpace M] in
lemma sub_smooth_eq_error (r : ℕ) (s : ℝ) (f : M → V) :
    f - A.smooth r s f = A.error r s f := by
  conv_lhs => lhs; rw [← A.sum_restore_localize f]
  unfold smooth error
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← restore_sub, error_finiteSmooth]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma localize_smooth_on (p : M) {ψ : M → ℝ} (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ)
    (hsupp : tsupport ψ ⊆ (chart p).source) {f : M → V}
    (hf : ContMDiffOn planeModel 𝓘(ℝ, V) ∞ f (chart p).source) :
    ContDiff ℝ ∞ (localize p ψ f) := by
  have hfc := hf.comp (chart_symm_smooth p) (chart p).mapsTo_symm
  have hlocal : ContDiffOn ℝ ∞
      (fun x => (ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target :=
    (((hψ.comp_contMDiffOn (chart_symm_smooth p)).pow 2).smul hfc).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (localize p ψ f)
  case neg => exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  obtain ⟨y, hy, hxy⟩ := localize_tsupport p hsupp f hx
  have hxT : x ∈ (chart p).target := hxy ▸ (chart p).map_source (hsupp hy)
  apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
  filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
  exact indicator_of_mem hz _
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E planeModel]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
public def bundleComponent (i : A.centers) (u : ∀ x, E x) (x : M) : F :=
  (e i).continuousLinearMapAt ℝ x (u x)
public def bundleLocalize (i : A.centers) (u : ∀ x, E x) : Base → F :=
  localize (i : M) (A.weight i) (A.bundleComponent e i u)
public def bundleRestore (i : A.centers) (h : Base → F) (x : M) : E x :=
  A.outer i x • (e i).symmL ℝ x (h (chart (i : M) x))
public def bundleSmooth (r : ℕ) (s : ℝ) (u : ∀ x, E x) (x : M) : E x :=
  ∑ i : A.centers, A.bundleRestore e i (finiteSmooth r s (A.bundleLocalize e i u)) x
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
include hdomain
lemma bundleComponent_smooth_on (i : A.centers) {u : ∀ x, E x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (u x))) :
    ContMDiffOn planeModel 𝓘(ℝ, F) ∞ (A.bundleComponent e i u) (chart (i : M)).source := by
  have h := ((e i).contMDiffOn_section_iff (chart (i : M)).open_source (hdomain i)).mp
    hu.contMDiffOn
  apply h.congr
  intro x hx
  exact (e i).continuousLinearMapAt_apply_of_mem ℝ (hdomain i hx) (u x)
variable [CompactSpace M]
lemma bundleLocalize_smooth (i : A.centers) {u : ∀ x, E x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (u x))) :
    ContDiff ℝ ∞ (A.bundleLocalize e i u) :=
  localize_smooth_on (i : M) (A.weight_smooth i) (A.weight_support i)
    (A.bundleComponent_smooth_on e hdomain i hu)
omit [CompactSpace M] in
lemma bundleRestore_smooth (i : A.centers) {h : Base → F} (hh : ContDiff ℝ ∞ h) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (A.bundleRestore e i h x)) := by
  have hsec : ContMDiffOn planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x ((e i).symmL ℝ x (h (chart (i : M) x))))
      (chart (i : M)).source := by
    apply ((e i).contMDiffOn_section_iff (chart (i : M)).open_source (hdomain i)).mpr
    apply (hh.contMDiff.comp_contMDiffOn (chart_smooth (i : M))).congr
    intro x hx
    rw [← (e i).continuousLinearMapAt_apply_of_mem ℝ (hdomain i hx),
      (e i).continuousLinearMapAt_symmL (hdomain i hx)]
    rfl
  exact (A.outer_smooth i).contMDiffOn.smul_section_of_tsupport
    (chart (i : M)).open_source (A.outer_support i) hsec
theorem bundleSmooth_smooth (r : ℕ) {s : ℝ} (hs : 0 < s) {u : ∀ x, E x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (u x))) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (A.bundleSmooth e r s u x)) := by
  apply ContMDiff.sum_section
  intro i _
  exact A.bundleRestore_smooth e hdomain i
    (finiteSmooth_smooth r hs (A.bundleLocalize_smooth e hdomain i hu))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
lemma bundleRestore_sub (i : A.centers) (f g : Base → F) (x : M) :
    A.bundleRestore e i (f - g) x = A.bundleRestore e i f x - A.bundleRestore e i g x := by
  simp only [bundleRestore, Pi.sub_apply, map_sub, smul_sub]
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
include hdomain
lemma bundleRestore_localize (i : A.centers) (u : ∀ x, E x) (x : M) :
    A.bundleRestore e i (A.bundleLocalize e i u) x = (A.weight i x) ^ 2 • u x := by
  by_cases hx : x ∈ (chart (i : M)).source
  · rw [bundleRestore, bundleLocalize, localize_chart _ _ _ hx, bundleComponent, map_smul,
      (e i).symmL_continuousLinearMapAt (hdomain i hx)]
    by_cases hz : A.weight i x = 0
    · simp [hz]
    · rw [A.outer_one i x (subset_tsupport _ hz), one_smul]
  · have ho : A.outer i x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (A.outer_support i h))
    have hw : A.weight i x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (A.weight_support i h))
    simp only [bundleRestore, ho, hw, zero_smul, zero_pow (by decide : 2 ≠ 0)]
lemma bundle_sum_restore_localize (u : ∀ x, E x) (x : M) :
    (∑ i : A.centers, A.bundleRestore e i (A.bundleLocalize e i u) x) = u x := by
  simp_rw [A.bundleRestore_localize e hdomain]
  rw [← Finset.sum_smul, A.partition x, one_smul]
theorem bundle_smoothing_error (r : ℕ) (s : ℝ) (u : ∀ x, E x) (x : M) :
    u x - A.bundleSmooth e r s u x =
      ∑ i : A.centers, A.bundleRestore e i (residual s r (A.bundleLocalize e i u)) x := by
  rw [← A.bundle_sum_restore_localize e hdomain u x]
  unfold bundleSmooth
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← A.bundleRestore_sub, ← error_finiteSmooth]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma localize_add (p : M) (ψ : M → ℝ) (f g : M → V) :
    localize p ψ (f + g) = localize p ψ f + localize p ψ g := by
  funext x
  by_cases hx : x ∈ (chart p).target <;> simp [localize, hx, smul_add]
lemma localize_smul (p : M) (ψ : M → ℝ) (a : ℝ) (f : M → V) :
    localize p ψ (a • f) = a • localize p ψ f := by
  funext x
  by_cases hx : x ∈ (chart p).target <;> simp [localize, hx, smul_smul, mul_comm]
lemma restore_add (p : M) (χ : M → ℝ) (f g : Base → V) :
    restore p χ (f + g) = restore p χ f + restore p χ g := by
  funext x
  by_cases hx : x ∈ (chart p).source <;> simp [restore, hx, smul_add]
lemma restore_smul (p : M) (χ : M → ℝ) (a : ℝ) (f : Base → V) :
    restore p χ (a • f) = a • restore p χ f := by
  funext x
  by_cases hx : x ∈ (chart p).source <;> simp [restore, hx, smul_smul, mul_comm]
variable [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma smooth_smul (r : ℕ) (s a : ℝ) (f : M → V) :
    A.smooth r s (a • f) = a • A.smooth r s f := by
  unfold smooth
  simp_rw [localize_smul, finiteSmooth_smul, restore_smul]
  rw [Finset.smul_sum]
variable [CompactSpace M]
lemma smooth_add (r : ℕ) {s : ℝ} (hs : 0 < s) {f g : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ, V) ∞ f) (hg : ContMDiff planeModel 𝓘(ℝ, V) ∞ g) :
    A.smooth r s (f + g) = A.smooth r s f + A.smooth r s g := by
  unfold smooth
  simp_rw [localize_add]
  have heq (i : A.centers) := finiteSmooth_add r hs
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hg)
  simp_rw [heq, restore_add]
  rw [Finset.sum_add_distrib]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set WeightedEstimates
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem compact_localized_composition_bound {O K : Set Base}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    {T : Base → Base} (hT : ContDiffOn ℝ ∞ T O) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f →
      WeightedBound Set.univ s m C f →
      WeightedBound Set.univ s m (D * C) (fun x => χ x • f (T x)) := by
  obtain ⟨U, hU, hKU, hUO, hUc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  have hsub : U ⊆ O := subset_closure.trans hUO
  obtain ⟨A, hA, hbA⟩ := compact_coefficient_bound hO.uniqueDiffOn hUc hUO hχ.contDiffOn m
  obtain ⟨B, hB, hbB⟩ := compact_coefficient_bound hO.uniqueDiffOn hUc hUO hT m
  refine ⟨2 ^ m * A * ((m.factorial : ℝ) * B ^ m), by positivity, ?_⟩
  intro f s C hs hs1 hC hf hb
  have hTj : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ U,
      ‖iteratedFDerivWithin ℝ j T U x‖ ≤ B := by
    intro j _ hj x hx
    have ht : ContDiffAt ℝ (j : ℕ∞ω) T x :=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hsub hx))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h := hbB j hj x (subset_closure hx)
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
  have hχb : WeightedBound U s m A χ := by
    intro j hj x hx
    have ht : ContDiffAt ℝ (j : ℕ∞ω) χ x := (hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h := hbA j hj x (subset_closure hx)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1)).trans h
  have hc := hb.comp_coordinates hU.uniqueDiffOn uniqueDiffOn_univ hs hs1 hB hC
    (hT.mono hsub) hf.contDiffOn (fun _ _ => mem_univ _) hTj
  have hcomp : ContDiffOn ℝ ∞ (fun x => f (T x)) U :=
    hf.contDiffOn.comp (hT.mono hsub) (fun _ _ => mem_univ _)
  have hp := hχb.smul_real hU.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (by positivity) hχ.contDiffOn hcomp hc
  have hlocal : ContDiffOn ℝ ∞ (fun x => χ x • f (T x)) U := hχ.contDiffOn.smul hcomp
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx : x ∈ U
  · have ht : ContDiffAt ℝ (j : ℕ∞ω) (fun x => χ x • f (T x)) x :=
      (hlocal.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hU.mem_nhds hx)
    have h := hp j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx] at h
    convert h using 1
    ring
  · have hxK : x ∉ K := fun hk => hx (hKU hk)
    have hxχ : x ∉ tsupport χ := fun hx' => hxK (hχK hx')
    have heq : (fun y => χ y • f (T y)) =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy, zero_smul]
    have hd := (heq.iteratedFDeriv ℝ j).self_of_nhds
    rw [hd]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold WeightedEstimates
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def transition (p q : M) : OpenPartialHomeomorph Base Base := (chart p).symm.trans (chart q)
lemma transition_smooth (p q : M) :
    ContDiffOn ℝ ∞ (transition p q) (transition p q).source := by
  apply ContMDiffOn.contDiffOn
  exact (chart_smooth q).comp
    ((chart_symm_smooth p).mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def pairWeight (i j : A.centers) : Base → ℝ := localize (i : M) (A.weight i) (A.outer j)
public def pairSupport (i j : A.centers) : Set Base :=
  (chart (i : M)) '' (tsupport (A.weight i) ∩ tsupport (A.outer j))
variable [CompactSpace M]
lemma pairWeight_smooth (i j : A.centers) : ContDiff ℝ ∞ (A.pairWeight i j) :=
  localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) (A.outer_smooth j)
lemma pairWeight_support (i j : A.centers) : tsupport (A.pairWeight i j) ⊆ A.pairSupport i j :=
  localize_tsupport_inter (i : M) (A.weight_support i) (A.outer j)
lemma pairSupport_compact (i j : A.centers) : IsCompact (A.pairSupport i j) :=
  ((isClosed_tsupport (A.weight i)).inter (isClosed_tsupport (A.outer j))).isCompact.image_of_continuousOn
    ((chart (i : M)).continuousOn.mono (fun _ hx => A.weight_support i hx.1))
omit [CompactSpace M] in
lemma pairSupport_transition (i j : A.centers) :
    A.pairSupport i j ⊆ (transition (i : M) (j : M)).source := by
  rintro x ⟨p, ⟨hp, hq⟩, rfl⟩
  have hp' := A.weight_support i hp
  refine ⟨(chart (i : M)).map_source hp', ?_⟩
  change (chart (i : M)).symm (chart (i : M) p) ∈ (chart (j : M)).source
  rw [(chart (i : M)).left_inv hp']
  exact A.outer_support j hq
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [CompactSpace M] in
lemma localize_restore (i j : A.centers) (h : Base → V) :
    localize (i : M) (A.weight i) (restore (j : M) (A.outer j) h) =
      fun x => A.pairWeight i j x • h (transition (i : M) (j : M) x) := by
  funext x
  by_cases hi : x ∈ (chart (i : M)).target
  · by_cases hj : (chart (i : M)).symm x ∈ (chart (j : M)).source
    · simp only [localize, restore, pairWeight, indicator_of_mem hi, indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz : A.outer j ((chart (i : M)).symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hp => hj (A.outer_support j hp))
      simp only [localize, restore, pairWeight, indicator_of_mem hi, indicator_of_notMem hj,
        hz, smul_zero, zero_smul]
  · simp only [localize, pairWeight, indicator_of_notMem hi, zero_smul]
theorem pair_weighted_bound (i j : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ h → WeightedBound Set.univ s m C h →
      WeightedBound Set.univ s m (D * C)
        (localize (i : M) (A.weight i) (restore (j : M) (A.outer j) h)) := by
  obtain ⟨D, hD, hb⟩ := compact_localized_composition_bound (V := V)
    (transition (i : M) (j : M)).open_source (A.pairSupport_compact i j)
    (A.pairSupport_transition i j) (A.pairWeight_smooth i j) (A.pairWeight_support i j)
    (transition_smooth (i : M) (j : M)) m
  refine ⟨D, hD, ?_⟩
  intro h s C hs hs1 hC hh hbh
  rw [A.localize_restore]
  exact hb h s C hs hs1 hC hh hbh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set WeightedEstimates
open JetPolynomial (Base)
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
private lemma restricted_weighted_bound {U O : Set Base} (hU : IsOpen U)
    (hO : IsOpen O) (hUO : closure U ⊆ O) {f : Base → V}
    (hf : ContDiffOn ℝ ∞ f O) {m : ℕ} {A : ℝ}
    (hb : ∀ j ≤ m, ∀ x ∈ closure U, ‖iteratedFDerivWithin ℝ j f O x‖ ≤ A)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : WeightedBound U s m A f := by
  intro j hj x hx
  have ht : ContDiffAt ℝ (j : ℕ∞ω) f x :=
    (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hUO (subset_closure hx)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
  have h := hb j hj x (subset_closure hx)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht
    (hUO (subset_closure hx))] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1)).trans h
theorem compact_localized_clm_composition_bound {O K : Set Base}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    {L : Base → V →L[ℝ] W} (hL : ContDiffOn ℝ ∞ L O)
    {T : Base → Base} (hT : ContDiffOn ℝ ∞ T O) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f →
      WeightedBound Set.univ s m C f →
      WeightedBound Set.univ s m (D * C) (fun x => χ x • L x (f (T x))) := by
  obtain ⟨U, hU, hKU, hUO, hUc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  have hsub : U ⊆ O := subset_closure.trans hUO
  obtain ⟨A, hA, hbA⟩ := compact_coefficient_bound hO.uniqueDiffOn hUc hUO hχ.contDiffOn m
  obtain ⟨B, hB, hbB⟩ := compact_coefficient_bound hO.uniqueDiffOn hUc hUO hL m
  obtain ⟨E, hE, hbE⟩ := compact_coefficient_bound hO.uniqueDiffOn hUc hUO hT m
  refine ⟨2 ^ m * A * (2 ^ m * B * ((m.factorial : ℝ) * E ^ m)), by positivity, ?_⟩
  intro f s C hs hs1 hC hf hb
  have hTj : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ U,
      ‖iteratedFDerivWithin ℝ j T U x‖ ≤ E := by
    intro j _ hj x hx
    have ht : ContDiffAt ℝ (j : ℕ∞ω) T x :=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hsub hx))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h := hbE j hj x (subset_closure hx)
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
  have hχb := restricted_weighted_bound hU hO hUO hχ.contDiffOn hbA hs hs1
  have hLb := restricted_weighted_bound hU hO hUO hL hbB hs hs1
  have hc := hb.comp_coordinates hU.uniqueDiffOn uniqueDiffOn_univ hs hs1 hE hC
    (hT.mono hsub) hf.contDiffOn (fun _ _ => mem_univ _) hTj
  have hcomp : ContDiffOn ℝ ∞ (fun x => f (T x)) U :=
    hf.contDiffOn.comp (hT.mono hsub) (fun _ _ => mem_univ _)
  have hlc := hLb.clm_apply hU.uniqueDiffOn hs.le (zero_le_one.trans hB)
    (by positivity) (hL.mono hsub) hcomp hc
  have hlcs : ContDiffOn ℝ ∞ (fun x => L x (f (T x))) U :=
    (hL.mono hsub).clm_apply hcomp
  have hp := hχb.smul_real hU.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (by positivity) hχ.contDiffOn hlcs hlc
  have hlocal := hχ.contDiffOn.smul hlcs
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx : x ∈ U
  · have ht : ContDiffAt ℝ (j : ℕ∞ω) (fun x => χ x • L x (f (T x))) x :=
      (hlocal.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hU.mem_nhds hx)
    have h := hp j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx] at h
    convert h using 1
    ring
  · have hxχ : x ∉ tsupport χ := fun h => hx (hKU (hχK h))
    have heq : (fun y => χ y • L y (f (T y))) =ᶠ[𝓝 x] (fun _ => (0 : W)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy, zero_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E planeModel]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
public def bundleTransition (i j : A.centers) (x : Base) : F →L[ℝ] F :=
  (e j).coordChangeL ℝ (e i) ((chart (i : M)).symm x)
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
include hdomain
lemma bundleTransition_smooth (i j : A.centers) :
    ContDiffOn ℝ ∞ (A.bundleTransition e i j) (transition (i : M) (j : M)).source := by
  apply ContMDiffOn.contDiffOn
  apply (contMDiffOn_coordChangeL (e j) (e i)).comp
    ((chart_symm_smooth (i : M)).mono (fun _ hx => hx.1))
  intro x hx
  exact ⟨hdomain j hx.2, hdomain i ((chart (i : M)).map_target hx.1)⟩
omit [ContMDiffVectorBundle ∞ F E planeModel] in
lemma bundleLocalize_restore (i j : A.centers) (h : Base → F) :
    A.bundleLocalize e i (A.bundleRestore e j h) =
      fun x => A.pairWeight i j x • A.bundleTransition e i j x
        (h (transition (i : M) (j : M) x)) := by
  funext x
  by_cases hi : x ∈ (chart (i : M)).target
  · by_cases hj : (chart (i : M)).symm x ∈ (chart (j : M)).source
    · have hbi := hdomain i ((chart (i : M)).map_target hi)
      have hbj := hdomain j hj
      simp only [bundleLocalize, bundleComponent, localize, indicator_of_mem hi,
        bundleRestore, map_smul, pairWeight, bundleTransition]
      rw [(e i).continuousLinearMapAt_apply_of_mem ℝ hbi,
        (e j).symmL_apply (R := ℝ) hbj, ← (e j).coordChangeL_apply (R := ℝ) (e i) ⟨hbj, hbi⟩, smul_smul]
      rfl
    · have hz : A.outer j ((chart (i : M)).symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hp => hj (A.outer_support j hp))
      simp only [bundleLocalize, bundleComponent, localize, indicator_of_mem hi,
        bundleRestore, hz, zero_smul, map_zero, smul_zero, pairWeight]
  · simp only [bundleLocalize, localize, pairWeight, indicator_of_notMem hi, zero_smul]
variable [CompactSpace M]
theorem bundle_pair_weighted_bound (i j : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : Base → F) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ h → WeightedBound Set.univ s m C h →
      WeightedBound Set.univ s m (D * C)
        (A.bundleLocalize e i (A.bundleRestore e j h)) := by
  obtain ⟨D, hD, hb⟩ := compact_localized_clm_composition_bound
    (transition (i : M) (j : M)).open_source (A.pairSupport_compact i j)
    (A.pairSupport_transition i j) (A.pairWeight_smooth i j) (A.pairWeight_support i j)
    (A.bundleTransition_smooth e hdomain i j) (transition_smooth (i : M) (j : M)) m
  refine ⟨D, hD, ?_⟩
  intro h s C hs hs1 hC hh hbh
  rw [A.bundleLocalize_restore e hdomain]
  exact hb h s C hs hs1 hC hh hbh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
public def BundleWeightedBound (s : ℝ) (m : ℕ) (C : ℝ) (u : ∀ x, E x) : Prop :=
  ∀ i : A.centers, WeightedBound univ s m C (A.bundleLocalize e i u)
lemma bundleLocalize_sum {ι : Type*} (b : Finset ι) (i : A.centers) (u : ι → ∀ x, E x) :
    A.bundleLocalize e i (fun x => ∑ k ∈ b, u k x) =
      fun x => ∑ k ∈ b, A.bundleLocalize e i (u k) x := by
  funext x
  by_cases hx : x ∈ (chart (i : M)).target <;>
    simp [bundleLocalize, localize, bundleComponent, hx, Finset.smul_sum]
variable [ContMDiffVectorBundle ∞ F E planeModel] [CompactSpace M]
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
include hdomain
theorem bundle_restoration_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : A.centers → Base → F) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → (∀ i, ContDiff ℝ ∞ (h i)) →
      (∀ i, WeightedBound univ s m C (h i)) →
      A.BundleWeightedBound e s m (D * C)
        (fun x => ∑ i : A.centers, A.bundleRestore e i (h i) x) := by
  classical
  choose D hD hbound using fun i j : A.centers => A.bundle_pair_weighted_bound e hdomain i j m
  refine ⟨∑ i : A.centers, ∑ j : A.centers, D i j,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD i j)), ?_⟩
  intro h s C hs hs1 hC hh hb i
  have hf (j : A.centers) : ContDiff ℝ ∞
      (A.bundleLocalize e i (A.bundleRestore e j (h j))) :=
    A.bundleLocalize_smooth e hdomain i (A.bundleRestore_smooth e hdomain j (hh j))
  have hsum := WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ : Finset A.centers) (fun j => D i j * C)
    (fun j => A.bundleLocalize e i (A.bundleRestore e j (h j)))
    (fun j _ => (hf j).contDiffOn)
    (fun j _ => hbound i j (h j) s C hs hs1 hC (hh j) (hb j))
  rw [A.bundleLocalize_sum]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg (fun j _ => hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory WeightedEstimates
open JetPolynomial (Base)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem finiteSmooth_weighted_bounded (n m : ℕ) {s t C : ℝ}
    (hs : 0 < s) (ht : 0 < t) {f : Base → E}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hb : WeightedBound Set.univ t m C f) :
    WeightedBound Set.univ t m ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ n) * C)
      (finiteSmooth n s f) := by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  have h := finiteSmooth_bounded n j hs hf hfc (C := C / t ^ j)
    (fun y => by simpa only [iteratedFDerivWithin_univ] using hb.deriv_le ht hj (Set.mem_univ y)) x
  calc
    _ ≤ t ^ j * ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ n) * (C / t ^ j)) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)
    _ = _ := by field_simp
public def weightedGainConstant (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), gainConstant n j
lemma weightedGainConstant_nonneg (n m : ℕ) : 0 ≤ weightedGainConstant n m :=
  Finset.sum_nonneg (fun j _ => gainConstant_nonneg n j)
theorem finiteSmooth_weighted_gain (n m : ℕ) {s C : ℝ} (hs : 0 < s)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hb : ∀ x, ‖f x‖ ≤ C) :
    WeightedBound Set.univ s m (weightedGainConstant n m * C) (finiteSmooth n s f) := by
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hb 0)
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  have h := finiteSmooth_gain n j hs hf hb x
  have hsum : gainConstant n j ≤ weightedGainConstant n m :=
    Finset.single_le_sum (fun i _ => gainConstant_nonneg n i) (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ s ^ j * ((s ^ j)⁻¹ * gainConstant n j * C) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hs.le _)
    _ = gainConstant n j * C := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hC
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory WeightedEstimates
open JetPolynomial (Base)
public def tailConstant (r : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (r + 1), approximationConstant r j) +
    (1 + ∫ y, ‖kernel 0 y‖) ^ r
lemma approximationConstant_le_tail {r j : ℕ} (hj : j ≤ r) :
    approximationConstant r j ≤ tailConstant r := by
  have h : approximationConstant r j ≤
      ∑ i ∈ Finset.range (r + 1), approximationConstant r i :=
    Finset.single_le_sum (fun i _ => approximationConstant_nonneg r i)
      (Finset.mem_range.mpr (by omega))
  exact h.trans (le_add_of_nonneg_right (pow_nonneg
    (add_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _)) r))
lemma residualConstant_le_tail (r : ℕ) :
    (1 + ∫ y, ‖kernel 0 y‖) ^ r ≤ tailConstant r :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => approximationConstant_nonneg r i)
lemma tailConstant_nonneg (r : ℕ) : 0 ≤ tailConstant r :=
  (approximationConstant_nonneg r 0).trans (approximationConstant_le_tail (Nat.zero_le r))
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem weighted_smoothing_tail (r m : ℕ) {s t τ B C : ℝ}
    (hτ : 0 < τ) (hτs : τ ≤ s) (hst : s ≤ t)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hBr : WeightedBound Set.univ t r B f)
    (hCm : WeightedBound Set.univ t m C f) :
    WeightedBound Set.univ τ m
      (tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r))
      (f - finiteSmooth r s f) := by
  have hs : 0 < s := hτ.trans_le hτs
  have ht : 0 < t := hs.trans_le hst
  have hτt : τ ≤ t := hτs.trans hst
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hBr.norm_le (Set.mem_univ 0))
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hCm.norm_le (Set.mem_univ 0))
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hjr : j ≤ r
  · have hbr : ∀ y, ‖iteratedFDeriv ℝ r f y‖ ≤ B / t ^ r := fun y => by
      simpa only [iteratedFDerivWithin_univ] using hBr.deriv_le ht le_rfl (Set.mem_univ y)
    have h := finiteSmooth_approximation r 0 j hjr hs hf hfc
      (fun y => by rw [Nat.zero_add]; exact hbr y) x
    rw [Nat.zero_add] at h
    have hp : τ ^ j * s ^ (r - j) ≤ s ^ r := by
      calc
        _ ≤ s ^ j * s ^ (r - j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le hτs j) (pow_nonneg hs.le _)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjr]
    calc
      _ ≤ τ ^ j * (approximationConstant r j * s ^ (r - j) * (B / t ^ r)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _ = (approximationConstant r j * B / t ^ r) * (τ ^ j * s ^ (r - j)) := by ring
      _ ≤ (approximationConstant r j * B / t ^ r) * s ^ r :=
        mul_le_mul_of_nonneg_left hp (div_nonneg
          (mul_nonneg (approximationConstant_nonneg _ _) hB) (pow_nonneg ht.le _))
      _ = approximationConstant r j * (B * (s / t) ^ r) := by rw [div_pow]; ring
      _ ≤ tailConstant r * (B * (s / t) ^ r) :=
        mul_le_mul_of_nonneg_right (approximationConstant_le_tail hjr)
          (mul_nonneg hB (pow_nonneg (div_nonneg hs.le ht.le) _))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hC (pow_nonneg (div_nonneg hτ.le ht.le) _)))
        (tailConstant_nonneg r)
  · have hrj : r ≤ j := by omega
    have hbc : ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ C / t ^ j := fun y => by
      simpa only [iteratedFDerivWithin_univ] using hCm.deriv_le ht hj (Set.mem_univ y)
    have h := iterated_residual_bounded hs r j hf hfc hbc x
    rw [error_finiteSmooth]
    have hp : (τ / t) ^ j ≤ (τ / t) ^ r :=
      pow_le_pow_of_le_one (div_nonneg hτ.le ht.le) ((div_le_one ht).mpr hτt) hrj
    calc
      _ ≤ τ ^ j * ((1 + ∫ y, ‖kernel 0 y‖) ^ r * (C / t ^ j)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _ = (1 + ∫ y, ‖kernel 0 y‖) ^ r * C * (τ / t) ^ j := by rw [div_pow]; ring
      _ ≤ (1 + ∫ y, ‖kernel 0 y‖) ^ r * C * (τ / t) ^ r :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg
          (pow_nonneg (add_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _)) _) hC)
      _ ≤ tailConstant r * (C * (τ / t) ^ r) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (residualConstant_le_tail r)
          (mul_nonneg hC (pow_nonneg (div_nonneg hτ.le ht.le) _))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hB (pow_nonneg (div_nonneg hs.le ht.le) _)))
        (tailConstant_nonneg r)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle MeasureTheory
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E planeModel]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
include hdomain
theorem bundle_smoothing_bounds (r m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ (u : ∀ x, E x) (s t C : ℝ), 0 < s → 0 < t → t ≤ 1 → 0 ≤ C →
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
          (fun x => TotalSpace.mk' F x (u x)) → A.BundleWeightedBound e t m C u →
        A.BundleWeightedBound e t m (D * (1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C)
          (A.bundleSmooth e r s u)) ∧
      (∀ (u : ∀ x, E x) (s t C : ℝ), 0 < s → s ≤ 1 → 0 ≤ C →
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
          (fun x => TotalSpace.mk' F x (u x)) → A.BundleWeightedBound e t 0 C u →
        A.BundleWeightedBound e s m (D * weightedGainConstant r m * C)
          (A.bundleSmooth e r s u)) := by
  obtain ⟨D, hD, hd⟩ := A.bundle_restoration_bound e hdomain m
  refine ⟨D, hD, ?_, ?_⟩
  · intro u s t C hs ht ht1 hC hu hb
    have hnon : 0 ≤ (1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C := by positivity
    have h := hd (fun i => finiteSmooth r s (A.bundleLocalize e i u)) t
      ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C) ht ht1 hnon
      (fun i => finiteSmooth_smooth r hs (A.bundleLocalize_smooth e hdomain i hu))
      (fun i => finiteSmooth_weighted_bounded r m hs ht
        (A.bundleLocalize_smooth e hdomain i hu)
        (localize_compact (i : M) (A.weight_support i) _) (hb i))
    rw [show A.bundleSmooth e r s u = (fun x => ∑ i : A.centers,
      A.bundleRestore e i (finiteSmooth r s (A.bundleLocalize e i u)) x) from rfl]
    simpa only [mul_assoc] using h
  · intro u s t C hs hs1 hC hu hb
    have h := hd (fun i => finiteSmooth r s (A.bundleLocalize e i u)) s
      (weightedGainConstant r m * C) hs hs1
      (mul_nonneg (weightedGainConstant_nonneg r m) hC)
      (fun i => finiteSmooth_smooth r hs (A.bundleLocalize_smooth e hdomain i hu))
      (fun i => finiteSmooth_weighted_gain r m hs
        (A.bundleLocalize_smooth e hdomain i hu) (fun x => (hb i).norm_le (mem_univ x)))
    rw [show A.bundleSmooth e r s u = (fun x => ∑ i : A.centers,
      A.bundleRestore e i (finiteSmooth r s (A.bundleLocalize e i u)) x) from rfl]
    simpa only [mul_assoc] using h
variable [CompleteSpace F]
theorem bundle_smoothing_tail (r m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : ∀ x, E x) (s t τ B C : ℝ),
      0 < τ → τ ≤ s → s ≤ t → t ≤ 1 → 0 ≤ B → 0 ≤ C →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
        (fun x => TotalSpace.mk' F x (u x)) →
      A.BundleWeightedBound e t r B u → A.BundleWeightedBound e t m C u →
      A.BundleWeightedBound e τ m
        (D * tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (fun x => u x - A.bundleSmooth e r s u x) := by
  obtain ⟨D, hD, hd⟩ := A.bundle_restoration_bound e hdomain m
  refine ⟨D, hD, ?_⟩
  intro u s t τ B C hτ hτs hst ht1 hB hC hu hb hc
  have hs : 0 < s := hτ.trans_le hτs
  have ht : 0 < t := hs.trans_le hst
  have hτ1 : τ ≤ 1 := hτs.trans (hst.trans ht1)
  have hsize : 0 ≤ tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r) :=
    mul_nonneg (tailConstant_nonneg r) (by positivity)
  have h := hd (fun i => residual s r (A.bundleLocalize e i u)) τ
    (tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r)) hτ hτ1 hsize
    (fun i => residual_smooth hs r (A.bundleLocalize_smooth e hdomain i hu))
    (fun i => by
      rw [← error_finiteSmooth]
      exact weighted_smoothing_tail r m hτ hτs hst
        (A.bundleLocalize_smooth e hdomain i hu)
        (localize_compact (i : M) (A.weight_support i) _) (hb i) (hc i))
  have heq : (fun x => u x - A.bundleSmooth e r s u x) =
      fun x => ∑ i : A.centers, A.bundleRestore e i
        (residual s r (A.bundleLocalize e i u)) x :=
    funext (A.bundle_smoothing_error e hdomain r s u)
  rw [heq]
  simpa only [mul_assoc] using h
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold WeightedEstimates
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [IsManifold planeModel ∞ M] in
lemma localize_sum {ι : Type*} (b : Finset ι) (p : M) (ψ : M → ℝ) (f : ι → M → V) :
    localize p ψ (∑ i ∈ b, f i) = fun x => ∑ i ∈ b, localize p ψ (f i) x := by
  funext x
  by_cases hx : x ∈ (chart p).target <;>
    simp [localize, hx, Finset.sum_apply, Finset.smul_sum]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def WeightedBound (t : ℝ) (m : ℕ) (C : ℝ) (f : M → V) : Prop :=
  ∀ i : A.centers, WeightedEstimates.WeightedBound Set.univ t m C
    (localize (i : M) (A.weight i) f)
variable [CompactSpace M]
theorem restoration_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : A.centers → Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → (∀ i, ContDiff ℝ ∞ (h i)) →
      (∀ i, WeightedEstimates.WeightedBound Set.univ s m C (h i)) →
      A.WeightedBound s m (D * C) (∑ i : A.centers, restore (i : M) (A.outer i) (h i)) := by
  classical
  choose D hD hbound using fun i j : A.centers => A.pair_weighted_bound (V := V) i j m
  refine ⟨∑ i : A.centers, ∑ j : A.centers, D i j,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD i j)), ?_⟩
  intro h s C hs hs1 hC hh hb i
  have hf (j : A.centers) : ContDiff ℝ ∞
      (localize (i : M) (A.weight i) (restore (j : M) (A.outer j) (h j))) :=
    localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i)
      (restore_smooth (j : M) (A.outer_smooth j) (A.outer_support j) (hh j))
  have hsum := WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ : Finset A.centers) (fun j => D i j * C)
    (fun j => localize (i : M) (A.weight i) (restore (j : M) (A.outer j) (h j)))
    (fun j _ => (hf j).contDiffOn)
    (fun j _ => hbound i j (h j) s C hs hs1 hC (hh j) (hb j))
  rw [localize_sum]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg (fun j _ => hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold MeasureTheory
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem smoothing_bounds (r m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ (f : M → V) (s t C : ℝ), 0 < s → 0 < t → t ≤ 1 → 0 ≤ C →
        ContMDiff planeModel 𝓘(ℝ, V) ∞ f → A.WeightedBound t m C f →
        A.WeightedBound t m (D * (1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C) (A.smooth r s f)) ∧
      (∀ (f : M → V) (s t C : ℝ), 0 < s → s ≤ 1 → 0 ≤ C →
        ContMDiff planeModel 𝓘(ℝ, V) ∞ f → A.WeightedBound t 0 C f →
        A.WeightedBound s m (D * weightedGainConstant r m * C) (A.smooth r s f)) := by
  obtain ⟨D, hD, hd⟩ := A.restoration_bound (V := V) m
  refine ⟨D, hD, ?_, ?_⟩
  · intro f s t C hs ht ht1 hC hf hb
    have hnon : 0 ≤ (1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C := by positivity
    have h := hd (fun i => finiteSmooth r s (localize (i : M) (A.weight i) f)) t
      ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C) ht ht1 hnon
      (fun i => finiteSmooth_smooth r hs
        (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf))
      (fun i => finiteSmooth_weighted_bounded r m hs ht
        (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
        (localize_compact (i : M) (A.weight_support i) f) (hb i))
    simpa only [smooth, mul_assoc] using h
  · intro f s t C hs hs1 hC hf hb
    have h := hd (fun i => finiteSmooth r s (localize (i : M) (A.weight i) f)) s
      (weightedGainConstant r m * C) hs hs1
      (mul_nonneg (weightedGainConstant_nonneg r m) hC)
      (fun i => finiteSmooth_smooth r hs
        (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf))
      (fun i => finiteSmooth_weighted_gain r m hs
        (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
        (fun x => (hb i).norm_le (mem_univ x)))
    simpa only [smooth, mul_assoc] using h
variable [CompleteSpace V]
theorem smoothing_tail_bound (r m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : M → V) (s t τ B C : ℝ),
      0 < τ → τ ≤ s → s ≤ t → t ≤ 1 → 0 ≤ B → 0 ≤ C →
      ContMDiff planeModel 𝓘(ℝ, V) ∞ f →
      A.WeightedBound t r B f → A.WeightedBound t m C f →
      A.WeightedBound τ m
        (D * tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (f - A.smooth r s f) := by
  obtain ⟨D, hD, hd⟩ := A.restoration_bound (V := V) m
  refine ⟨D, hD, ?_⟩
  intro f s t τ B C hτ hτs hst ht1 hB hC hf hb hc
  have hs : 0 < s := hτ.trans_le hτs
  have ht : 0 < t := hs.trans_le hst
  have hτ1 : τ ≤ 1 := hτs.trans (hst.trans ht1)
  have hsize : 0 ≤ tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r) :=
    mul_nonneg (tailConstant_nonneg r) (add_nonneg
      (mul_nonneg hB (pow_nonneg (div_nonneg hs.le ht.le) _))
      (mul_nonneg hC (pow_nonneg (div_nonneg hτ.le ht.le) _)))
  have h := hd (fun i => residual s r (localize (i : M) (A.weight i) f)) τ
    (tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r)) hτ hτ1 hsize
    (fun i => residual_smooth hs r
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i => by
      rw [← error_finiteSmooth]
      exact weighted_smoothing_tail r m hτ hτs hst
        (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
        (localize_compact (i : M) (A.weight_support i) f) (hb i) (hc i))
  rw [A.sub_smooth_eq_error]
  simpa only [error, mul_assoc] using h
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates MeasureTheory
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def ShiftedBound (q m : ℕ) (s C : ℝ) (f : Base → V) : Prop :=
  ∀ j ≤ q + m, ∀ x, s ^ (j - q) * ‖iteratedFDeriv ℝ j f x‖ ≤ C
lemma ShiftedBound.deriv_le {q m : ℕ} {s C : ℝ} {f : Base → V}
    (h : ShiftedBound q m s C f) (hs : 0 < s) {j : ℕ} (hj : j ≤ q + m) (x : Base) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ C / s ^ (j - q) := by
  apply (le_div_iff₀ (pow_pos hs _)).mpr
  simpa only [mul_comm] using h j hj x
lemma ShiftedBound.pfx {q m : ℕ} {s C : ℝ} {f : Base → V}
    (h : ShiftedBound q m s C f) (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    {j : ℕ} (hj : j ≤ q + m) :
    WeightedBound Set.univ 1 j (C / s ^ (j - q)) f := by
  intro i hi x _
  simp only [one_pow, one_mul, iteratedFDerivWithin_univ]
  apply (h.deriv_le hs (hi.trans hj) x).trans
  exact div_le_div_of_nonneg_left hC (pow_pos hs _)
    (pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le_sub_right hi q))
theorem finiteSmooth_shifted_gain (r q m : ℕ) {s C : ℝ} (hs : 0 < s)
    (hC : 0 ≤ C) {f : Base → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hb : WeightedBound Set.univ 1 q C f) :
    ShiftedBound q m s
      (((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) + weightedGainConstant r m) * C)
      (finiteSmooth r s f) := by
  intro j hj x
  by_cases hjq : j ≤ q
  · have hi : ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ C := fun y => by
      simpa only [one_pow, one_mul, iteratedFDerivWithin_univ] using hb j hjq y (Set.mem_univ y)
    have h := finiteSmooth_bounded r j hs hf hc hi x
    rw [Nat.sub_eq_zero_of_le hjq, pow_zero, one_mul]
    apply h.trans
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (weightedGainConstant_nonneg r m)) hC
  · have hi : ∀ y, ‖iteratedFDeriv ℝ q f y‖ ≤ C := fun y => by
      simpa only [one_pow, one_mul, iteratedFDerivWithin_univ] using hb q le_rfl y (Set.mem_univ y)
    have h := finiteSmooth_gain_from_derivatives r q (j - q) hs hf hc hi x
    rw [Nat.add_sub_of_le (by omega : q ≤ j)] at h
    have hsum : gainConstant r (j - q) ≤ weightedGainConstant r m :=
      Finset.single_le_sum (fun i _ => gainConstant_nonneg r i) (Finset.mem_range.mpr (by omega))
    calc
      _ ≤ s ^ (j - q) * ((s ^ (j - q))⁻¹ * gainConstant r (j - q) * C) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hs.le _)
      _ = gainConstant r (j - q) * C := by field_simp
      _ ≤ (((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) + weightedGainConstant r m) * C) := by
        apply mul_le_mul_of_nonneg_right _ hC
        exact hsum.trans (le_add_of_nonneg_left (by positivity))
theorem finiteSmooth_shifted_bounded (r q m : ℕ) {s t C : ℝ}
    (hs : 0 < s) (ht : 0 < t) {f : Base → V}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hb : ShiftedBound q m t C f) :
    ShiftedBound q m t ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C)
      (finiteSmooth r s f) := by
  intro j hj x
  have h := finiteSmooth_bounded r j hs hf hc (fun y => hb.deriv_le ht hj y) x
  calc
    _ ≤ t ^ (j - q) * ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) *
        (C / t ^ (j - q))) := mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)
    _ = _ := by field_simp
variable [CompleteSpace V]
theorem shifted_smoothing_tail (r q m : ℕ) {s t τ B C : ℝ}
    (hτ : 0 < τ) (hτs : τ ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {f : Base → V}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hBr : ShiftedBound q r t B f) (hCm : ShiftedBound q m t C f) :
    ShiftedBound q m τ
      (tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r))
      (f - finiteSmooth r s f) := by
  have hs : 0 < s := hτ.trans_le hτs
  have ht : 0 < t := hs.trans_le hst
  have hτt : τ ≤ t := hτs.trans hst
  have hprefix := hBr.pfx ht ht1 hB (j := q + r) le_rfl
  intro j hj x
  by_cases hjr : j - q ≤ r
  · have hbr : ∀ y, ‖iteratedFDeriv ℝ (min j q + r) f y‖ ≤ B / t ^ r := fun y => by
      have h := hprefix.deriv_le (by norm_num) (show min j q + r ≤ q + r by omega)
        (Set.mem_univ y)
      simpa only [one_pow, div_one, iteratedFDerivWithin_univ, Nat.add_sub_cancel_left] using h
    have h := finiteSmooth_approximation r (min j q) (j - q) hjr hs hf hfc hbr x
    rw [show min j q + (j - q) = j by omega] at h
    have hp : τ ^ (j - q) * s ^ (r - (j - q)) ≤ s ^ r := by
      calc
        _ ≤ s ^ (j - q) * s ^ (r - (j - q)) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hτ.le hτs _) (pow_nonneg hs.le _)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjr]
    calc
      _ ≤ τ ^ (j - q) * (approximationConstant r (j - q) *
          s ^ (r - (j - q)) * (B / t ^ r)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _ = (approximationConstant r (j - q) * B / t ^ r) *
          (τ ^ (j - q) * s ^ (r - (j - q))) := by ring
      _ ≤ (approximationConstant r (j - q) * B / t ^ r) * s ^ r :=
        mul_le_mul_of_nonneg_left hp (div_nonneg
          (mul_nonneg (approximationConstant_nonneg _ _) hB) (pow_nonneg ht.le _))
      _ = approximationConstant r (j - q) * (B * (s / t) ^ r) := by rw [div_pow]; ring
      _ ≤ tailConstant r * (B * (s / t) ^ r) :=
        mul_le_mul_of_nonneg_right (approximationConstant_le_tail hjr) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (tailConstant_nonneg r)
  · have hbc := fun y => hCm.deriv_le ht hj y
    have h := iterated_residual_bounded hs r j hf hfc hbc x
    rw [error_finiteSmooth]
    have hp : (τ / t) ^ (j - q) ≤ (τ / t) ^ r :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one ht).mpr hτt) (by omega)
    calc
      _ ≤ τ ^ (j - q) * ((1 + ∫ y, ‖kernel 0 y‖) ^ r * (C / t ^ (j - q))) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _ = (1 + ∫ y, ‖kernel 0 y‖) ^ r * C * (τ / t) ^ (j - q) := by rw [div_pow]; ring
      _ ≤ (1 + ∫ y, ‖kernel 0 y‖) ^ r * C * (τ / t) ^ r :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ tailConstant r * (C * (τ / t) ^ r) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (residualConstant_le_tail r) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
        (tailConstant_nonneg r)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold MeasureTheory
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def ShiftedBound (q m : ℕ) (s C : ℝ) (f : M → V) : Prop :=
  ∀ i : A.centers, FiniteOrderSmoothing.ShiftedBound q m s C
    (localize (i : M) (A.weight i) f)
theorem restoration_shifted_bound (q m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : A.centers → Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → (∀ i, ContDiff ℝ ∞ (h i)) →
      (∀ i, FiniteOrderSmoothing.ShiftedBound q m s C (h i)) →
      A.ShiftedBound q m s (D * C)
        (∑ i : A.centers, restore (i : M) (A.outer i) (h i)) := by
  classical
  choose D hD hd using fun j : ℕ => A.restoration_bound (V := V) j
  refine ⟨∑ j ∈ Finset.range (q + m + 1), D j,
    Finset.sum_nonneg (fun j _ => hD j), ?_⟩
  intro h s C hs hs1 hC hh hb i j hj x
  have he : 0 < s ^ (j - q) := pow_pos hs _
  have ho := hd j h 1 (C / s ^ (j - q)) zero_lt_one le_rfl
    (div_nonneg hC he.le) hh (fun k => (hb k).pfx hs hs1 hC hj)
  have hi := ho i j le_rfl x (mem_univ x)
  simp only [one_pow, one_mul, iteratedFDerivWithin_univ] at hi
  calc
    _ ≤ s ^ (j - q) * (D j * (C / s ^ (j - q))) :=
      mul_le_mul_of_nonneg_left hi he.le
    _ = D j * C := by field_simp
    _ ≤ (∑ k ∈ Finset.range (q + m + 1), D k) * C :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_range.mpr (by omega))) hC
theorem smoothing_shifted_gain (r q m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : M → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ, V) ∞ f →
      A.ShiftedBound q 0 1 C f → A.ShiftedBound q m s
        (D * ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) + weightedGainConstant r m) * C)
        (A.smooth r s f) := by
  obtain ⟨D, hD, hd⟩ := A.restoration_shifted_bound (V := V) q m
  refine ⟨D, hD, ?_⟩
  intro f s C hs hs1 hC hf hb
  have hg := weightedGainConstant_nonneg r m
  have h := hd (fun i => finiteSmooth r s (localize (i : M) (A.weight i) f)) s
    (((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) + weightedGainConstant r m) * C)
    hs hs1 (by positivity)
    (fun i => finiteSmooth_smooth r hs
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i => finiteSmooth_shifted_gain r q m hs hC
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
      (localize_compact (i : M) (A.weight_support i) f)
      (by simpa using (hb i).pfx zero_lt_one le_rfl hC (j := q) (by omega)))
  simpa only [smooth, mul_assoc] using h
theorem smoothing_shifted_bounded (r q m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : M → V) (s t C : ℝ),
      0 < s → 0 < t → t ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ, V) ∞ f →
      A.ShiftedBound q m t C f → A.ShiftedBound q m t
        (D * (1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C) (A.smooth r s f) := by
  obtain ⟨D, hD, hd⟩ := A.restoration_shifted_bound (V := V) q m
  refine ⟨D, hD, ?_⟩
  intro f s t C hs ht ht1 hC hf hb
  have h := hd (fun i => finiteSmooth r s (localize (i : M) (A.weight i) f)) t
    ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C) ht ht1 (by positivity)
    (fun i => finiteSmooth_smooth r hs
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i => finiteSmooth_shifted_bounded r q m hs ht
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
      (localize_compact (i : M) (A.weight_support i) f) (hb i))
  simpa only [smooth, mul_assoc] using h
variable [CompleteSpace V]
theorem smoothing_shifted_tail (r q m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : M → V) (s t τ B C : ℝ),
      0 < τ → τ ≤ s → s ≤ t → t ≤ 1 → 0 ≤ B → 0 ≤ C →
      ContMDiff planeModel 𝓘(ℝ, V) ∞ f →
      A.ShiftedBound q r t B f → A.ShiftedBound q m t C f →
      A.ShiftedBound q m τ
        (D * tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (f - A.smooth r s f) := by
  obtain ⟨D, hD, hd⟩ := A.restoration_shifted_bound (V := V) q m
  refine ⟨D, hD, ?_⟩
  intro f s t τ B C hτ hτs hst ht1 hB hC hf hb hc
  have hs : 0 < s := hτ.trans_le hτs
  have ht : 0 < t := hs.trans_le hst
  have hτ1 : τ ≤ 1 := hτs.trans (hst.trans ht1)
  have hsize : 0 ≤ tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r) :=
    mul_nonneg (tailConstant_nonneg r) (by positivity)
  have h := hd (fun i => residual s r (localize (i : M) (A.weight i) f)) τ
    (tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r)) hτ hτ1 hsize
    (fun i => residual_smooth hs r
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i => by
      rw [← error_finiteSmooth]
      exact shifted_smoothing_tail r q m hτ hτs hst ht1 hB hC
        (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
        (localize_compact (i : M) (A.weight_support i) f) (hb i) (hc i))
  rw [A.sub_smooth_eq_error]
  simpa only [error, mul_assoc] using h
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates
open JetPolynomial (Base)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma compact_smooth_bound {f : Base → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ WeightedBound univ 1 m C f := by
  classical
  have hb (j : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C :=
    (hc.iteratedFDeriv j).exists_bound_of_continuous (hf.continuous_iteratedFDeriv (by first | simp | exact WithTop.coe_le_coe.mpr le_top))
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (m + 1), |C j|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro j hj x _
  simp only [one_pow, one_mul, iteratedFDerivWithin_univ]
  exact ((hC j x).trans (le_abs_self _)).trans
    (Finset.single_le_sum (s := Finset.range (m + 1)) (a := j)
      (fun k _ => abs_nonneg (C k)) (Finset.mem_range.mpr (by omega)))
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_shifted_bound (q m : ℕ) {f : M → F}
    (hf : ContMDiff planeModel 𝓘(ℝ, F) ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ A.ShiftedBound q m 1 C f := by
  classical
  choose C hC hb using fun i : A.centers => compact_smooth_bound
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
    (localize_compact (i : M) (A.weight_support i) f) (q + m)
  refine ⟨∑ i : A.centers, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro i j hj x
  have h := hb i j hj x (mem_univ x)
  simp only [one_pow, one_mul, iteratedFDerivWithin_univ] at h ⊢
  exact h.trans (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i))
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E planeModel]
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
include hdomain
theorem exists_bundle_bound (m : ℕ) {u : ∀ x, E x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (u x))) :
    ∃ C : ℝ, 0 ≤ C ∧ A.BundleWeightedBound e 1 m C u := by
  classical
  choose C hC hb using fun i : A.centers => compact_smooth_bound
    (A.bundleLocalize_smooth e hdomain i hu)
    (localize_compact (i : M) (A.weight_support i) _) m
  refine ⟨∑ i : A.centers, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro i
  exact (hb i).mono_const (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry WeightedEstimates
private lemma compact_parameter_slice_bounds {F : ℝ × SmallModes.Base → ℝ}
    (hF : ContDiff ℝ ∞ F) {K : Set ℝ} {Q : Set SmallModes.Base}
    (hK : IsCompact K) (hQ : IsCompact Q)
    (hs : ∀ r ∈ K, tsupport (fun x => F (r,x)) ⊆ Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ K,
      WeightedBound univ 1 m C (fun x => F (r,x)) := by
  obtain ⟨C,hC,hbound⟩ := compact_coefficient_bound uniqueDiffOn_univ
    (hK.prod hQ) (subset_univ _) hF.contDiffOn m
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro r hr j hj x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  by_cases hx : x ∈ Q
  · let L : SmallModes.Base →L[ℝ] ℝ × SmallModes.Base := ContinuousLinearMap.inr ℝ ℝ SmallModes.Base
    let G : ℝ × SmallModes.Base → ℝ := fun y => F (y+(r,0))
    have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.add contDiff_const)
    have he : (fun x => F (r,x)) = G ∘ L := by
      funext y
      simp only [G,L,Function.comp_apply,ContinuousLinearMap.inr_apply,
        Prod.mk_add_mk,zero_add,add_zero]
    rw [he,L.iteratedFDeriv_comp_right hG x (by first | simp | exact WithTop.coe_le_coe.mpr le_top)]
    have hn := (iteratedFDeriv ℝ j G (L x)).norm_compContinuousLinearMap_le
      (fun _ : Fin j => L)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
    have hder : iteratedFDeriv ℝ j G (L x) = iteratedFDeriv ℝ j F (r,x) := by
      simpa only [G,L,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
        using iteratedFDeriv_comp_add_right j (r,0) (L x) (f := F)
    rw [hder] at hn
    have hbase : ‖iteratedFDeriv ℝ j F (r,x)‖ ≤ C := by
      simpa only [iteratedFDerivWithin_univ] using hbound j hj (r,x) ⟨hr,hx⟩
    rw [hder]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j F (r,x)‖ * ‖L‖^j := hn
      _ ≤ C * 1 := mul_le_mul hbase
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ SmallModes.Base))
        (pow_nonneg (norm_nonneg _) _) (zero_le_one.trans hC)
      _ = C := mul_one C
  · have hzero : iteratedFDeriv ℝ j (fun x => F (r,x)) x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hh => hx (hs r hr (tsupport_iteratedFDeriv_subset j hh))
    simp only [hzero,norm_zero]
    exact zero_le_one.trans hC
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem shrinkingWeight_coordinate_bounds (p : M) (w : M → ℝ)
    (hw : ContMDiff planeModel 𝓘(ℝ) ∞ w) {r0 R : ℝ}
    (hreg0 : circularCoordinateRegion p r0 ⊆ (coordinateChart p).target)
    (hR : R^2 < r0^2) :
    ∃ a : SmallModes.Base → ℝ, ContDiff ℝ ∞ a ∧
      (∀ r : ℝ, r^2 ≤ R^2 → ∀ x ∈ (coordinateChart p).target,
        shrinkingCircularWeight p w r0 r ((coordinateChart p).symm x) =
          a x * circularFlatBump (coordinateChart p p) r x) ∧
      ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ r : ℝ, r^2 ≤ R^2 →
        ∀ m, WeightedBound univ 1 m (C m)
          (fun x => a x * circularFlatBump (coordinateChart p p) r x) := by
  obtain ⟨b,hb,hbs,hbeq⟩ := exists_shrinkingWeight_multiplier p w hw hreg0 hR
  have hreg := (circularCoordinateRegion_mono p hR.le).trans hreg0
  have hlocal : ContDiffOn ℝ ∞ (fun x => b ((coordinateChart p).symm x))
      (coordinateChart p).target := by
    exact (hb.comp_contMDiffOn (coordinateChart_symm_smoothOn p)).contDiffOn
  obtain ⟨U,hU,hKU,_,a,ha,heq⟩ := CollarVelocity.compact_smooth_extension
    (circularCoordinateRegion_compact p R) (coordinateChart p).open_target hreg hlocal
  let F : ℝ × SmallModes.Base → ℝ := fun z => a z.2 *
    circularFlatBump (coordinateChart p p) z.1 z.2
  have hF : ContDiff ℝ ∞ F := (ha.comp contDiff_snd).mul
    (circularFlatBump_joint_smooth.comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
  have hs (r : ℝ) (hr : r ∈ Icc (-|R|) |R|) :
      tsupport (fun x => F (r,x)) ⊆ circularCoordinateRegion p R := by
    have hr2 : r^2 ≤ R^2 := by
      have h := (sq_le_sq₀ (abs_nonneg r) (abs_nonneg R)).2 (abs_le.mpr hr)
      simpa only [sq_abs] using h
    apply closure_minimal _ (isClosed_le (circularRadiusSquared_smooth _).continuous continuous_const)
    intro x hx
    by_contra hxQ
    have hzero := (circularFlatBump_zero_iff (coordinateChart p p) r x).mpr
      (hr2.trans (le_of_not_ge hxQ))
    exact hx (by simp only [F,hzero,mul_zero])
  choose C hC hbound using fun m => compact_parameter_slice_bounds hF
    (isCompact_Icc : IsCompact (Icc (-|R|) |R|))
    (circularCoordinateRegion_compact p R) hs m
  refine ⟨a,ha,?_,C,hC,?_⟩
  · intro r hr x hx
    rw [congrFun (hbeq r hr) ((coordinateChart p).symm x)]
    have hsx := (coordinateChart p).map_target hx
    simp only [circularManifoldBump,indicator_of_mem hsx,
      (coordinateChart p).right_inv hx]
    by_cases hmem : x ∈ circularCoordinateRegion p R
    · rw [heq (hKU hmem)]
    · have hz := (circularFlatBump_zero_iff (coordinateChart p p) r x).mpr
        (hr.trans (le_of_not_ge hmem))
      simp only [hz,mul_zero]
  · intro r hr m
    have habs : |r| ≤ |R| := (sq_le_sq₀ (abs_nonneg r) (abs_nonneg R)).1
      (by simpa only [sq_abs] using hr)
    exact hbound m r (abs_le.mp habs)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma exists_lowWord (w : List (Fin 2)) (hw : w.length ≤ 2) :
    ∃ i : Fin 7, lowWord i = w := by
  cases w with
  | nil => exact ⟨0, rfl⟩
  | cons a w =>
    cases w with
    | nil =>
      fin_cases a
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    | cons b w =>
      have he : w = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hw
        omega)
      subst w
      fin_cases a <;> fin_cases b
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
lemma split_lowWord (w : List (Fin 2)) :
    ∃ v : List (Fin 2), ∃ i : Fin 7, w = v ++ lowWord i ∧ v.length = w.length - 2 := by
  obtain ⟨i, hi⟩ := exists_lowWord (w.drop (w.length - 2)) (by
    rw [List.length_drop]
    omega)
  refine ⟨w.take (w.length - 2), i, ?_, ?_⟩
  · rw [hi, List.take_append_drop]
  · rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
lemma iteratedDirectional_append {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : List A) (f : A → E) :
    iteratedDirectional (v ++ w) f = iteratedDirectional v (iteratedDirectional w f) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [List.cons_append, iteratedDirectional, ih]
lemma jet_as_lowJet_derivative (w : List (Fin 2)) (a : Fin 4) :
    ∃ v : List (Fin 2), ∃ i : Fin 7, v.length = w.length - 2 ∧
      ∀ (G : Base → Space), jet G w a =
        iteratedDirectional (v.map coordinateVector) (fun p => lowJet G p (Sum.inr (i, a))) := by
  obtain ⟨v, i, hw, hv⟩ := split_lowWord w
  refine ⟨v, i, hv, ?_⟩
  intro G
  change iteratedDirectional (w.map coordinateVector) (fun p => G p a) = _
  rw [hw, List.map_append, iteratedDirectional_append]
  rfl
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma norm_coordinateVector_le (v : Fin 2) : ‖coordinateVector v‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  by_cases h : i = v
  · subst i
    simp [coordinateVector]
  · simp [coordinateVector, h]
theorem weighted_actual_jet {U : Set Base} (hU : IsOpen U) {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (m : ℕ) (w : List (Fin 2)) (a : Fin 4)
    (hb : WeightedBound U s (m + (w.length - 2)) B (lowJet G)) :
    WeightedBound U s m (B / s ^ (w.length - 2)) (jet G w a) := by
  obtain ⟨v, i, hv, he⟩ := jet_as_lowJet_derivative w a
  rw [he G]
  have hQ := (lowJet_smooth hG).contDiffOn (s := U)
  have hcomp := hb.component hU.uniqueDiffOn hs.le hB hQ (Sum.inr (i, a))
  have hf : ContDiffOn ℝ ∞ (fun p => lowJet G p (Sum.inr (i, a))) U :=
    (contDiff_pi.mp (lowJet_smooth hG) (Sum.inr (i, a))).contDiffOn
  have hvnorm : ∀ x ∈ v.map coordinateVector, ‖x‖ ≤ 1 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact norm_coordinateVector_le j
  have hcomp' : WeightedBound U s (m + (v.map coordinateVector).length) B
      (fun p => lowJet G p (Sum.inr (i, a))) := by
    simpa only [List.length_map, hv] using hcomp
  have hd := hcomp'.iteratedDirectional hU hs hB hf (v.map coordinateVector) hvnorm m
  simpa only [List.length_map, hv] using hd
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma directional_add {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : A → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List A) :
    iteratedDirectional w (fun x => f x + g x) =
      fun x => iteratedDirectional w f x + iteratedDirectional w g x := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [iteratedDirectional, ih]
    funext x
    have hfs := contDiffOn_univ.mp (contDiffOn_iteratedDirectional isOpen_univ hf.contDiffOn w)
    have hgs := contDiffOn_univ.mp (contDiffOn_iteratedDirectional isOpen_univ hg.contDiffOn w)
    rw [fderiv_fun_add (hfs.differentiable (by simp) x) (hgs.differentiable (by simp) x),
      add_apply]
lemma directional_smul {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : A → E}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (w : List A) :
    iteratedDirectional w (fun x => c • f x) = fun x => c • iteratedDirectional w f x := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [iteratedDirectional, ih]
    funext x
    have hfs := contDiffOn_univ.mp (contDiffOn_iteratedDirectional isOpen_univ hf.contDiffOn w)
    exact congrArg (fun L : A →L[ℝ] E => L v)
      (((hfs.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv)
lemma jet_add {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    jet (fun q => G q + H q) w a p = jet G w a p + jet H w a p :=
  congrFun (directional_add (contDiff_pi.mp hG a) (contDiff_pi.mp hH a)
    (w.map coordinateVector)) p
lemma jet_smul {H : Base → Space} (hH : ContDiff ℝ ∞ H)
    (c : ℝ) (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    jet (fun q => c • H q) w a p = c * jet H w a p :=
  congrFun (directional_smul (contDiff_pi.mp hH a) c (w.map coordinateVector)) p
public def variationLowJet (H : Base → Space) (p : Base) : LowJet
  | .inl _ => 0
  | .inr (i, a) => jet H (lowWord i) a p
lemma variationLowJet_smooth {H : Base → Space} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (variationLowJet H) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i => exact contDiff_const
  | inr i => exact jet_smooth hH (lowWord i.1) i.2
lemma lowJet_affine {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (t : ℝ) (p : Base) :
    lowJet (fun q => G q + t • H q) p = lowJet G p + t • variationLowJet H p := by
  funext i
  cases i with
  | inl i => simp [lowJet, variationLowJet]
  | inr i =>
    change jet (fun q => G q + t • H q) (lowWord i.1) i.2 p = _
    rw [jet_add (H := fun q => t • H q) hG (ContDiff.const_smul t hH), jet_smul hH]
    rfl
lemma lowJet_affine_hasDerivAt {G H : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (p : Base) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lowJet (fun q => G q + s • H q) p) (variationLowJet H p) t := by
  have he : (fun s : ℝ => lowJet (fun q => G q + s • H q) p) =
      (fun s : ℝ => lowJet G p + s • variationLowJet H p) :=
    funext (fun s => lowJet_affine hG hH s p)
  rw [he]
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id t).smul_const (variationLowJet H p)).const_add (lowJet G p)
theorem weighted_variationLowJet {U : Set Base} (hU : IsOpen U)
    {H : Base → Space} (hH : ContDiff ℝ ∞ H) {s C : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C) (m : ℕ)
    (hb : WeightedBound U s (m + 2) C H) :
    WeightedBound U s m (C / s ^ 2) (variationLowJet H) := by
  apply WeightedBound.pi hU.uniqueDiffOn hs (div_nonneg hC (sq_nonneg s))
    (fun i => (contDiff_pi.mp (variationLowJet_smooth hH) i).contDiffOn)
  intro i
  cases i with
  | inl i =>
    change WeightedBound U s m (C / s ^ 2) (fun _ => (0 : ℝ))
    exact (weightedBound_const U s m (0 : ℝ)).mono_const
      (by simpa only [norm_zero] using div_nonneg hC (sq_nonneg s))
  | inr i =>
    obtain ⟨w, a⟩ := i
    have hlen : (lowWord w).length ≤ 2 := by fin_cases w <;> simp [lowWord]
    have hc := hb.component hU.uniqueDiffOn hs.le hC hH.contDiffOn a
    have hbc : WeightedBound U s (m + ((lowWord w).map coordinateVector).length) C
        (fun p => H p a) := by
      simpa only [List.length_map] using hc.mono_order (Nat.add_le_add_left hlen m)
    have hd := hbc.iteratedDirectional hU hs hC
      (contDiff_pi.mp hH a).contDiffOn ((lowWord w).map coordinateVector)
      (fun v hv => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        exact norm_coordinateVector_le j) m
    apply hd.mono_const
    apply div_le_div_of_nonneg_left hC (pow_pos hs 2)
    exact pow_le_pow_of_le_one hs.le hs1 (by simpa only [List.length_map] using hlen)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped Distributions NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
public abbrev SupportedField (K : Compacts A) := ContDiffMapSupportedIn A F ⊤ K
public def supportedWeightedSeminorm (K : Compacts A) (s : ℝ≥0) (m : ℕ) :
    Seminorm ℝ (SupportedField (F := F) K) :=
  (Finset.range (m + 1)).sup fun j =>
    s ^ j • ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j
lemma supportedWeightedSeminorm_component {K : Compacts A} (s : ℝ≥0) (m j : ℕ)
    (hj : j ≤ m) (f : SupportedField (F := F) K) :
    (s : ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f ≤
      supportedWeightedSeminorm K s m f := by
  let q : ℕ → Seminorm ℝ (SupportedField (F := F) K) :=
    fun j => s ^ j • ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j
  have h : q j f ≤ (Finset.range (m + 1)).sup q f :=
    Seminorm.le_finset_sup_apply (show j ∈ Finset.range (m + 1) by simpa using hj)
  simpa only [q, supportedWeightedSeminorm, smul_apply, NNReal.smul_def,
    NNReal.coe_pow, smul_eq_mul] using h
lemma weightedBound_of_supportedSeminorm {K : Compacts A} (s : ℝ≥0) (m : ℕ)
    (f : SupportedField (F := F) K) :
    WeightedBound Set.univ s m (supportedWeightedSeminorm K s m f) f := by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  calc
    (s : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖ ≤
        (s : ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f :=
      mul_le_mul_of_nonneg_left (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
        (pow_nonneg s.coe_nonneg _)
    _ ≤ _ := supportedWeightedSeminorm_component s m j hj f
lemma supportedSeminorm_le_of_weightedBound {K : Compacts A} {s : ℝ≥0} (hs : 0 < (s : ℝ))
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (f : SupportedField (F := F) K)
    (hb : WeightedBound Set.univ s m C f) : supportedWeightedSeminorm K s m f ≤ C := by
  apply Seminorm.finset_sup_apply_le hC
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change (s : ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f ≤ C
  have hn : ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f ≤ C / (s : ℝ) ^ j := by
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (div_nonneg hC (pow_nonneg s.coe_nonneg _)) j f).2
    intro x _
    simpa only [iteratedFDerivWithin_univ] using hb.deriv_le hs hjm (Set.mem_univ x)
  calc
    _ ≤ (s : ℝ) ^ j * (C / (s : ℝ) ^ j) := mul_le_mul_of_nonneg_left hn (pow_nonneg s.coe_nonneg _)
    _ = C := by field_simp [ne_of_gt hs]
theorem supportedSeminorm_le_iff {K : Compacts A} {s : ℝ≥0} (hs : 0 < (s : ℝ))
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (f : SupportedField (F := F) K) :
    supportedWeightedSeminorm K s m f ≤ C ↔ WeightedBound Set.univ s m C f := by
  constructor
  · exact fun h => (weightedBound_of_supportedSeminorm s m f).mono_const h
  · exact supportedSeminorm_le_of_weightedBound hs hC f
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
variable {A B F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma weightedBound_comp_isometry (e : A ≃ₗᵢ[ℝ] B) {f : B → F}
    (hf : ContDiff ℝ ∞ f) {s C : ℝ} {m : ℕ}
    (hb : WeightedBound Set.univ s m C f) :
    WeightedBound Set.univ s m C (f ∘ e) := by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  change s ^ j * ‖iteratedFDeriv ℝ j
    (f ∘ (e.toContinuousLinearEquiv.toContinuousLinearMap : A → B)) x‖ ≤ C
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  change s ^ j * ‖iteratedFDeriv ℝ j f (e x)‖ ≤ C
  simpa only [iteratedFDerivWithin_univ] using hb j hj (e x) (Set.mem_univ _)
public def pushSupported (e : A ≃ₗᵢ[ℝ] B) (K : Compacts A) (f : SupportedField (F := F) K) :
    SupportedField (F := F) (K.map e e.continuous) :=
  ⟨f ∘ e.symm, f.contDiff.comp e.symm.contDiff, fun y hy => by
    apply f.zero_on_compl
    intro hx
    exact hy ⟨e.symm y, hx, e.apply_symm_apply y⟩⟩
public def pullSupported (e : A ≃ₗᵢ[ℝ] B) (K : Compacts A)
    (f : SupportedField (F := F) (K.map e e.continuous)) : SupportedField (F := F) K :=
  ⟨f ∘ e, f.contDiff.comp e.contDiff, fun x hx => by
    apply f.zero_on_compl
    rintro ⟨z, hz, hzx⟩
    exact hx (e.injective hzx ▸ hz)⟩
public def supportedCoordinateEquiv (e : A ≃ₗᵢ[ℝ] B) (K : Compacts A) :
    SupportedField (F := F) K ≃ₗ[ℝ] SupportedField (F := F) (K.map e e.continuous) where
  toFun := pushSupported e K
  invFun := pullSupported e K
  left_inv f := by
    apply DFunLike.ext
    intro x
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  right_inv f := by
    apply DFunLike.ext
    intro x
    change f (e (e.symm x)) = f x
    rw [e.apply_symm_apply]
  map_add' f g := by
    apply DFunLike.ext
    intro x
    rfl
  map_smul' c f := by
    apply DFunLike.ext
    intro x
    rfl
lemma supportedCoordinateEquiv_norm (e : A ≃ₗᵢ[ℝ] B) (K : Compacts A)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (m : ℕ) (f : SupportedField (F := F) K) :
    supportedWeightedSeminorm (K.map e e.continuous) s m (supportedCoordinateEquiv e K f) =
      supportedWeightedSeminorm K s m f := by
  apply le_antisymm
  · apply supportedSeminorm_le_of_weightedBound hs (apply_nonneg _ _)
    exact weightedBound_comp_isometry e.symm f.contDiff (weightedBound_of_supportedSeminorm s m f)
  · have hb := weightedBound_comp_isometry e (supportedCoordinateEquiv e K f).contDiff
      (weightedBound_of_supportedSeminorm s m (supportedCoordinateEquiv e K f))
    have hid : (supportedCoordinateEquiv e K f : B → F) ∘ e = (f : A → F) := by
      funext x
      change f (e.symm (e x)) = f x
      rw [e.symm_apply_apply]
    rw [hid] at hb
    exact supportedSeminorm_le_of_weightedBound hs (apply_nonneg _ _) f hb
public def planeCoordinateIsometry : (Fin 2 → ℝ) ≃ₗᵢ[ℝ] ℝ × ℝ where
  toLinearEquiv := LinearEquiv.finTwoArrow ℝ ℝ
  norm_map' x := by
    change max ‖x 0‖ ‖x 1‖ = ‖x‖
    apply le_antisymm
    · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)
    · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold
open JetPolynomial (Base planeCoordinateIsometry weightedBound_comp_isometry)
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def vectorPlaneRestore (f : A.centers → SmallModes.Base → V) : M → V :=
  ∑ i : A.centers, restore (i : M) (A.outer i) (f i ∘ planeCoordinateIsometry)
lemma vectorPlaneRestore_smooth (f : A.centers → SmallModes.Base → V)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContMDiff planeModel 𝓘(ℝ, V) ∞ (A.vectorPlaneRestore f) := by
  have hh : ContMDiff planeModel 𝓘(ℝ, V) ∞
      (fun x => ∑ i : A.centers, restore (i : M) (A.outer i) (f i ∘ planeCoordinateIsometry) x) :=
    ContMDiff.sum (fun i _ => restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
      ((hf i).comp planeCoordinateIsometry.contDiff))
  convert hh using 1
  funext x
  simp only [vectorPlaneRestore, Finset.sum_apply]
variable [CompactSpace M]
theorem vectorPlaneRestore_bound (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (f : A.centers → SmallModes.Base → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → (∀ i, ContDiff ℝ ∞ (f i)) →
      (∀ i, WeightedEstimates.WeightedBound univ s m C (f i)) →
      A.WeightedBound s m (D*C) (A.vectorPlaneRestore f) := by
  obtain ⟨D,hD,hd⟩ := A.restoration_bound (V := V) m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  exact hd (fun i => f i ∘ planeCoordinateIsometry) s C hs hs1 hC
    (fun i => (hf i).comp planeCoordinateIsometry.contDiff)
    (fun i => weightedBound_comp_isometry planeCoordinateIsometry (hf i) (hb i))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
open JetPolynomial (planeCoordinateIsometry weightedBound_comp_isometry)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem shrinking_weight_atlas_bounds (i : A.centers) {r0 R : ℝ}
    (hreg0 : circularCoordinateRegion (i : M) r0 ⊆ (coordinateChart (i : M)).target)
    (hR : R^2 < r0^2) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ r : ℝ, r^2 ≤ R^2 →
      ∀ m, A.WeightedBound 1 m (C m) (shrinkingCircularWeight (i : M) (A.weight i) r0 r) := by
  classical
  obtain ⟨a,ha,heq,B,hB,hbound⟩ := shrinkingWeight_coordinate_bounds
    (i : M) (A.weight i) (A.weight_smooth i) hreg0 hR
  let f : ℝ → SmallModes.Base → ℝ := fun r x =>
    a x * circularFlatBump (coordinateChart (i : M) (i : M)) r x
  have hf (r : ℝ) : ContDiff ℝ ∞ (f r) :=
    ha.mul (circularFlatBump_smooth _ r)
  have hrestore (r : ℝ) (hr : r^2 ≤ R^2) :
      shrinkingCircularWeight (i : M) (A.weight i) r0 r =
        restore (i : M) (A.outer i) (f r ∘ planeCoordinateIsometry) := by
    funext x
    by_cases hx : x ∈ (chart (i : M)).source
    · have hx' : x ∈ (coordinateChart (i : M)).source := by
        simpa only [coordinateChart_source,chart_source] using hx
      have hval := heq r hr (coordinateChart (i : M) x)
        ((coordinateChart (i : M)).map_source hx')
      rw [(coordinateChart (i : M)).left_inv hx'] at hval
      have hval' : shrinkingCircularWeight (i : M) (A.weight i) r0 r x =
          f r (planeCoordinateIsometry (chart (i : M) x)) := hval
      rw [restore,indicator_of_mem hx,Function.comp_apply,← hval']
      by_cases hz : A.weight i x = 0
      · simp only [shrinkingCircularWeight,hz,zero_mul,smul_zero]
      · rw [A.outer_one i x (subset_tsupport _ hz),one_smul]
    · have hw : A.weight i x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh => hx (A.weight_support i hh))
      simp only [restore,indicator_of_notMem hx,shrinkingCircularWeight,hw,zero_mul]
  choose D hD hlocal using fun m j => A.pair_weighted_bound (V := ℝ) j i m
  refine ⟨fun m => (∑ j : A.centers, D m j)*B m,?_,?_⟩
  · intro m
    exact mul_nonneg (Finset.sum_nonneg (fun j _ => hD m j)) (hB m)
  · intro r hr m j
    rw [hrestore r hr]
    exact (hlocal m j (f r ∘ planeCoordinateIsometry) 1 (B m) zero_lt_one le_rfl (hB m) ( (hf r).comp planeCoordinateIsometry.contDiff)
      (weightedBound_comp_isometry planeCoordinateIsometry (hf r) (hbound r hr m))).mono_const (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hD m k) (Finset.mem_univ j)) (hB m))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
variable {ι : Type*} [Fintype ι]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem independent_radius_box (index : ι → A.centers) (r0 : ι → ℝ)
    (hnon : ∀ a x, 0 ≤ A.weight (index a) x) (hr0 : ∀ a, 0 < r0 a)
    (hreg : ∀ a, circularCoordinateRegion (index a : M) (r0 a) ⊆
      (coordinateChart (index a : M)).target)
    (hpos : ∀ a x, 0 < A.weight (index a) x ↔
      x ∈ circularCoordinateDisk (index a : M) (r0 a))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ (delta : ℝ) (C : ℕ → ℝ), 0 < delta ∧ (∀ a, delta ≤ r0 a/2) ∧
      (∀ m, 0 ≤ C m) ∧ ∀ r : ι → ℝ,
      (∀ a, r0 a-delta < r a ∧ r a < r0 a-delta/2) →
      (∀ a, 0 < r a) ∧
      (∀ a, ContMDiff planeModel 𝓘(ℝ) ∞
        (shrinkingCircularWeight (index a : M) (A.weight (index a)) (r0 a) (r a))) ∧
      (∀ a x, 0 < shrinkingCircularWeight (index a : M) (A.weight (index a)) (r0 a) (r a) x ↔
        x ∈ circularCoordinateDisk (index a : M) (r a)) ∧
      (∀ a, tsupport (shrinkingCircularWeight (index a : M) (A.weight (index a)) (r0 a) (r a)) ⊆
        circularDiskClosure (index a : M) (r a)) ∧
      (∀ a x, |shrinkingCircularWeight (index a : M) (A.weight (index a)) (r0 a) (r a) x-
        A.weight (index a) x| < eps) ∧
      ∀ a m, A.WeightedBound 1 m (C m)
        (shrinkingCircularWeight (index a : M) (A.weight (index a)) (r0 a) (r a)) := by
  classical
  obtain ⟨delta,hdelta,hdeltaR,hnear⟩ := independent_shrinking_weights
    (fun a => (index a : M)) (fun a => A.weight (index a)) r0
    (fun a => A.weight_smooth (index a)) hnon hr0 hreg hpos heps
  have hR (a : ι) : (r0 a-delta/2)^2 < (r0 a)^2 := by
    have := hdeltaR a
    have := hr0 a
    nlinarith
  choose B hB hb using fun a => A.shrinking_weight_atlas_bounds (index a) (hreg a) (hR a)
  refine ⟨delta,fun m => ∑ a : ι, B a m,hdelta,hdeltaR,
    (fun m => Finset.sum_nonneg (fun a _ => hB a m)),?_⟩
  intro r hr
  have hr' : ∀ a, r0 a-delta < r a ∧ r a < r0 a := by
    intro a
    exact ⟨(hr a).1,lt_trans (hr a).2 (by linarith)⟩
  obtain ⟨hrpos,hsmooth,hpositive,hsupport,hclose⟩ := hnear r hr'
  refine ⟨hrpos,hsmooth,hpositive,hsupport,hclose,?_⟩
  intro a m
  have hr2 : (r a)^2 ≤ (r0 a-delta/2)^2 := by
    have := hrpos a
    have := (hr a).2
    nlinarith
  intro i
  exact (hb a (r a) hr2 m i).mono_const
    (Finset.single_le_sum (fun b _ => hB b m) (Finset.mem_univ a))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E planeModel]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
public def bundleCutoff (i : A.centers) (ψ : M → ℝ) (u : ∀ x, E x) : Base → F :=
  localize (i : M) ψ (A.bundleComponent e i u)
include hdomain
omit [ContMDiffVectorBundle ∞ F E planeModel] in
lemma bundleCutoff_restore (i j : A.centers) (ψ : M → ℝ) (h : Base → F) :
    A.bundleCutoff e i ψ (A.bundleRestore e j h) =
      fun x => localize (i : M) ψ (A.outer j) x • A.bundleTransition e i j x
        (h (transition (i : M) (j : M) x)) := by
  funext x
  by_cases hi : x ∈ (chart (i : M)).target
  · by_cases hj : (chart (i : M)).symm x ∈ (chart (j : M)).source
    · have hbi := hdomain i ((chart (i : M)).map_target hi)
      have hbj := hdomain j hj
      simp only [bundleCutoff, bundleComponent, localize, indicator_of_mem hi,
        bundleRestore, map_smul, bundleTransition]
      rw [(e i).continuousLinearMapAt_apply_of_mem ℝ hbi,
        (e j).symmL_apply (R := ℝ) hbj,
        ← (e j).coordChangeL_apply (R := ℝ) (e i) ⟨hbj,hbi⟩, smul_smul]
      rfl
    · have hz : A.outer j ((chart (i : M)).symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hp => hj (A.outer_support j hp))
      simp only [bundleCutoff, bundleComponent, localize, indicator_of_mem hi,
        bundleRestore, hz, zero_smul, map_zero, smul_zero]
  · simp only [bundleCutoff, localize, indicator_of_notMem hi, zero_smul]
variable [CompactSpace M]
lemma bundleCutoff_smooth (i : A.centers) {ψ : M → ℝ}
    (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ)
    (hsupp : tsupport ψ ⊆ (chart (i : M)).source) {u : ∀ x, E x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (u x))) :
    ContDiff ℝ ∞ (A.bundleCutoff e i ψ u) :=
  localize_smooth_on (i : M) hψ hsupp (A.bundleComponent_smooth_on e hdomain i hu)
theorem bundleCutoff_bound (i : A.centers) {ψ : M → ℝ}
    (hψ : ContMDiff planeModel 𝓘(ℝ) ∞ ψ)
    (hsupp : tsupport ψ ⊆ (chart (i : M)).source) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : ∀ x, E x) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
        (fun x => TotalSpace.mk' F x (u x)) → A.BundleWeightedBound e s m C u →
      WeightedEstimates.WeightedBound univ s m (D * C) (A.bundleCutoff e i ψ u) := by
  classical
  have hb (j : A.centers) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Base → F) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f → WeightedEstimates.WeightedBound univ s m C f →
      WeightedEstimates.WeightedBound univ s m (D * C) (A.bundleCutoff e i ψ (A.bundleRestore e j f)) := by
    let K : Set Base := (chart (i : M)) '' (tsupport ψ ∩ tsupport (A.outer j))
    have hK : IsCompact K :=
      ((isClosed_tsupport ψ).inter (isClosed_tsupport (A.outer j))).isCompact.image_of_continuousOn
        ((chart (i : M)).continuousOn.mono (fun _ hx => hsupp hx.1))
    have hKO : K ⊆ (transition (i : M) (j : M)).source := by
      rintro x ⟨p,⟨hp,hq⟩,rfl⟩
      refine ⟨(chart (i : M)).map_source (hsupp hp),?_⟩
      change (chart (i : M)).symm (chart (i : M) p) ∈ (chart (j : M)).source
      rw [(chart (i : M)).left_inv (hsupp hp)]
      exact A.outer_support j hq
    obtain ⟨D,hD,hd⟩ := compact_localized_clm_composition_bound
      (transition (i : M) (j : M)).open_source hK hKO
      (localize_smooth (i : M) hψ hsupp (A.outer_smooth j))
      (localize_tsupport_inter (i : M) hsupp (A.outer j))
      (A.bundleTransition_smooth e hdomain i j) (transition_smooth (i : M) (j : M)) m
    refine ⟨D,hD,?_⟩
    intro f s C hs hs1 hC hf hbf
    rw [A.bundleCutoff_restore e hdomain]
    exact hd f s C hs hs1 hC hf hbf
  choose D hD hd using hb
  refine ⟨∑ j : A.centers, D j, Finset.sum_nonneg (fun j _ => hD j),?_⟩
  intro u s C hs hs1 hC hu hbu
  have heq : A.bundleCutoff e i ψ u = fun x => ∑ j : A.centers,
      A.bundleCutoff e i ψ (A.bundleRestore e j (A.bundleLocalize e j u)) x := by
    have hu' : u = (fun p => ∑ j : A.centers,
        A.bundleRestore e j (A.bundleLocalize e j u) p) :=
      (funext (A.bundle_sum_restore_localize e hdomain u)).symm
    funext x
    conv_lhs => rw [hu']
    by_cases hx : x ∈ (chart (i : M)).target <;>
      simp [bundleCutoff, bundleComponent, localize, hx, Finset.smul_sum]
  rw [heq, Finset.sum_mul]
  apply WeightedBound.finset_sum uniqueDiffOn_univ hs.le
  · intro j _
    exact (A.bundleCutoff_smooth e hdomain i hψ hsupp
      (A.bundleRestore_smooth e hdomain j (A.bundleLocalize_smooth e hdomain j hu))).contDiffOn
  · intro j _
    exact hd j (A.bundleLocalize e j u) s C hs hs1 hC
      (A.bundleLocalize_smooth e hdomain j hu) (hbu j)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle MeasureTheory
open JetPolynomial (Base)
public abbrev TensorFiber := Plane →L[ℝ] Plane →L[ℝ] ℝ
local instance tensorModelNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance tensorModelSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance tensorModelComplete : CompleteSpace TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public abbrev CovariantTwoTensor (p : M) :=
  TangentSpace planeModel p →L[ℝ] TangentSpace planeModel p →L[ℝ] ℝ
local instance tensorDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance tensorDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def tensorTriv (i : A.centers) :
    Trivialization TensorFiber (TotalSpace.proj : TotalSpace TensorFiber
      (CovariantTwoTensor (M := M)) → M) :=
  trivializationAt TensorFiber (CovariantTwoTensor (M := M)) (i : M)
public instance tensorTriv_mem (i : A.centers) : MemTrivializationAtlas (A.tensorTriv i) := by
  unfold tensorTriv
  infer_instance
lemma tensorTriv_domain (i : A.centers) :
    (chart (i : M)).source ⊆ (A.tensorTriv i).baseSet := by
  intro x hx
  unfold tensorTriv CovariantTwoTensor TensorFiber
  rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet]
  simp only [TangentBundle.trivializationAt_baseSet, mem_inter_iff]
  exact ⟨by simpa only [chart_source] using hx,
    by simpa only [chart_source] using hx, mem_univ x⟩
public def tensorSmooth (r : ℕ) (s : ℝ) (u : ∀ p : M, CovariantTwoTensor p) :
    ∀ p : M, CovariantTwoTensor p := A.bundleSmooth (F := TensorFiber) (E := CovariantTwoTensor (M := M)) A.tensorTriv r s u
public def TensorWeightedBound (s : ℝ) (m : ℕ) (C : ℝ)
    (u : ∀ p : M, CovariantTwoTensor p) : Prop :=
  A.BundleWeightedBound (F := TensorFiber) (E := CovariantTwoTensor (M := M)) A.tensorTriv s m C u
variable [CompactSpace M]
theorem tensorSmooth_smooth (r : ℕ) {s : ℝ} (hs : 0 < s)
    {u : ∀ p : M, CovariantTwoTensor p}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.tensorSmooth r s u p)) :=
  A.bundleSmooth_smooth (F := TensorFiber) (E := CovariantTwoTensor (M := M)) A.tensorTriv A.tensorTriv_domain r hs hu
theorem tensor_smoothing_bounds (r m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ (u : ∀ p : M, CovariantTwoTensor p) (s t C : ℝ),
        0 < s → 0 < t → t ≤ 1 → 0 ≤ C →
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun p => TotalSpace.mk' TensorFiber p (u p)) → A.TensorWeightedBound t m C u →
        A.TensorWeightedBound t m
          (D * (1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) * C) (A.tensorSmooth r s u)) ∧
      (∀ (u : ∀ p : M, CovariantTwoTensor p) (s t C : ℝ),
        0 < s → s ≤ 1 → 0 ≤ C →
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun p => TotalSpace.mk' TensorFiber p (u p)) → A.TensorWeightedBound t 0 C u →
        A.TensorWeightedBound s m (D * weightedGainConstant r m * C) (A.tensorSmooth r s u)) :=
  A.bundle_smoothing_bounds (F := TensorFiber) (E := CovariantTwoTensor (M := M))
    A.tensorTriv A.tensorTriv_domain r m
theorem tensor_smoothing_tail (r m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : ∀ p : M, CovariantTwoTensor p) (s t τ B C : ℝ),
      0 < τ → τ ≤ s → s ≤ t → t ≤ 1 → 0 ≤ B → 0 ≤ C →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (u p)) →
      A.TensorWeightedBound t r B u → A.TensorWeightedBound t m C u →
      A.TensorWeightedBound τ m
        (D * tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (fun p => u p - A.tensorSmooth r s u p) :=
  A.bundle_smoothing_tail (F := TensorFiber) (E := CovariantTwoTensor (M := M)) A.tensorTriv A.tensorTriv_domain r m
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m2 : Prop := ∀ {M : Type} [TopologicalSpace M] [ChartedSpace OAI.ClosedSurfaceR4.Plane M] [IsManifold OAI.ClosedSurfaceR4.planeModel ∞ M] [T2Space M] [CompactSpace M], Nonempty (OAI.ClosedSurfaceR4.FiniteOrderSmoothing.SmoothingAtlas M)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1
def H1 : Prop := OAI.SM.m2
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1.H2 :=
  fun hk h a0 => h a0 hk
end OMA.R_mo_78026_R1_H2_R1
end
