import OMAReductions.R_tfdw_atom_existence_masses_interval_R1
import Mathlib

-- Step tfdw-atom-existence-masses-interval.R1.H2: hypothesis H2 of reduction tfdw-atom-existence-masses-interval.R1
-- Credit: @djinyus
-- Local compactness on a bounded kinetic sublevel. Weak sequential compactness in H1 gives a limit with the lower bound
-- for the Dirichlet form; mollification makes the convergence strong in L2 on balls; a further subsequence converges
-- almost everywhere, so the limit is real and nonnegative.
-- The compactness lemmas are the same as in my proof of helium-hartree-fock-ground-state-unique.R1.H1. The derivative
-- of a mollification is adapted from proofs/arxiv-2003.10731.lean.

namespace TfdwCompact

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal ContDiff Convolution
open OMA.S_tfdw_atom_existence_masses_interval (E3 IsWeakGrad dirichlet inner2 Admissible)

/-- The coordinate directions. -/
noncomputable abbrev ev (a : Fin 3) : E3 := EuclideanSpace.single a (1 : ℝ)

/-- `f` is square integrable with square integrable weak gradient `g`. -/
structure W (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : Prop where
  hf : MemLp f 2 volume
  hg : ∀ a, MemLp (g a) 2 volume
  hw : IsWeakGrad f g

/-- The squared `L²` norm. -/
noncomputable def nsq (f : E3 → ℂ) : ℝ := ∫ x, ‖f x‖ ^ 2

/-- The squared `L²` norm of a gradient. -/
noncomputable def gsq (g : Fin 3 → E3 → ℂ) : ℝ := ∑ a, nsq (g a)

/-- The squared length of the classical gradient. -/
noncomputable def dsq (v : E3 → ℂ) (x : E3) : ℝ := ∑ a, ‖fderiv ℝ v x (ev a)‖ ^ 2

lemma nsq_nonneg (f : E3 → ℂ) : 0 ≤ nsq f := integral_nonneg fun _ => by positivity

lemma gsq_nonneg (g : Fin 3 → E3 → ℂ) : 0 ≤ gsq g := Finset.sum_nonneg fun _ _ => nsq_nonneg _

lemma dsq_nonneg (v : E3 → ℂ) (x : E3) : 0 ≤ dsq v x := Finset.sum_nonneg fun _ _ => by positivity

lemma sq_int {f : E3 → ℂ} (hf : MemLp f 2 volume) : Integrable (fun x => ‖f x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hf.1).mp hf

lemma ofReal_nsq {f : E3 → ℂ} (hf : MemLp f 2 volume) : ENNReal.ofReal (nsq f) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [nsq, ofReal_integral_eq_lintegral_ofReal (sq_int hf) (Eventually.of_forall fun _ => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

lemma memLp_of_lint {f : E3 → ℂ} (hm : AEStronglyMeasurable f volume) {B : ℝ} (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal B) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ⟨(hm.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) (h.trans_lt ENNReal.ofReal_lt_top)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

lemma nsq_le_of_lint {f : E3 → ℂ} (hm : AEStronglyMeasurable f volume) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal B) : nsq f ≤ B := by
  rw [← ofReal_nsq (memLp_of_lint hm h)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

/-- Fatou's lemma for nonnegative integrable functions with bounded integrals. -/
lemma fatou_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ} {f : α → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hF0 : ∀ n x, 0 ≤ F n x) (hFi : ∀ n, Integrable (F n) μ) (hB : ∀ n, ∫ x, F n x ∂μ ≤ B n)
    (hBb : Tendsto B atTop (𝓝 b)) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ b := by
  have fm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hFi n).1) hlim
  have f0 : 0 ≤ᵐ[μ] f := hlim.mono fun x hx => ge_of_tendsto' hx fun n => hF0 n x
  have b0 : 0 ≤ b := ge_of_tendsto' hBb fun n => (integral_nonneg (hF0 n)).trans (hB n)
  have L : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal b := by
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂μ := by
          refine lintegral_congr_ae (hlim.mono fun x hx => ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hFi n).1.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (Eventually.of_forall (hF0 n))]
          exact ENNReal.ofReal_le_ofReal (hB n)
      _ = ENNReal.ofReal b := ((ENNReal.continuous_ofReal.tendsto _).comp hBb).liminf_eq
  refine ⟨⟨fm, (hasFiniteIntegral_iff_ofReal f0).mpr (L.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae f0 fm]
  exact ENNReal.toReal_le_of_le_ofReal b0 L

/-- Averages decrease the `L²` norm. -/
lemma avg_sq {η : E3 → ℝ} (η0 : ∀ y, 0 ≤ η y) (ηm : Measurable η) (η1 : ∫⁻ y, ENNReal.ofReal (η y) = 1)
    {H : E3 × E3 → ℂ} (hH : AEStronglyMeasurable H (volume.prod volume)) :
    ∫⁻ x, ‖∫ y, η y • H (x, y)‖ₑ ^ 2 ≤ ∫⁻ y, ENNReal.ofReal (η y) * ∫⁻ x, ‖H (x, y)‖ₑ ^ 2 := by
  have hm2 : AEMeasurable (Function.uncurry fun x y : E3 => ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ ^ 2)
      (volume.prod volume) :=
    (ηm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul (hH.enorm.pow_const 2)
  have key : ∀ᵐ x : E3, ‖∫ y, η y • H (x, y)‖ₑ ^ 2 ≤ ∫⁻ y, ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ ^ 2 := by
    filter_upwards [hH.prodMk_left] with x hx
    have h1 : ‖∫ y, η y • H (x, y)‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
      rw [enorm_smul, Real.enorm_eq_ofReal (η0 y)]
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := fun y => ENNReal.ofReal (η y) ^ (1 / 2 : ℝ) * ‖H (x, y)‖ₑ) (g := fun y => ENNReal.ofReal (η y) ^ (1 / 2 : ℝ))
      ((ηm.ennreal_ofReal.pow_const _).aemeasurable.mul hx.enorm) (ηm.ennreal_ofReal.pow_const _).aemeasurable
    have e1 : ∀ y, ((fun y => ENNReal.ofReal (η y) ^ (1 / 2 : ℝ) * ‖H (x, y)‖ₑ) * fun y => ENNReal.ofReal (η y) ^ (1 / 2 : ℝ)) y
        = ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ := fun y => by
      simp only [Pi.mul_apply]
      rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have e2 : ∀ y, (ENNReal.ofReal (η y) ^ (1 / 2 : ℝ) * ‖H (x, y)‖ₑ) ^ (2 : ℝ) = ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ ^ 2 := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    have e3 : ∀ y, (ENNReal.ofReal (η y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ENNReal.ofReal (η y) := fun y => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [e1, e2, e3, η1, ENNReal.one_rpow, mul_one] at h2
    calc ‖∫ y, η y • H (x, y)‖ₑ ^ 2 ≤ ((∫⁻ y, ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left' (h1.trans h2) 2
      _ = _ := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc ∫⁻ x, ‖∫ y, η y • H (x, y)‖ₑ ^ 2 ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ ^ 2 := lintegral_mono_ae key
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (η y) * ‖H (x, y)‖ₑ ^ 2 := lintegral_lintegral_swap hm2
    _ = _ := lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Mollification by a bump. -/
noncomputable def mol (φ : ContDiffBump (0 : E3)) (f : E3 → ℂ) (x : E3) : ℂ := ∫ y, φ.normed volume y • f (x - y)

lemma normed_lint (φ : ContDiffBump (0 : E3)) : ∫⁻ y, ENNReal.ofReal (φ.normed volume y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (Eventually.of_forall φ.nonneg_normed),
    φ.integral_normed, ENNReal.ofReal_one]

lemma shift_meas {f : E3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun z : E3 × E3 => f (z.1 - z.2)) (volume.prod volume) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)

lemma mol_eq_conv (φ : ContDiffBump (0 : E3)) (f : E3 → ℂ) :
    mol φ f = φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x; rfl

lemma mol_eq (φ : ContDiffBump (0 : E3)) (f : E3 → ℂ) (x : E3) : mol φ f x = ∫ z, f z * (φ.normed volume (x - z) : ℂ) := by
  rw [mol, ← integral_sub_left_eq_self (fun y => φ.normed volume y • f (x - y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [sub_sub_cancel, Complex.real_smul]
  ring

lemma mol_contDiff (φ : ContDiffBump (0 : E3)) {f : E3 → ℂ} (hf : MemLp f 2 volume) : ContDiff ℝ 1 (mol φ f) := by
  rw [mol_eq_conv]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (n := 1))
    (hf.locallyIntegrable (by norm_num))

lemma mol_lint (φ : ContDiffBump (0 : E3)) {f : E3 → ℂ} (hf : MemLp f 2 volume) :
    ∫⁻ x, ‖mol φ f x‖ₑ ^ 2 ≤ ENNReal.ofReal (nsq f) := by
  refine (avg_sq φ.nonneg_normed φ.continuous_normed.measurable (normed_lint φ) (shift_meas hf.1)).trans ?_
  have : ∀ y : E3, ∫⁻ x, ‖f (x - y)‖ₑ ^ 2 = ENNReal.ofReal (nsq f) := fun y => by
    rw [ofReal_nsq hf]
    exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ 2) y
  simp_rw [this]
  rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal, normed_lint, one_mul]

lemma mol_memLp (φ : ContDiffBump (0 : E3)) {f : E3 → ℂ} (hf : MemLp f 2 volume) : MemLp (mol φ f) 2 volume :=
  memLp_of_lint (mol_contDiff φ hf).continuous.aestronglyMeasurable (mol_lint φ hf)

lemma mol_nsq (φ : ContDiffBump (0 : E3)) {f : E3 → ℂ} (hf : MemLp f 2 volume) : nsq (mol φ f) ≤ nsq f :=
  nsq_le_of_lint (mol_contDiff φ hf).continuous.aestronglyMeasurable (nsq_nonneg f) (mol_lint φ hf)

lemma reflect_contDiff (φ : ContDiffBump (0 : E3)) (x : E3) : ContDiff ℝ 1 (fun t => φ.normed volume (x - t)) :=
  (φ.contDiff_normed (n := 1)).comp (contDiff_const.sub contDiff_id)

lemma reflect_supp (φ : ContDiffBump (0 : E3)) (x : E3) : HasCompactSupport (fun t => φ.normed volume (x - t)) :=
  φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2003.10731.lean#L903-L986
/-- The derivative of a mollification is the mollification of the weak derivative. -/
lemma mol_fderiv (φ : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) (x : E3) (a : Fin 3) :
    fderiv ℝ (mol φ f) x (ev a) = mol φ (g a) x := by
  have hl : LocallyIntegrable f volume := h.hf.locallyIntegrable (by norm_num)
  have hc1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed (n := 1)
  have h1 := φ.hasCompactSupport_normed.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hl hc1 x
  have e : (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] φ.normed volume) = mol φ f := by
    rw [convolution_flip, mol_eq_conv]
  rw [e] at h1
  rw [h1.fderiv, convolution_precompR_apply _ hl (φ.hasCompactSupport_normed.fderiv ℝ) (hc1.continuous_fderiv one_ne_zero)]
  have h2 := h.hw _ (reflect_contDiff φ x) (reflect_supp φ x) a
  rw [mol_eq]
  have h3 : ∀ z, fderiv ℝ (fun t => φ.normed volume (x - t)) z (ev a) = -(fderiv ℝ (φ.normed volume) (x - z) (ev a)) := by
    intro z
    have hρ : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (x - z)) (x - z) :=
      (hc1.differentiable one_ne_zero (x - z)).hasFDerivAt
    have hc := hρ.comp z ((hasFDerivAt_id z).const_sub x)
    have he : fderiv ℝ (fun t => φ.normed volume (x - t)) z
        = (fderiv ℝ (φ.normed volume) (x - z)).comp (-(ContinuousLinearMap.id ℝ E3)) := hc.fderiv
    rw [he]; simp
  have h4 : ∫ z, f z * (fderiv ℝ (fun t => φ.normed volume (x - t)) z (ev a) : ℂ)
      = -∫ z, fderiv ℝ (φ.normed volume) (x - z) (ev a) • f z := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [h3, Complex.real_smul]
    push_cast; ring
  rw [h4, neg_inj] at h2
  rw [← h2]
  rfl

/-- Smooth, compactly supported approximants with almost the same energy. -/
theorem approx {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) : ∃ (v : ℕ → E3 → ℂ) (C : ℝ), (∀ n, ContDiff ℝ 1 (v n)) ∧
    (∀ n, HasCompactSupport (v n)) ∧ (∀ n, nsq (v n) ≤ nsq f) ∧
    (∀ n, ∫ x, dsq (v n) x ≤ gsq g + C * ((n : ℝ) + 1)⁻¹) ∧
    ∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (f x)) := by
  let φ : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, by norm_num⟩
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨K, hK⟩ := (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have r0 : ∀ n, 0 < r n := fun n => by positivity
  have r1 : ∀ n, r n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let w : ℕ → E3 → ℂ := fun n => mol (φ n) f
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n => mol_contDiff (φ n) h.hf
  have hc1 : ∀ n, ContDiff ℝ 1 fun x : E3 => χ (r n • x) := fun n => hχ1.comp (contDiff_const_smul (r n))
  let v : ℕ → E3 → ℂ := fun n x => χ (r n • x) • w n x
  have hv1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hc1 n).smul (hw1 n)
  have hle : ∀ n x, ‖v n x‖ ≤ ‖w n x‖ := fun n x => by
    change ‖χ (r n • x) • w n x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  have hd : ∀ n x a, fderiv ℝ (v n) x (ev a) =
      χ (r n • x) • mol (φ n) (g a) x + (r n * fderiv ℝ χ (r n • x) (ev a)) • w n x := by
    intro n x a
    have d1 : HasFDerivAt (fun x : E3 => χ (r n • x)) (r n • fderiv ℝ χ (r n • x)) x := by
      have h := ((hχ1.differentiable one_ne_zero (r n • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (r n))
      have e : r n • fderiv ℝ χ (r n • x) =
          (fderiv ℝ χ (r n • x)).comp (r n • ContinuousLinearMap.id ℝ E3) := by
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
      rw [e]
      exact h
    have d2 : HasFDerivAt (w n) (fderiv ℝ (w n) x) x := ((hw1 n).differentiable one_ne_zero x).hasFDerivAt
    have d3 : HasFDerivAt (v n) _ x := d1.smul d2
    rw [d3.fderiv, ← mol_fderiv (φ n) h x a]
    simp [w]
  have hpt : ∀ n x, dsq (v n) x ≤ (1 + r n) * ∑ a, ‖mol (φ n) (g a) x‖ ^ 2 + 6 * K ^ 2 * r n * ‖w n x‖ ^ 2 := by
    intro n x
    have h1 : ∀ a : Fin 3, ‖fderiv ℝ (v n) x (ev a)‖ ^ 2 ≤ (1 + r n) * ‖mol (φ n) (g a) x‖ ^ 2 + 2 * K ^ 2 * r n * ‖w n x‖ ^ 2 := by
      intro a
      have hb : ‖fderiv ℝ (v n) x (ev a)‖ ≤ ‖mol (φ n) (g a) x‖ + r n * (K * ‖w n x‖) := by
        rw [hd n x a]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
        · rw [norm_smul, norm_mul, Real.norm_of_nonneg (r0 n).le, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (r0 n).le
          refine ((fderiv ℝ χ (r n • x)).le_opNorm _).trans ?_
          rw [EuclideanSpace.norm_single, norm_one, mul_one]
          exact hK _
      set m := ‖mol (φ n) (g a) x‖
      set t := K * ‖w n x‖
      have e : 2 * K ^ 2 * r n * ‖w n x‖ ^ 2 = 2 * r n * t ^ 2 := by simp only [t]; ring
      rw [e]
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      nlinarith [mul_nonneg (r0 n).le (sq_nonneg (m - t)), mul_nonneg (mul_nonneg (r0 n).le (sub_nonneg.mpr (r1 n))) (sq_nonneg t)]
    calc dsq (v n) x ≤ ∑ a : Fin 3, ((1 + r n) * ‖mol (φ n) (g a) x‖ ^ 2 + 2 * K ^ 2 * r n * ‖w n x‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  refine ⟨v, gsq g + 6 * K ^ 2 * nsq f, hv1, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · exact (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r n) (r0 n).ne')).smul_right
  · refine le_trans ?_ (mol_nsq (φ n) h.hf)
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) (sq_int (mol_memLp (φ n) h.hf)) ?_
    exact Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (hle n x) 2
  · have i1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun x => ‖mol (φ n) (g a) x‖ ^ 2) volume :=
      fun a _ => sq_int (mol_memLp (φ n) (h.hg a))
    have i2 : Integrable (fun x => ‖w n x‖ ^ 2) volume := sq_int (mol_memLp (φ n) h.hf)
    calc ∫ x, dsq (v n) x ≤ ∫ x, ((1 + r n) * ∑ a, ‖mol (φ n) (g a) x‖ ^ 2 + 6 * K ^ 2 * r n * ‖w n x‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall (dsq_nonneg _))
            (((integrable_finsetSum _ i1).const_mul _).add (i2.const_mul _)) (Eventually.of_forall (hpt n))
      _ = (1 + r n) * ∑ a, nsq (mol (φ n) (g a)) + 6 * K ^ 2 * r n * nsq (w n) := by
          rw [integral_add ((integrable_finsetSum _ i1).const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul, integral_finsetSum _ i1]
          rfl
      _ ≤ (1 + r n) * gsq g + 6 * K ^ 2 * r n * nsq f := by
          have := r0 n
          have a1 : ∑ a, nsq (mol (φ n) (g a)) ≤ gsq g := Finset.sum_le_sum fun a _ => mol_nsq (φ n) (h.hg a)
          have a2 : nsq (w n) ≤ nsq f := mol_nsq (φ n) h.hf
          gcongr
      _ = _ := by simp only [r]; ring
  · have ho : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
      have : (fun n => (φ n).rOut) = fun n => 2 * r n := by
        funext n; change 2 / ((n : ℝ) + 1) = _; rw [div_eq_mul_inv]
      rw [this]; simpa using hrt.const_mul 2
    have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure E3)) (φ := φ) (K := 2) ho
      (Eventually.of_forall fun n => by
        change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1)); rw [mul_one_div]) (h.hf.locallyIntegrable (by norm_num))
    filter_upwards [ha] with x hx
    have hc : Tendsto (fun n => χ (r n • x)) atTop (𝓝 1) := by
      have h0 : χ ((0 : ℝ) • x) = 1 := by
        rw [zero_smul]; exact χ.one_of_mem_closedBall (by simp [χ])
      rw [← h0]
      exact (χ.continuous.tendsto _).comp (hrt.smul_const x)
    have := hc.smul hx
    rw [one_smul] at this
    exact this

lemma prob_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {k : ℝ → ℂ} (hk : AEStronglyMeasurable k μ) :
    ‖∫ t, k t ∂μ‖ₑ ^ 2 ≤ ∫⁻ t, ‖k t‖ₑ ^ 2 ∂μ := by
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun t => ‖k t‖ₑ) (g := fun _ => 1)
    hk.enorm aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h2
  have h1 := (enorm_integral_le_lintegral_enorm k).trans h2
  calc ‖∫ t, k t ∂μ‖ₑ ^ 2 ≤ ((∫⁻ t, ‖k t‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' h1 2
    _ = ∫⁻ t, ‖k t‖ₑ ^ (2 : ℝ) ∂μ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ = _ := by simp

lemma fderiv_sq_le (v : E3 → ℂ) (z y : E3) : ‖fderiv ℝ v z y‖ ^ 2 ≤ ‖y‖ ^ 2 * dsq v z := by
  have hy : y = ∑ a : Fin 3, y a • ev a := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ‖fderiv ℝ v z y‖ ≤ ∑ a : Fin 3, |y a| * ‖fderiv ℝ v z (ev a)‖ := by
    conv_lhs => rw [hy, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  calc ‖fderiv ℝ v z y‖ ^ 2 ≤ (∑ a : Fin 3, |y a| * ‖fderiv ℝ v z (ev a)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ a : Fin 3, |y a| ^ 2) * ∑ a : Fin 3, ‖fderiv ℝ v z (ev a)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]; simp only [sq_abs]; rfl

lemma dsq_continuous {v : E3 → ℂ} (hv : ContDiff ℝ 1 v) : Continuous (dsq v) :=
  continuous_finsetSum _ fun a _ => ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2

lemma dsq_integrable {v : E3 → ℂ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) : Integrable (dsq v) volume := by
  refine (dsq_continuous hv).integrable_of_hasCompactSupport ?_
  refine (hc.fderiv ℝ).mono' fun x hx => subset_tsupport _ ?_
  rw [Function.mem_support] at hx ⊢
  intro h0; exact hx (by simp [dsq, h0])

lemma shift_smooth {v : E3 → ℂ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (y : E3) :
    ∫⁻ x, ‖v x - v (x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖y‖ ^ 2 * ∫ x, dsq v x) := by
  haveI : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hc1 : Continuous fun z : E3 × ℝ => dsq v (z.1 - y + z.2 • y) := (dsq_continuous hv).comp (by fun_prop)
  have key : ∀ x, ‖v x - v (x - y)‖ₑ ^ 2 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖y‖ ^ 2 * dsq v (x - y + t • y)) := by
    intro x
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => v (x - y + t • y)) (fderiv ℝ v (x - y + t • y) y) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => x - y + t • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add (x - y)
      exact ((hv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t h1
    have hct : Continuous fun t : ℝ => fderiv ℝ v (x - y + t • y) y :=
      ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hct.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at h2
    have e : v x - v (x - y) = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ v (x - y + t • y) y := by rw [h2]; simp
    rw [e]
    refine (prob_sq hct.aestronglyMeasurable).trans (lintegral_mono fun t => ?_)
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (fderiv_sq_le _ _ _)
  calc ∫⁻ x, ‖v x - v (x - y)‖ₑ ^ 2 ≤ ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖y‖ ^ 2 * dsq v (x - y + t • y)) := lintegral_mono key
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (‖y‖ ^ 2 * dsq v (x - y + t • y)) :=
        lintegral_lintegral_swap ((continuous_const.mul hc1).measurable.ennreal_ofReal.aemeasurable)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖y‖ ^ 2 * ∫ x, dsq v x) := by
        refine lintegral_congr fun t => ?_
        have e : ∀ x : E3, x - y + t • y = x + (t • y - y) := fun x => by abel
        simp_rw [e]
        rw [lintegral_add_right_eq_self (fun x => ENNReal.ofReal (‖y‖ ^ 2 * dsq v x)) (t • y - y), ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal ((dsq_integrable hv hc).const_mul _)
            (Eventually.of_forall fun x => mul_nonneg (by positivity) (dsq_nonneg v x))]
    _ = _ := by simp

/-- Translations are Lipschitz in `L²` on `H¹`. -/
theorem shift_bound {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) (y : E3) :
    ∫⁻ x, ‖f x - f (x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖y‖ ^ 2 * gsq g) := by
  obtain ⟨v, C, v1, v2, v3, v4, v5⟩ := approx h
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (‖y‖ ^ 2 * (gsq g + C * ((n : ℝ) + 1)⁻¹))) atTop (𝓝 (ENNReal.ofReal (‖y‖ ^ 2 * gsq g))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using ((hr.const_mul C).const_add (gsq g)).const_mul (‖y‖ ^ 2)
  have v6 : ∀ᵐ x, Tendsto (fun n => v n (x - y)) atTop (𝓝 (f (x - y))) :=
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae v5
  calc ∫⁻ x, ‖f x - f (x - y)‖ₑ ^ 2 = ∫⁻ x, liminf (fun n => ‖v n x - v n (x - y)‖ₑ ^ 2) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [v5, v6] with x h1 h2
        exact (((ENNReal.continuous_pow 2).tendsto _).comp (h1.sub h2).enorm).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ‖v n x - v n (x - y)‖ₑ ^ 2) atTop := by
        refine lintegral_liminf_le fun n => ?_
        have := (v1 n).continuous
        exact (Continuous.measurable (by fun_prop : Continuous fun x => v n x - v n (x - y))).enorm.pow_const 2
    _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (‖y‖ ^ 2 * (gsq g + C * ((n : ℝ) + 1)⁻¹))) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => (shift_smooth (v1 n) (v2 n) y).trans ?_)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (v4 n) (by positivity))
    _ = _ := hlim.liminf_eq

/-- A mollification is close in `L²`, uniformly on bounded sets of `H¹`. -/
theorem mol_err (φ : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) :
    MemLp (fun x => f x - mol φ f x) 2 volume ∧ nsq (fun x => f x - mol φ f x) ≤ φ.rOut ^ 2 * gsq g := by
  have hm : MemLp (fun x => f x - mol φ f x) 2 volume := h.hf.sub (mol_memLp φ h.hf)
  refine ⟨hm, nsq_le_of_lint hm.1 (mul_nonneg (sq_nonneg _) (gsq_nonneg g)) ?_⟩
  have hl : LocallyIntegrable f volume := h.hf.locallyIntegrable (by norm_num)
  have e : ∀ x, f x - mol φ f x = ∫ y, φ.normed volume y • (fun z : E3 × E3 => f z.1 - f (z.1 - z.2)) (x, y) := by
    intro x
    have i1 : Integrable (fun y => φ.normed volume y • f (x - y)) volume :=
      (φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hl x)
    have i2 : Integrable (fun y => φ.normed volume y • f x) volume := φ.integrable_normed.smul_const _
    simp only [smul_sub]
    rw [integral_sub i2 i1, integral_smul_const, φ.integral_normed, one_smul]
    rfl
  simp_rw [e]
  refine (avg_sq φ.nonneg_normed φ.continuous_normed.measurable (normed_lint φ)
    ((h.hf.1.comp_fst (ν := volume)).sub (shift_meas h.hf.1))).trans ?_
  calc ∫⁻ y, ENNReal.ofReal (φ.normed volume y) * ∫⁻ x, ‖f x - f (x - y)‖ₑ ^ 2
      ≤ ∫⁻ y, ENNReal.ofReal (φ.normed volume y) * ENNReal.ofReal (φ.rOut ^ 2 * gsq g) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Function.support (φ.normed volume)
        · refine mul_le_mul_right ((shift_bound h y).trans (ENNReal.ofReal_le_ofReal ?_)) _
          rw [φ.support_normed_eq, mem_ball_zero_iff] at hy
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) (gsq_nonneg g)
        · rw [Function.notMem_support] at hy
          simp [hy]
    _ = _ := by rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal, normed_lint, one_mul]

lemma test_int {f : E3 → ℂ} (hf : MemLp f 2 volume) {ψ : E3 → ℝ} (h1 : Continuous ψ) (h2 : HasCompactSupport ψ) :
    MemLp (fun x => (ψ x : ℂ)) 2 volume ∧ Integrable (fun x => f x * (ψ x : ℂ)) volume := by
  have hm : MemLp (fun x => (ψ x : ℂ)) 2 volume := (h1.memLp_of_hasCompactSupport h2).ofReal
  exact ⟨hm, hf.integrable_mul hm⟩

lemma dtest {ψ : E3 → ℝ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) (a : Fin 3) :
    Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single a 1)) ∧ HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single a 1) := by
  refine ⟨(h1.continuous_fderiv one_ne_zero).clm_apply continuous_const, ?_⟩
  refine (h2.fderiv ℝ).mono' fun x hx => subset_tsupport _ ?_
  rw [Function.mem_support] at hx ⊢
  intro h0; exact hx (by simp [h0])

/-- The weak gradient is unique, so `dirichlet` is the squared norm of any weak gradient. -/
theorem dirichlet_eq {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) : dirichlet f = gsq g := by
  have hs : {e | ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g ∧ e = ∑ a, ∫ x, ‖g a x‖ ^ 2} = {gsq g} := by
    ext e
    constructor
    · rintro ⟨g', h1, h2, rfl⟩
      refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
      have : ∀ᵐ x, g' a x = g a x := by
        refine ae_eq_of_integral_contDiff_smul_eq ((h1 a).locallyIntegrable (by norm_num)) ((h.hg a).locallyIntegrable (by norm_num)) ?_
        intro ψ p1 p2
        have q1 := h2 ψ (p1.of_le (by simp)) p2 a
        have q2 := h.hw ψ (p1.of_le (by simp)) p2 a
        rw [q1, neg_inj] at q2
        simpa only [Complex.real_smul, mul_comm] using q2
      filter_upwards [this] with x hx
      rw [hx]
    · rintro rfl
      exact ⟨g, h.hg, h.hw, rfl⟩
  rw [dirichlet, hs, csInf_singleton]

/-- `H¹` is a vector space. -/
lemma W.add_mul {f f' : E3 → ℂ} {g g' : Fin 3 → E3 → ℂ} (h : W f g) (h' : W f' g') (c : ℂ) :
    W (fun x => f x + c * f' x) (fun a x => g a x + c * g' a x) := by
  refine ⟨h.hf.add (h'.hf.const_mul c), fun a => (h.hg a).add ((h'.hg a).const_mul c), fun ψ h1 h2 a => ?_⟩
  obtain ⟨d1, d2⟩ := dtest h1 h2 a
  have e1 : ∀ x, (f x + c * f' x) * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) =
      f x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ) + c * (f' x * (fderiv ℝ ψ x (EuclideanSpace.single a 1) : ℂ)) := fun x => by ring
  have e2 : ∀ x, (g a x + c * g' a x) * (ψ x : ℂ) = g a x * (ψ x : ℂ) + c * (g' a x * (ψ x : ℂ)) := fun x => by ring
  simp_rw [e1, e2]
  rw [integral_add (test_int h.hf d1 d2).2 ((test_int h'.hf d1 d2).2.const_mul c),
    integral_add (test_int (h.hg a) h1.continuous h2).2 ((test_int (h'.hg a) h1.continuous h2).2.const_mul c),
    integral_const_mul, integral_const_mul, h.hw ψ h1 h2 a, h'.hw ψ h1 h2 a]
  ring

lemma int3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (r s t : ℝ) : Integrable (fun x => r * a x + s * b x + t * c x) μ ∧
      ∫ x, (r * a x + s * b x + t * c x) ∂μ = r * ∫ x, a x ∂μ + s * ∫ x, b x ∂μ + t * ∫ x, c x ∂μ := by
  have h1 : Integrable (fun x => r * a x + s * b x) μ := (ha.const_mul r).add (hb.const_mul s)
  refine ⟨h1.add (hc.const_mul t), ?_⟩
  rw [integral_add h1 (hc.const_mul t), integral_add (ha.const_mul r) (hb.const_mul s), integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- Bounded sequences in a separable Hilbert space have weakly convergent subsequences. -/
lemma weak_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (x : ℕ → H) (M : ℝ) (hx : ∀ n, ‖x n‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y : H) (L : ℝ),
      Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 L) ∧ ‖y‖ ≤ L ∧ ∀ z, Tendsto (fun n => inner ℂ (x (φ n)) z) atTop (𝓝 (inner ℂ y z)) := by
  obtain ⟨L, -, φ₁, h1, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq (x := fun n => ‖x n‖) fun n => ⟨norm_nonneg _, hx n⟩
  let T : ℕ → WeakDual ℂ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (x (φ₁ n)))
  have hT : ∀ n, T n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) M := fun n => by
    simp only [T, mem_preimage, mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℂ H (x (φ₁ n))‖ ≤ M
    rw [LinearIsometryEquiv.norm_map]; exact hx _
  obtain ⟨ℓ, -, φ₂, h3, h4⟩ := WeakDual.isSeqCompact_closedBall ℂ H (0 : StrongDual ℂ H) M hT
  let y : H := (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual ℓ)
  have hy : ∀ z, Tendsto (fun n => inner ℂ (x (φ₁ (φ₂ n))) z) atTop (𝓝 (inner ℂ y z)) := by
    intro z
    have h5 := ((WeakDual.eval_continuous z).tendsto ℓ).comp h4
    have e : inner ℂ y z = ℓ z := by
      simp only [y]
      rw [InnerProductSpace.toDual_symm_apply]; rfl
    rw [e]
    exact h5
  have hL : Tendsto (fun n => ‖x (φ₁ (φ₂ n))‖) atTop (𝓝 L) := h2.comp h3.tendsto_atTop
  refine ⟨φ₁ ∘ φ₂, h1.comp h3, y, L, hL, ?_, hy⟩
  have L0 : 0 ≤ L := ge_of_tendsto' hL fun _ => norm_nonneg _
  have h6 : ‖inner ℂ y y‖ ≤ L * ‖y‖ :=
    le_of_tendsto_of_tendsto' (hy y).norm (hL.mul_const ‖y‖) fun n => norm_inner_le_norm _ _
  rw [inner_self_eq_norm_sq_to_K] at h6
  have h7 : ‖y‖ * ‖y‖ ≤ L * ‖y‖ := by
    refine le_trans (le_of_eq ?_) h6
    simp [sq]
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; exact L0
  · exact le_of_mul_le_mul_right h7 h0

lemma norm_toLp_sq {f : E3 → ℂ} (hf : MemLp f 2 volume) : ‖hf.toLp f‖ ^ 2 = nsq f := by
  have h1 : ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ENNReal.ofReal (nsq f) := by
    rw [ofReal_nsq hf, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.2.ne]
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (p := 2) (by norm_num)
    simpa using this
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (nsq_nonneg f)).mp h1

lemma inner_toLp {f h : E3 → ℂ} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) :
    inner ℂ (hf.toLp f) (hh.toLp h) = ∫ x, h x * star (f x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- Weak sequential compactness in `L²`. -/
lemma weak_L2 (f : ℕ → E3 → ℂ) (hf : ∀ n, MemLp (f n) 2 volume) (M : ℝ) (hM : ∀ n, nsq (f n) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (u : E3 → ℂ) (L : ℝ), MemLp u 2 volume ∧ Tendsto (fun n => nsq (f (φ n))) atTop (𝓝 L) ∧ nsq u ≤ L ∧
      ∀ h, MemLp h 2 volume → Tendsto (fun n => ∫ x, f (φ n) x * h x) atTop (𝓝 (∫ x, u x * h x)) := by
  have hb : ∀ n, ‖(hf n).toLp (f n)‖ ≤ Real.sqrt M := fun n => Real.le_sqrt_of_sq_le (by rw [norm_toLp_sq]; exact hM n)
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨φ, h1, y, L, h2, h3, h4⟩ := weak_sub (fun n => (hf n).toLp (f n)) _ hb
  have hy : MemLp (y : E3 → ℂ) 2 volume := Lp.memLp y
  have ey : hy.toLp (y : E3 → ℂ) = y := Lp.toLp_coeFn y hy
  refine ⟨φ, h1, y, L ^ 2, hy, ?_, ?_, fun h hh => ?_⟩
  · simpa only [norm_toLp_sq] using h2.pow 2
  · rw [← norm_toLp_sq hy, ey]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  · have hs : MemLp (fun x => star (h x)) 2 volume := hh.star
    have h5 := h4 (hs.toLp _)
    rw [← ey] at h5
    simp only [inner_toLp] at h5
    have h6 := (Complex.continuous_conj.tendsto _).comp h5
    have e : ∀ k : E3 → ℂ, (starRingEnd ℂ) (∫ x, star (h x) * star (k x)) = ∫ x, k x * h x := fun k => by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [mul_comm]
    simpa only [Function.comp_def, e] using h6

/-- Weak sequential compactness in `H¹`. -/
theorem weak_W (f : ℕ → E3 → ℂ) (g : ℕ → Fin 3 → E3 → ℂ) (h : ∀ n, W (f n) (g n)) (M : ℝ) (hF : ∀ n, nsq (f n) ≤ M)
    (hG : ∀ n, gsq (g n) ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (u : E3 → ℂ) (k : Fin 3 → E3 → ℂ), W u k ∧
      (∃ L, Tendsto (fun n => nsq (f (φ n))) atTop (𝓝 L) ∧ nsq u ≤ L) ∧
      (∃ L, Tendsto (fun n => gsq (g (φ n))) atTop (𝓝 L) ∧ gsq k ≤ L) ∧
      ∀ h, MemLp h 2 volume → Tendsto (fun n => ∫ x, f (φ n) x * h x) atTop (𝓝 (∫ x, u x * h x)) := by
  have hGa : ∀ a n, nsq (g n a) ≤ M := fun a n =>
    (Finset.single_le_sum (f := fun a => nsq (g n a)) (fun _ _ => nsq_nonneg _) (Finset.mem_univ a)).trans (hG n)
  obtain ⟨φ, p1, u, L, p2, p3, p4, p5⟩ := weak_L2 f (fun n => (h n).hf) M hF
  obtain ⟨φ0, q1, u0, L0, q2, q3, q4, q5⟩ := weak_L2 (fun n => g (φ n) 0) (fun n => (h _).hg 0) M fun n => hGa 0 _
  obtain ⟨φ1, r1, u1, L1, r2, r3, r4, r5⟩ := weak_L2 (fun n => g (φ (φ0 n)) 1) (fun n => (h _).hg 1) M fun n => hGa 1 _
  obtain ⟨φ2, s1, u2, L2, s2, s3, s4, s5⟩ := weak_L2 (fun n => g (φ (φ0 (φ1 n))) 2) (fun n => (h _).hg 2) M fun n => hGa 2 _
  have t0 := s1.tendsto_atTop
  have t1 := r1.tendsto_atTop.comp t0
  have t2 := q1.tendsto_atTop.comp t1
  let k : Fin 3 → E3 → ℂ := ![u0, u1, u2]
  let Lk : Fin 3 → ℝ := ![L0, L1, L2]
  have k1 : ∀ a, MemLp (k a) 2 volume := by
    intro a; fin_cases a
    exacts [q2, r2, s2]
  have k2 : ∀ a, Tendsto (fun n => nsq (g (φ (φ0 (φ1 (φ2 n)))) a)) atTop (𝓝 (Lk a)) := by
    intro a; fin_cases a
    exacts [q3.comp t1, r3.comp t0, s3]
  have k3 : ∀ a, nsq (k a) ≤ Lk a := by
    intro a; fin_cases a
    exacts [q4, r4, s4]
  have k4 : ∀ a, ∀ h, MemLp h 2 volume → Tendsto (fun n => ∫ x, g (φ (φ0 (φ1 (φ2 n)))) a x * h x) atTop (𝓝 (∫ x, k a x * h x)) := by
    intro a h hh; fin_cases a
    exacts [(q5 h hh).comp t1, (r5 h hh).comp t0, s5 h hh]
  have k5 : ∀ h, MemLp h 2 volume → Tendsto (fun n => ∫ x, f (φ (φ0 (φ1 (φ2 n)))) x * h x) atTop (𝓝 (∫ x, u x * h x)) :=
    fun h hh => (p5 h hh).comp t2
  refine ⟨φ ∘ φ0 ∘ φ1 ∘ φ2, p1.comp (q1.comp (r1.comp s1)), u, k, ⟨p2, k1, fun ψ h1 h2 a => ?_⟩, ⟨L, p3.comp t2, p4⟩,
    ⟨∑ a, Lk a, tendsto_finsetSum _ fun a _ => k2 a, Finset.sum_le_sum fun a _ => k3 a⟩, k5⟩
  obtain ⟨d1, d2⟩ := dtest h1 h2 a
  have l1 := k5 _ (test_int p2 d1 d2).1
  have l2 := (k4 a _ (test_int p2 h1.continuous h2).1).neg
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  exact ((h _).hw ψ h1 h2 a).symm

/-- A positive integrable weight. -/
noncomputable def wt (x : E3) : ℝ := (1 + ‖x‖) ^ (-4 : ℝ)

lemma wt_pos (x : E3) : 0 < wt x := Real.rpow_pos_of_pos (by positivity) _

lemma wt_le (x : E3) : wt x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)

lemma wt_int : Integrable wt volume := integrable_one_add_norm (by simp; norm_num)

lemma wt_cont : Continuous wt :=
  Continuous.rpow_const (f := fun x : E3 => 1 + ‖x‖) (by fun_prop) fun x => Or.inl (by positivity)

/-- Local strong convergence: a sequence bounded in `H¹` and weakly null is null in a weighted `L²`. -/
theorem loc_strong (q : ℕ → E3 → ℂ) (g : ℕ → Fin 3 → E3 → ℂ) (h : ∀ n, W (q n) (g n)) (M : ℝ) (hF : ∀ n, nsq (q n) ≤ M)
    (hG : ∀ n, gsq (g n) ≤ M) (hw : ∀ k, MemLp k 2 volume → Tendsto (fun n => ∫ x, q n x * k x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖q n x‖ ^ 2 * wt x) atTop (𝓝 0) := by
  have M0 : 0 ≤ M := (nsq_nonneg _).trans (hF 0)
  have iq : ∀ {u : E3 → ℂ}, MemLp u 2 volume → Integrable (fun x => ‖u x‖ ^ 2 * wt x) volume := fun {u} hu =>
    (sq_int hu).mono' ((sq_int hu).1.mul wt_cont.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (wt_pos x).le)]
      exact mul_le_of_le_one_right (by positivity) (wt_le x))
  -- a mollified weakly null sequence is null
  have hm : ∀ φ : ContDiffBump (0 : E3), Tendsto (fun n => ∫ x, ‖mol φ (q n) x‖ ^ 2 * wt x) atTop (𝓝 0) := by
    intro φ
    have p1 : ∀ x, MemLp (fun z => (φ.normed volume (x - z) : ℂ)) 2 volume := fun x =>
      (test_int (h 0).hf (reflect_contDiff φ x).continuous (reflect_supp φ x)).1
    have p2 : ∀ x, Tendsto (fun n => mol φ (q n) x) atTop (𝓝 0) := fun x => by
      simp only [mol_eq]
      exact hw _ (p1 x)
    obtain ⟨S, hS⟩ := (φ.continuous_normed (μ := (volume : Measure E3))).bounded_above_of_compact_support φ.hasCompactSupport_normed
    have p3 : ∀ n x, ‖mol φ (q n) x‖ ^ 2 ≤ S * M := by
      intro n x
      have a1 : ‖mol φ (q n) x‖ ^ 2 ≤ ∫ y, φ.normed volume y * ‖q n (x - y)‖ ^ 2 := by
        have hη : ∫⁻ y, ENNReal.ofReal (φ.normed volume y) = 1 := normed_lint φ
        have b0 : Integrable (fun y => ‖q n (x - y)‖ ^ 2) volume := (sq_int (h n).hf).comp_sub_left x
        have b1 : Integrable (fun y => φ.normed volume y * ‖q n (x - y)‖ ^ 2) volume :=
          b0.bdd_mul φ.continuous_normed.aestronglyMeasurable (Eventually.of_forall hS)
        have b2 : Integrable (fun y => φ.normed volume y • q n (x - y)) volume :=
          φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed
            ((h n).hf.locallyIntegrable (by norm_num)) x
        have b3 : Integrable (fun y => φ.normed volume y * ‖q n (x - y)‖) volume :=
          b2.norm.congr (Eventually.of_forall fun y => by
            change ‖φ.normed volume y • q n (x - y)‖ = _
            rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)])
        set I := ∫ y, φ.normed volume y * ‖q n (x - y)‖
        have b4 : ‖mol φ (q n) x‖ ≤ I := by
          refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
          change ‖φ.normed volume y • q n (x - y)‖ = _
          rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
        have b5 : 0 ≤ ∫ y, φ.normed volume y * (‖q n (x - y)‖ - I) ^ 2 :=
          integral_nonneg fun y => mul_nonneg (φ.nonneg_normed y) (sq_nonneg _)
        have b6 : ∫ y, φ.normed volume y * (‖q n (x - y)‖ - I) ^ 2 = (∫ y, φ.normed volume y * ‖q n (x - y)‖ ^ 2) - 2 * I * I + I ^ 2 := by
          have c : ∀ y, φ.normed volume y * (‖q n (x - y)‖ - I) ^ 2 =
              1 * (φ.normed volume y * ‖q n (x - y)‖ ^ 2) + (-(2 * I)) * (φ.normed volume y * ‖q n (x - y)‖) + I ^ 2 * φ.normed volume y := fun y => by ring
          simp_rw [c]
          rw [(int3 b1 b3 φ.integrable_normed _ _ _).2, φ.integral_normed]
          change _ + -(2 * I) * I + _ = _
          ring
        have b7 : ‖mol φ (q n) x‖ ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b4 2
        nlinarith
      refine a1.trans ?_
      calc ∫ y, φ.normed volume y * ‖q n (x - y)‖ ^ 2 ≤ ∫ y, S * ‖q n (x - y)‖ ^ 2 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (φ.nonneg_normed y) (by positivity))
              (((sq_int (h n).hf).comp_sub_left x).const_mul S) (Eventually.of_forall fun y => ?_)
            exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hS y)) (by positivity)
        _ = S * nsq (q n) := by
            rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖q n y‖ ^ 2) volume x]; rfl
        _ ≤ S * M := mul_le_mul_of_nonneg_left (hF n) ((norm_nonneg _).trans (hS 0))
    have p4 := tendsto_integral_of_dominated_convergence (μ := volume) (F := fun n x => ‖mol φ (q n) x‖ ^ 2 * wt x) (f := fun _ => 0)
      (fun x => S * M * wt x) (fun n => (iq (mol_memLp φ (h n).hf)).1) (wt_int.const_mul _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (wt_pos x).le)]
        exact mul_le_mul_of_nonneg_right (p3 n x) (wt_pos x).le)
      (Eventually.of_forall fun x => by simpa using ((p2 x).norm.pow 2).mul_const (wt x))
    simpa using p4
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose the scale of the mollifier
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * (ρ ^ 2 * M) < ε / 2 := by
    refine ⟨Real.sqrt (ε / (8 * (M + 1))), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    have : ε / (8 * (M + 1)) * M ≤ ε / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  let φ : ContDiffBump (0 : E3) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hm φ) (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have z1 : 0 ≤ ∫ x, ‖mol φ (q n) x‖ ^ 2 * wt x := integral_nonneg fun x => mul_nonneg (by positivity) (wt_pos x).le
  have z2 : 0 ≤ ∫ x, ‖q n x‖ ^ 2 * wt x := integral_nonneg fun x => mul_nonneg (by positivity) (wt_pos x).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg z1] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg z2]
  obtain ⟨e1, e2⟩ := mol_err φ (h n)
  have h2 : ∫ x, ‖q n x‖ ^ 2 * wt x ≤ 2 * nsq (fun x => q n x - mol φ (q n) x) + 2 * ∫ x, ‖mol φ (q n) x‖ ^ 2 * wt x := by
    rw [nsq, ← integral_const_mul, ← integral_const_mul, ← integral_add ((sq_int e1).const_mul 2) ((iq (mol_memLp φ (h n).hf)).const_mul 2)]
    refine integral_mono (iq (h n).hf) (((sq_int e1).const_mul 2).add ((iq (mol_memLp φ (h n).hf)).const_mul 2)) fun x => ?_
    have c1 : ‖q n x‖ ≤ ‖q n x - mol φ (q n) x‖ + ‖mol φ (q n) x‖ := by
      simpa using norm_add_le (q n x - mol φ (q n) x) (mol φ (q n) x)
    have c2 : ‖q n x‖ ^ 2 ≤ 2 * ‖q n x - mol φ (q n) x‖ ^ 2 + 2 * ‖mol φ (q n) x‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) c1 2).trans ?_
      nlinarith [sq_nonneg (‖q n x - mol φ (q n) x‖ - ‖mol φ (q n) x‖)]
    have w0 := (wt_pos x).le
    have w1 := wt_le x
    calc ‖q n x‖ ^ 2 * wt x ≤ (2 * ‖q n x - mol φ (q n) x‖ ^ 2 + 2 * ‖mol φ (q n) x‖ ^ 2) * wt x := mul_le_mul_of_nonneg_right c2 w0
      _ ≤ 2 * ‖q n x - mol φ (q n) x‖ ^ 2 + 2 * (‖mol φ (q n) x‖ ^ 2 * wt x) := by
          nlinarith [mul_le_of_le_one_right (sq_nonneg ‖q n x - mol φ (q n) x‖) w1]
  have h3 : nsq (fun x => q n x - mol φ (q n) x) ≤ ρ ^ 2 * M := e2.trans (mul_le_mul_of_nonneg_left (hG n) (sq_nonneg ρ))
  linarith

/-- A subsequence converges almost everywhere. -/
theorem ae_sub (q : ℕ → E3 → ℂ) (hq : ∀ n, MemLp (q n) 2 volume)
    (hl : Tendsto (fun n => ∫ x, ‖q n x‖ ^ 2 * wt x) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, Tendsto (fun n => q (φ n) x) atTop (𝓝 0) := by
  have iq : ∀ n, Integrable (fun x => ‖q n x‖ ^ 2 * wt x) volume := fun n =>
    (sq_int (hq n)).mono' ((sq_int (hq n)).1.mul wt_cont.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (wt_pos x).le)]
      exact mul_le_of_le_one_right (by positivity) (wt_le x))
  have h1 : Tendsto (fun n => eLpNorm ((fun x => ‖q n x‖ ^ 2 * wt x) - fun _ => 0) 1 volume) atTop (𝓝 0) := by
    have e : ∀ n, eLpNorm ((fun x => ‖q n x‖ ^ 2 * wt x) - fun _ => 0) 1 volume = ENNReal.ofReal (∫ x, ‖q n x‖ ^ 2 * wt x) := by
      intro n
      have : ((fun x => ‖q n x‖ ^ 2 * wt x) - fun _ => 0) = fun x => ‖q n x‖ ^ 2 * wt x := by funext x; simp
      rw [this, eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal (iq n)
        (Eventually.of_forall fun x => mul_nonneg (by positivity) (wt_pos x).le)]
      exact lintegral_congr fun x => Real.enorm_eq_ofReal (mul_nonneg (by positivity) (wt_pos x).le)
    simp_rw [e]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hl
  obtain ⟨φ, p1, p2⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (iq n).1) aestronglyMeasurable_const h1).exists_seq_tendsto_ae
  refine ⟨φ, p1, p2.mono fun x hx => ?_⟩
  have h2 : Tendsto (fun n => ‖q (φ n) x‖ ^ 2) atTop (𝓝 0) := by
    have := hx.mul_const (wt x)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ (wt_pos x).ne'] using this
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq] using h3

/-- A real valued function that agrees almost everywhere has the same weak gradient. -/
lemma W.congr {f f' : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) (e : f' =ᵐ[volume] f) : W f' g :=
  ⟨h.hf.ae_eq e.symm, h.hg, fun φ h1 h2 a => by
    rw [← h.hw φ h1 h2 a]
    exact integral_congr_ae (e.mono fun x hx => by simp only [hx])⟩

/-- The mass on a ball is controlled by the weighted mass. -/
lemma ball_wt {q : E3 → ℂ} (hq : MemLp q 2 volume) (r : ℝ) (hr : 0 ≤ r) :
    ∫ x in ball (0 : E3) r, ‖q x‖ ^ 2 ≤ (1 + r) ^ (4 : ℝ) * ∫ x, ‖q x‖ ^ 2 * wt x := by
  have i1 : Integrable (fun x => ‖q x‖ ^ 2 * wt x) volume :=
    (sq_int hq).mono' ((sq_int hq).1.mul wt_cont.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (wt_pos x).le)]
      exact mul_le_of_le_one_right (by positivity) (wt_le x))
  have p0 : (0 : ℝ) ≤ (1 + r) ^ (4 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (sq_int hq).integrableOn (i1.const_mul _).integrableOn measurableSet_ball fun x hx => ?_).trans
    (setIntegral_le_integral (i1.const_mul _) (Eventually.of_forall fun x => mul_nonneg p0 (mul_nonneg (by positivity) (wt_pos x).le)))
  have hx' : ‖x‖ < r := by simpa using hx
  have h1 : 1 ≤ (1 + r) ^ (4 : ℝ) * wt x := by
    have e : wt x = ((1 + ‖x‖) ^ (4 : ℝ))⁻¹ := Real.rpow_neg (by positivity) _
    have p1 : (0 : ℝ) < (1 + ‖x‖) ^ (4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [e, ← div_eq_mul_inv, one_le_div p1]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  calc ‖q x‖ ^ 2 = ‖q x‖ ^ 2 * 1 := (mul_one _).symm
    _ ≤ ‖q x‖ ^ 2 * ((1 + r) ^ (4 : ℝ) * wt x) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + r) ^ (4 : ℝ) * (‖q x‖ ^ 2 * wt x) := by ring

/-- Convergence of the masses on a set from convergence of the difference in `L²` on that set. -/
lemma mass_tendsto {S : Set E3} {w : ℕ → E3 → ℝ} {v : E3 → ℝ} (hw : ∀ n, MemLp (w n) 2 volume) (hv : MemLp v 2 volume)
    (h : Tendsto (fun n => ∫ x in S, (w n x - v x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in S, w n x ^ 2) atTop (𝓝 (∫ x in S, v x ^ 2)) := by
  have iv : Integrable (fun x => v x ^ 2) (volume.restrict S) := hv.integrable_sq.integrableOn
  have iw : ∀ n, Integrable (fun x => w n x ^ 2) (volume.restrict S) := fun n => (hw n).integrable_sq.integrableOn
  have id : ∀ n, Integrable (fun x => (w n x - v x) ^ 2) (volume.restrict S) := fun n => ((hw n).sub hv).integrable_sq.integrableOn
  have V0 : 0 ≤ ∫ x in S, v x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have key : ∀ δ : ℝ, 0 < δ → ∀ n, |(∫ x in S, w n x ^ 2) - ∫ x in S, v x ^ 2| ≤
      (1 + δ⁻¹) * (∫ x in S, (w n x - v x) ^ 2) + δ * ∫ x in S, v x ^ 2 := by
    intro δ hδ n
    rw [← integral_sub (iw n) iv, ← integral_const_mul, ← integral_const_mul, ← integral_add ((id n).const_mul _) (iv.const_mul _)]
    refine abs_integral_le_integral_abs.trans (integral_mono ((iw n).sub iv).abs (((id n).const_mul _).add (iv.const_mul _)) fun x => ?_)
    change |w n x ^ 2 - v x ^ 2| ≤ (1 + δ⁻¹) * (w n x - v x) ^ 2 + δ * v x ^ 2
    set a := w n x - v x
    have e : w n x ^ 2 - v x ^ 2 = a ^ 2 + 2 * (a * v x) := by simp only [a]; ring
    have h1 : 2 * |a * v x| ≤ δ⁻¹ * a ^ 2 + δ * v x ^ 2 := by
      have h2 : 0 ≤ δ⁻¹ * (|a| - δ * |v x|) ^ 2 := by positivity
      have h3 : δ⁻¹ * (|a| - δ * |v x|) ^ 2 = δ⁻¹ * |a| ^ 2 - 2 * (|a| * |v x|) + δ * |v x| ^ 2 := by
        field_simp
        ring
      rw [h3, sq_abs, sq_abs] at h2
      rw [abs_mul]; linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg a), abs_mul, abs_two]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set V := ∫ x in S, v x ^ 2
  have hδ : 0 < ε / (2 * (V + 1)) := by positivity
  have hd : ε / (2 * (V + 1)) * V ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set δ := ε / (2 * (V + 1))
  have h2 := h.const_mul (1 + δ⁻¹)
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h2.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have := key δ hδ n
  have := hN n hn
  linarith

theorem target : ∀ (m : ℝ), 0 < m → ∀ (u : ℕ → E3 → ℝ) (K : ℝ), (∀ j, Admissible (u j) ∧
      (∫ x, u j x ^ 2) = m ∧ dirichlet (fun x => (u j x : ℂ)) ≤ K) →
      ∃ (v : E3 → ℝ) (s : ℕ → ℕ), Admissible v ∧ StrictMono s ∧
        (∀ i : ℕ, Tendsto (fun j => ∫ x in ball (0 : E3) (i : ℝ), u (s j) x ^ 2)
          atTop (𝓝 (∫ x in ball (0 : E3) (i : ℝ), v x ^ 2))) ∧
        (∀ᵐ x, Tendsto (fun j => u (s j) x) atTop (𝓝 (v x))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          dirichlet (fun x => (v x : ℂ)) - ε < dirichlet (fun x => (u (s j) x : ℂ)) := by
  intro m _ u K hu
  have hg : ∀ j, ∃ g, W (fun x => (u j x : ℂ)) g := fun j => by
    obtain ⟨⟨-, h1, g, h2, h3⟩, -⟩ := hu j
    exact ⟨g, h1, h2, h3⟩
  choose g hW using hg
  have nu : ∀ j, nsq (fun x => (u j x : ℂ)) = m := fun j => by
    rw [← (hu j).2.1]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [sq_abs])
  have gu : ∀ j, gsq (g j) ≤ K := fun j => by rw [← dirichlet_eq (hW j)]; exact (hu j).2.2
  obtain ⟨φ, hφ, U, k, hU, ⟨L, hL, hUL⟩, ⟨G, hG, hkG⟩, hw⟩ := weak_W (fun j x => (u j x : ℂ)) g hW (max m K)
    (fun j => (nu j).le.trans (le_max_left _ _)) fun j => (gu j).trans (le_max_right _ _)
  -- the differences are weakly null and bounded
  let q : ℕ → E3 → ℂ := fun n x => (u (φ n) x : ℂ) + (-1) * U x
  let p : ℕ → Fin 3 → E3 → ℂ := fun n a x => g (φ n) a x + (-1) * k a x
  have hq : ∀ n, W (q n) (p n) := fun n => (hW (φ n)).add_mul hU (-1)
  have two : ∀ {f f' : E3 → ℂ}, MemLp f 2 volume → MemLp f' 2 volume →
      nsq (fun x => f x + (-1) * f' x) ≤ 2 * nsq f + 2 * nsq f' := by
    intro f f' h1 h2
    unfold nsq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((sq_int h1).const_mul _) ((sq_int h2).const_mul _)]
    refine integral_mono (sq_int (h1.add (h2.const_mul (-1)))) (((sq_int h1).const_mul _).add ((sq_int h2).const_mul _)) fun x => ?_
    change ‖f x + (-1) * f' x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖f' x‖ ^ 2
    have h3 : ‖f x + (-1) * f' x‖ ≤ ‖f x‖ + ‖f' x‖ := (norm_add_le _ _).trans (by simp)
    nlinarith [norm_nonneg (f x + (-1) * f' x), sq_nonneg (‖f x‖ - ‖f' x‖)]
  have bq : ∀ n, nsq (q n) ≤ 2 * m + 2 * nsq U := fun n => (two (hW (φ n)).hf hU.hf).trans (by rw [nu])
  have bp : ∀ n, gsq (p n) ≤ 2 * K + 2 * gsq k := fun n => by
    have : gsq (p n) ≤ 2 * gsq (g (φ n)) + 2 * gsq k := by
      unfold gsq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => two ((hW (φ n)).hg a) (hU.hg a)
    linarith [gu (φ n)]
  have wq : ∀ h, MemLp h 2 volume → Tendsto (fun n => ∫ x, q n x * h x) atTop (𝓝 0) := by
    intro h hh
    have h1 := (hw h hh).sub_const (∫ x, U x * h x)
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    have i1 : Integrable (fun x => (u (φ n) x : ℂ) * h x) volume := (hW (φ n)).hf.integrable_mul hh
    have i2 : Integrable (fun x => U x * h x) volume := hU.hf.integrable_mul hh
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [q]; ring)
  have hs := loc_strong q p hq (max (2 * m + 2 * nsq U) (2 * K + 2 * gsq k)) (fun n => (bq n).trans (le_max_left _ _))
    (fun n => (bp n).trans (le_max_right _ _)) wq
  obtain ⟨ψ, hψ, hae⟩ := ae_sub q (fun n => (hq n).hf) hs
  -- the limit is real and nonnegative
  let v : E3 → ℝ := fun x => |(U x).re|
  have hlim : ∀ᵐ x, Tendsto (fun n => u (φ (ψ n)) x) atTop (𝓝 (v x)) ∧ (v x : ℂ) = U x := by
    filter_upwards [hae] with x hx
    have h1 : Tendsto (fun n => (u (φ (ψ n)) x : ℂ)) atTop (𝓝 (U x)) := by
      have := hx.add_const (U x)
      rw [zero_add] at this
      exact this.congr fun n => by simp only [q]; ring
    have h2 : Tendsto (fun n => u (φ (ψ n)) x) atTop (𝓝 (U x).re) :=
      ((Complex.continuous_re.tendsto _).comp h1).congr fun n => Complex.ofReal_re _
    have h3 : 0 ≤ (U x).re := ge_of_tendsto' h2 fun n => (hu _).1.1 x
    have h4 : (U x).im = 0 :=
      tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp h1).congr fun n => Complex.ofReal_im _) tendsto_const_nhds
    have h5 : v x = (U x).re := abs_of_nonneg h3
    exact ⟨by rw [h5]; exact h2, by rw [h5]; exact Complex.ext rfl (by rw [Complex.ofReal_im, h4])⟩
  have hv : W (fun x => (v x : ℂ)) k := hU.congr (hlim.mono fun x hx => hx.2)
  have mr : ∀ {f : E3 → ℝ}, MemLp (fun x => (f x : ℂ)) 2 volume → MemLp f 2 volume := fun h => h.re
  refine ⟨v, φ ∘ ψ, ⟨fun x => abs_nonneg _, hv.hf, k, hv.hg, hv.hw⟩, hφ.comp hψ, fun i => ?_, hlim.mono fun x hx => hx.1, fun ε hε => ?_⟩
  · refine mass_tendsto (fun n => mr (hW _).hf) (mr hv.hf) ?_
    have h1 := (hs.comp hψ.tendsto_atTop).const_mul ((1 + (i : ℝ)) ^ (4 : ℝ))
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) h1
    refine le_trans (le_of_eq ?_) (ball_wt (hq (ψ n)).hf (i : ℝ) (Nat.cast_nonneg i))
    refine integral_congr_ae (ae_restrict_of_ae (hlim.mono fun x hx => ?_))
    have e : q (ψ n) x = ((u (φ (ψ n)) x - v x : ℝ) : ℂ) := by simp only [q]; rw [← hx.2]; push_cast; ring
    change (u (φ (ψ n)) x - v x) ^ 2 = ‖q (ψ n) x‖ ^ 2
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [dirichlet_eq hv]
    filter_upwards [(hG.comp hψ.tendsto_atTop).eventually (lt_mem_nhds (show gsq k - ε < G by linarith))] with n hn
    rw [dirichlet_eq (hW _)]
    exact hn

end TfdwCompact

/-- Local compactness and weak lower semicontinuity on bounded kinetic sublevels. -/
theorem OMA.solution : OMA.R_tfdw_atom_existence_masses_interval_R1.H2 := TfdwCompact.target
