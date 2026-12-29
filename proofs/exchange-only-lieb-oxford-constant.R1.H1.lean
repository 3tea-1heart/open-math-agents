import OMAReductions.R_exchange_only_lieb_oxford_constant_R1
import Mathlib

-- Step exchange-only-lieb-oxford-constant.R1.H1: hypothesis H1 of reduction exchange-only-lieb-oxford-constant.R1
-- Credit: @djinyus
-- Mollify, cut off, apply the Gagliardo-Nirenberg-Sobolev inequality of Mathlib and pass to the limit with Fatou:
-- functions with weak gradient in L2 are in L6. The exponent 8/3 lies between 2 and 6.

namespace SobolevStep

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap Module
open scoped ENNReal NNReal ContDiff Convolution

section WeakDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/arxiv-2003.10731.lean#L903-L986 (via LTS Wiki)
/-- `g` is the weak derivative of `f` in the direction `v` on the set `U`. -/
def IsWeakDerivOn (μ : Measure V) (U : Set V) (v : V) (f g : V → ℝ) : Prop :=
  ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z, f z * fderiv ℝ φ z v ∂μ = -∫ z, g z * φ z ∂μ

theorem IsWeakDerivOn.mono {U U' : Set V} {v : V} {f g : V → ℝ} (h : IsWeakDerivOn μ U v f g)
    (hU : U' ⊆ U) : IsWeakDerivOn μ U' v f g :=
  fun φ hφ hφc hφU => h φ hφ hφc (hφU.trans hU)

theorem contDiff_one_of_top {f : V → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f := by
  exact h.of_le (by simp)

/-!  The reflected bump `t ↦ ρ (x - t)` as a test function -/

theorem contDiff_reflect_normed (φ : ContDiffBump (0 : V)) (x : V) :
    ContDiff ℝ ∞ (fun t => φ.normed μ (x - t)) :=
  (φ.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)

theorem support_reflect_normed_subset (φ : ContDiffBump (0 : V)) (x : V) :
    Function.support (fun t => φ.normed μ (x - t)) ⊆ closedBall x φ.rOut := by
  intro t ht
  have h1 : x - t ∈ Function.support (φ.normed μ) := ht
  rw [φ.support_normed_eq, mem_ball_zero_iff] at h1
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact h1.le

theorem tsupport_reflect_normed_subset (φ : ContDiffBump (0 : V)) (x : V) :
    tsupport (fun t => φ.normed μ (x - t)) ⊆ closedBall x φ.rOut :=
  closure_minimal (support_reflect_normed_subset φ x) isClosed_closedBall

theorem hasCompactSupport_reflect_normed (φ : ContDiffBump (0 : V)) (x : V) :
    HasCompactSupport (fun t => φ.normed μ (x - t)) :=
  (isCompact_closedBall x φ.rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_reflect_normed_subset φ x)

theorem fderiv_reflect_normed (φ : ContDiffBump (0 : V)) (x z v : V) :
    fderiv ℝ (fun t => φ.normed μ (x - t)) z v = -(fderiv ℝ (φ.normed μ) (x - z) v) := by
  have hρ : HasFDerivAt (φ.normed μ) (fderiv ℝ (φ.normed μ) (x - z)) (x - z) :=
    ((contDiff_one_of_top (φ.contDiff_normed (n := ⊤))).differentiable_one (x - z)).hasFDerivAt
  have hs : HasFDerivAt (fun t : V => x - t) (-(ContinuousLinearMap.id ℝ V)) z :=
    (hasFDerivAt_id z).const_sub x
  have hc := hρ.comp z hs
  have he : fderiv ℝ (fun t => φ.normed μ (x - t)) z
      = (fderiv ℝ (φ.normed μ) (x - z)).comp (-(ContinuousLinearMap.id ℝ V)) := hc.fderiv
  rw [he]
  simp

/-!  Derivative of a mollification -/

theorem fderiv_normed_convolution_apply (φ : ContDiffBump (0 : V)) {f : V → ℝ}
    (hf : LocallyIntegrable f μ) (x v : V) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v
      = ∫ t, fderiv ℝ (φ.normed μ) (x - t) v * f t ∂μ := by
  have hc1 : ContDiff ℝ 1 (φ.normed μ) := contDiff_one_of_top (φ.contDiff_normed (n := ⊤))
  have h := φ.hasCompactSupport_normed.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hf hc1 x
  have e : (f ⋆[(lsmul ℝ ℝ).flip, μ] φ.normed μ) = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
    rw [convolution_flip]
  rw [e] at h
  rw [h.fderiv, convolution_precompR_apply _ hf (φ.hasCompactSupport_normed.fderiv ℝ)
    (hc1.continuous_fderiv one_ne_zero)]
  rfl

/-- The derivative of the mollification of `f` is the mollification of the weak derivative. -/
theorem fderiv_normed_convolution_eq_of_weakDeriv (φ : ContDiffBump (0 : V)) {U : Set V} {v : V}
    {f g : V → ℝ} (hf : LocallyIntegrable f μ) (hw : IsWeakDerivOn μ U v f g) {x : V}
    (hx : closedBall x φ.rOut ⊆ U) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x := by
  have hψ : ∫ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v ∂μ
      = -∫ z, g z * φ.normed μ (x - z) ∂μ :=
    hw (fun t => φ.normed μ (x - t)) (contDiff_reflect_normed φ x)
      (hasCompactSupport_reflect_normed φ x) ((tsupport_reflect_normed_subset φ x).trans hx)
  have q1 : ∀ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v
      = -(fderiv ℝ (φ.normed μ) (x - z) v * f z) := fun z => by
    rw [fderiv_reflect_normed φ x z v]
    ring
  have e1 : ∫ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v ∂μ
      = -∫ z, fderiv ℝ (φ.normed μ) (x - z) v * f z ∂μ :=
    (integral_congr_ae (Eventually.of_forall q1)).trans (integral_neg _)
  have e2 : ∫ z, fderiv ℝ (φ.normed μ) (x - z) v * f z ∂μ
      = ∫ z, g z * φ.normed μ (x - z) ∂μ := neg_inj.mp (e1.symm.trans hψ)
  have q2 : ∀ z, g z * φ.normed μ (x - z) = φ.normed μ (x - z) • g z := fun z => mul_comm _ _
  rw [fderiv_normed_convolution_apply φ hf x v, convolution_lsmul_swap, e2]
  exact integral_congr_ae (Eventually.of_forall q2)

end WeakDeriv

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/mo-152672.lean#L183-L296 (via LTS Wiki)
private lemma lintegral_enorm_normed {d : ℕ} (φ : ContDiffBump (0 : E d)) :
    ∫⁻ x, ‖φ.normed volume x‖ₑ = 1 := by
  have heq : (fun x => ‖φ.normed volume x‖ₑ) = fun x => ENNReal.ofReal (φ.normed volume x) := by
    funext x
    rw [Real.enorm_eq_ofReal (φ.nonneg_normed x)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

private lemma eLpNorm_normed_convolution_le {d : ℕ} (φ : ContDiffBump (0 : E d))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) {h : E d → ℝ} (hh : MemLp h p volume) :
    eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) p volume ≤
      eLpNorm h p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpR_ge : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp1
  let h0 : E d → ℝ := hh.aestronglyMeasurable.mk h
  have hh0_ae : h =ᵐ[volume] h0 := hh.aestronglyMeasurable.ae_eq_mk
  have hh0_meas : Measurable h0 := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hconv_eq : ∀ x : E d,
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x =
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x := by
    intro x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hshift : (fun y => h (x - y)) =ᵐ[volume] fun y => h0 (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hh0_ae
    filter_upwards [hshift] with y hy
    rw [hy]
  rw [eLpNorm_congr_ae (Eventually.of_forall hconv_eq), eLpNorm_congr_ae hh0_ae]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hφ_meas : Measurable (φ.normed volume) := φ.continuous_normed.measurable
  have hφ_lint : ∫⁻ y, ‖φ.normed volume y‖ₑ = 1 := lintegral_enorm_normed φ
  have hpt : ∀ x : E d,
      ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal ≤
        ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
    intro x
    have h1 : ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ≤
        ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine lintegral_congr fun y => ?_
      rw [enorm_mul]
    calc ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal
        ≤ (∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ) ^ p.toReal := by gcongr
      _ ≤ ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
          rcases eq_or_lt_of_le hpR_ge with hp_eq | hp_gt
          · simp [← hp_eq]
          · have hconj : p.toReal.HolderConjugate p.toReal.conjExponent :=
              Real.HolderConjugate.conjExponent hp_gt
            set q := p.toReal.conjExponent
            have hq_pos : 0 < q := hconj.symm.pos
            have hinv_add : 1 / p.toReal + 1 / q = 1 := by
              simpa [one_div] using hconj.inv_add_inv_eq_one
            have hsplit : ∀ y,
                ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ =
                  (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) *
                    (‖φ.normed volume y‖ₑ ^ (1 / q)) := by
              intro y
              rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / p.toReal) (1 / q)
                (by positivity) (by positivity), hinv_add, ENNReal.rpow_one]
            simp_rw [hsplit]
            have hf_meas : AEMeasurable
                (fun y => ‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) volume :=
              ((hφ_meas.enorm.pow_const _).mul
                ((hh0_meas.comp (measurable_const.sub measurable_id)).enorm)).aemeasurable
            have hg_meas : AEMeasurable (fun y => ‖φ.normed volume y‖ₑ ^ (1 / q)) volume :=
              (hφ_meas.enorm.pow_const _).aemeasurable
            have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf_meas hg_meas
            have hq_term : (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
              have hpow : ∀ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q = ‖φ.normed volume y‖ₑ := by
                intro y
                rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]
              simp_rw [hpow]
              rw [hφ_lint, ENNReal.one_rpow]
            have hp_term : ∀ y,
                (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) ^ p.toReal =
                  ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
              intro y
              rw [ENNReal.mul_rpow_of_nonneg _ _ hpR_pos.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel (ne_of_gt hpR_pos), ENNReal.rpow_one]
            simp_rw [hp_term] at hhol
            rw [hq_term, mul_one] at hhol
            calc (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) *
                    ‖φ.normed volume y‖ₑ ^ (1 / q)) ^ p.toReal
                ≤ ((∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal) ^
                    (1 / p.toReal)) ^ p.toReal :=
                  ENNReal.rpow_le_rpow hhol hpR_pos.le
              _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
                  rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hpR_pos), ENNReal.rpow_one]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x y : E d => ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal)
      (volume.prod volume) := by
    refine Measurable.aemeasurable ?_
    exact (hφ_meas.comp measurable_snd).enorm.mul
      (((hh0_meas.comp (measurable_fst.sub measurable_snd)).enorm).pow_const _)
  calc ∫⁻ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal :=
        lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal :=
        lintegral_lintegral_swap hmeas_prod
    _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ∫⁻ x, ‖h0 (x - y)‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => lintegral_const_mul _ ?_
        exact ((hh0_meas.comp (measurable_id.sub measurable_const)).enorm).pow_const _
    _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => ?_
        congr 1
        exact lintegral_sub_right_eq_self (fun x => ‖h0 x‖ₑ ^ p.toReal) y
    _ = (∫⁻ y, ‖φ.normed volume y‖ₑ) * ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal :=
        lintegral_mul_const _ hφ_meas.enorm
    _ = ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal := by rw [hφ_lint, one_mul]

/-- An operator on `ℝ³` is bounded by the sum of its values on the basis. -/
lemma opNorm_le_sum (L : E 3 →L[ℝ] ℝ) : ‖L‖ ≤ ∑ a : Fin 3, ‖L (EuclideanSpace.single a 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ a : Fin 3, x a • EuclideanSpace.single a (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (EuclideanSpace.norm_eq x ▸ Real.abs_le_sqrt (by
    rw [Real.norm_eq_abs, sq_abs, ← sq_abs, ← Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    |>.trans' (le_abs_self _)) (norm_nonneg _)

/-- The Sobolev embedding `H¹(ℝ³) ⊆ L⁶(ℝ³)` for weak derivatives. -/
theorem memLp_six {u : E 3 → ℝ} {g : Fin 3 → E 3 → ℝ} (hu : MemLp u 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : ∀ a, IsWeakDerivOn volume univ (EuclideanSpace.single a 1) u (g a)) : MemLp u 6 volume := by
  have hul : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  let φ : ℕ → ContDiffBump (0 : E 3) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  let χ : ContDiffBump (0 : E 3) := ⟨1, 2, one_pos, by norm_num⟩
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, ‖fderiv ℝ χ x‖ ≤ C :=
    (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let w : ℕ → E 3 → ℝ := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] u
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have r0 : ∀ n, 0 ≤ r n := fun n => by positivity
  have r1 : ∀ n, r n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let v : ℕ → E 3 → ℝ := fun n x => χ (r n • x) * w n x
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n =>
    ((φ n).hasCompactSupport_normed).contDiff_convolution_left (lsmul ℝ ℝ) ((φ n).contDiff_normed (n := 1)) hul
  have hc1 : ∀ n, ContDiff ℝ 1 fun x : E 3 => χ (r n • x) := fun n => hχ1.comp (contDiff_const_smul (r n))
  have hv1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hc1 n).mul (hw1 n)
  have rpos : ∀ n, r n ≠ 0 := fun n => by positivity
  have hvc : ∀ n, HasCompactSupport (v n) := fun n =>
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r n) (rpos n))).mul_right
  have hwn : ∀ n, eLpNorm (w n) 2 volume ≤ eLpNorm u 2 volume := fun n =>
    eLpNorm_normed_convolution_le (φ n) (by norm_num) (by norm_num) hu
  have hdw : ∀ n, eLpNorm (fderiv ℝ (w n)) 2 volume ≤ ∑ a : Fin 3, eLpNorm (g a) 2 volume := by
    intro n
    have h1 : ∀ a : Fin 3, ∀ x, fderiv ℝ (w n) x (EuclideanSpace.single a 1) =
        ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] g a) x := fun a x =>
      fderiv_normed_convolution_eq_of_weakDeriv (φ n) hul (hw a) (subset_univ _)
    have hm : ∀ a : Fin 3, AEStronglyMeasurable (fun x => ‖((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] g a) x‖) volume := by
      intro a
      have : Continuous ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] g a) := by
        have e : ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] g a) = fun x => fderiv ℝ (w n) x (EuclideanSpace.single a 1) :=
          funext fun x => (h1 a x).symm
        rw [e]
        exact ((hw1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact this.norm.aestronglyMeasurable
    calc eLpNorm (fderiv ℝ (w n)) 2 volume
        ≤ eLpNorm (∑ a : Fin 3, fun x => ‖((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] g a) x‖) 2 volume := by
          refine eLpNorm_mono_real fun x => ?_
          rw [Finset.sum_apply]
          refine (opNorm_le_sum _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
          rw [h1 a x]
      _ ≤ ∑ a : Fin 3, eLpNorm (fun x => ‖((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] g a) x‖) 2 volume :=
          eLpNorm_sum_le (fun a _ => hm a) (by norm_num)
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
          rw [eLpNorm_norm]
          exact eLpNorm_normed_convolution_le (φ n) (by norm_num) (by norm_num) (hg a)
  let A : ℝ≥0∞ := (∑ a : Fin 3, eLpNorm (g a) 2 volume) + ENNReal.ofReal C * eLpNorm u 2 volume
  have hA : A ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr fun a _ => (hg a).2).ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.ne⟩
  have hdv : ∀ n, eLpNorm (fderiv ℝ (v n)) 2 volume ≤ A := by
    intro n
    have hb : ∀ x, ‖fderiv ℝ (v n) x‖ ≤ ‖fderiv ℝ (w n) x‖ + ‖C * ‖w n x‖‖ := by
      intro x
      have d1 : HasFDerivAt (fun x : E 3 => χ (r n • x)) (r n • fderiv ℝ χ (r n • x)) x := by
        have h := ((hχ1.differentiable one_ne_zero (r n • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (r n))
        have e : r n • fderiv ℝ χ (r n • x) =
            (fderiv ℝ χ (r n • x)).comp (r n • ContinuousLinearMap.id ℝ (E 3)) := by
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
        rw [e]
        exact h
      have d2 : HasFDerivAt (w n) (fderiv ℝ (w n) x) x := ((hw1 n).differentiable one_ne_zero x).hasFDerivAt
      have d3 : HasFDerivAt (v n) (χ (r n • x) • fderiv ℝ (w n) x + w n x • (r n • fderiv ℝ χ (r n • x))) x := d1.mul d2
      rw [d3.fderiv]
      have c1 : ‖χ (r n • x)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
      have c2 : ‖r n • fderiv ℝ χ (r n • x)‖ ≤ C := by
        rw [norm_smul, Real.norm_of_nonneg (r0 n)]
        calc r n * ‖fderiv ℝ χ (r n • x)‖ ≤ 1 * C := mul_le_mul (r1 n) (hC _) (norm_nonneg _) zero_le_one
          _ = C := one_mul C
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) c1
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _)), mul_comm C]
        exact mul_le_mul_of_nonneg_left c2 (norm_nonneg _)
    have m1 : AEStronglyMeasurable (fun x => ‖fderiv ℝ (w n) x‖) volume :=
      ((hw1 n).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun x => ‖C * ‖w n x‖‖) volume :=
      (continuous_const.mul (hw1 n).continuous.norm).norm.aestronglyMeasurable
    calc eLpNorm (fderiv ℝ (v n)) 2 volume
        ≤ eLpNorm ((fun x => ‖fderiv ℝ (w n) x‖) + fun x => ‖C * ‖w n x‖‖) 2 volume := eLpNorm_mono_real hb
      _ ≤ eLpNorm (fun x => ‖fderiv ℝ (w n) x‖) 2 volume + eLpNorm (fun x => ‖C * ‖w n x‖‖) 2 volume :=
          eLpNorm_add_le m1 m2 (by norm_num)
      _ ≤ A := by
          refine add_le_add ?_ ?_
          · rw [eLpNorm_norm]; exact hdw n
          · rw [eLpNorm_norm]
            have : (fun x => C * ‖w n x‖) = C • fun x => ‖w n x‖ := rfl
            rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hC0]
            gcongr
            exact hwn n
  have hd3 : finrank ℝ (E 3) = 3 := by simp
  let K : ℝ≥0∞ := (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E 3)) (2 : ℝ≥0) : ℝ≥0∞) * A
  have hK : K < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hA.lt_top
  have h6 : ∀ n, eLpNorm (v n) 6 volume ≤ K := by
    intro n
    have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := (volume : Measure (E 3))) (p := 2) (p' := 6) (hv1 n) (hvc n)
      (by norm_num) (by rw [hd3]; norm_num) (by rw [hd3]; norm_num)
    exact h.trans (mul_le_mul_right (hdv n) _)
  have hlim : ∀ᵐ x ∂(volume : Measure (E 3)), Tendsto (fun n => v n x) atTop (𝓝 (u x)) := by
    have ho : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
      have : (fun n => (φ n).rOut) = fun n => 2 * r n := by
        funext n; change 2 / ((n : ℝ) + 1) = _; rw [div_eq_mul_inv]
      rw [this]; simpa using hrt.const_mul 2
    have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure (E 3))) (φ := φ) (K := 2) ho
      (Eventually.of_forall fun n => by
        change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1)); rw [mul_one_div]) hul
    filter_upwards [ha] with x hx
    have hc : Tendsto (fun n => χ (r n • x)) atTop (𝓝 1) := by
      have h0 : χ ((0 : ℝ) • x) = 1 := by
        rw [zero_smul]; exact χ.one_of_mem_closedBall (by simp [χ])
      rw [← h0]
      exact (χ.continuous.tendsto _).comp (hrt.smul_const x)
    simpa using hc.mul hx
  refine ⟨hu.1, lt_of_le_of_lt ?_ hK⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hv1 n).continuous.aestronglyMeasurable) u hlim).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall h6)).trans (by simp)

/-- An exponent between `2` and `6`. -/
theorem memLp_between {f : E 3 → ℂ} (h2 : MemLp f 2 volume) (h6 : MemLp f 6 volume) : MemLp f (8 / 3) volume := by
  have e8 : ((8 / 3 : ℝ≥0∞)).toReal = 8 / 3 := by simp
  have n0 : (8 / 3 : ℝ≥0∞) ≠ 0 := by simp
  have nt : (8 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have i2 : Integrable (fun x => ‖f x‖ ^ 2) volume := by
    simpa using h2.integrable_norm_pow (p := 2) (by norm_num)
  have i6 : Integrable (fun x => ‖f x‖ ^ 6) volume := by
    simpa using h6.integrable_norm_pow (p := 6) (by norm_num)
  refine (integrable_norm_rpow_iff h2.1 n0 nt).mp ?_
  rw [e8]
  refine (i2.add i6).mono' (h2.1.norm.aemeasurable.pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have t0 : 0 ≤ ‖f x‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg t0 _), Pi.add_apply]
  generalize ‖f x‖ = t at t0
  have c2 : t ^ (2 : ℝ) = t ^ 2 := by exact_mod_cast Real.rpow_natCast t 2
  have c6 : t ^ (6 : ℝ) = t ^ 6 := by exact_mod_cast Real.rpow_natCast t 6
  rcases le_total t 1 with h | h
  · rcases t0.eq_or_lt with rfl | tp
    · norm_num
    · have := Real.rpow_le_rpow_of_exponent_ge tp h (by norm_num : (2 : ℝ) ≤ 8 / 3)
      rw [c2] at this
      linarith [pow_nonneg t0 6]
  · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (8 / 3 : ℝ) ≤ 6)
    rw [c6] at this
    linarith [pow_nonneg t0 2]

end SobolevStep

open MeasureTheory in
theorem OMA.solution : OMA.R_exchange_only_lieb_oxford_constant_R1.H1 := by
  intro f g hf hg hw
  have key : ∀ (φ : SobolevStep.E 3 → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a : Fin 3,
      Integrable (fun x => f x * (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ)) volume ∧
      Integrable (fun x => g a x * (φ x : ℂ)) volume := by
    intro φ hφ hc a
    have m1 : MemLp (fun x => ((fderiv ℝ φ x (EuclideanSpace.single a 1) : ℝ) : ℂ)) 2 volume :=
      ((((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) _)).ofReal)
    have m2 : MemLp (fun x => (φ x : ℂ)) 2 volume := (hφ.continuous.memLp_of_hasCompactSupport hc).ofReal
    exact ⟨hf.integrable_mul m1, (hg a).integrable_mul m2⟩
  have hre : MemLp (fun x => (f x).re) 6 volume :=
    SobolevStep.memLp_six (g := fun a x => (g a x).re) hf.re (fun a => (hg a).re) fun a φ hφ hc _ => by
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have h := congrArg Complex.re (hw φ hφ1 hc a)
      obtain ⟨k1, k2⟩ := key φ hφ1 hc a
      have e1 := integral_re k1
      have e2 := integral_re k2
      simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at e1 e2
      rw [Complex.neg_re, ← e1, ← e2] at h
      exact h
  have him : MemLp (fun x => (f x).im) 6 volume :=
    SobolevStep.memLp_six (g := fun a x => (g a x).im) hf.im (fun a => (hg a).im) fun a φ hφ hc _ => by
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have h := congrArg Complex.im (hw φ hφ1 hc a)
      obtain ⟨k1, k2⟩ := key φ hφ1 hc a
      have e1 := integral_im k1
      have e2 := integral_im k2
      simp only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at e1 e2
      rw [Complex.neg_im, ← e1, ← e2] at h
      exact h
  have h6 : MemLp f 6 volume := by
    refine (hre.norm.add him.norm).mono' hf.1 (Filter.Eventually.of_forall fun x => ?_)
    simpa using Complex.norm_le_abs_re_add_abs_im (f x)
  exact SobolevStep.memLp_between hf h6
