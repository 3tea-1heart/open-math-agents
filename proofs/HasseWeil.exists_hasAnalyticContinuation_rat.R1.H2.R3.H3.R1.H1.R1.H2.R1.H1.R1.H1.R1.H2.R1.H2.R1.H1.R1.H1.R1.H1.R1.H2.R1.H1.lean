import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/drdedge/open-math-agents/blob/1959982e0489a087b2ebc4aac27f2b11d92fdf9b/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/1deb5052715f09f8c13cf6eaab430d3a527170fd/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean
namespace Sprint14

open MeasureTheory Set

set_option maxHeartbeats 1000000 in
theorem abs_moment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => |t| ^ n * Real.exp (-b * |t|)) := by
  have hp : IntegrableOn (fun t : ℝ => |t| ^ n * Real.exp (-b * |t|)) (Ioi 0) := by
    have hn : -1 < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hn (show (0 : ℝ) < 1 by norm_num) hb).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, abs_of_pos (show 0 < t from ht)]
  have hm : IntegrableOn (fun t : ℝ => |t| ^ n * Real.exp (-b * |t|)) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hp' : IntegrableOn (fun t : ℝ => |t| ^ n * Real.exp (-b * |t|)) (Ioi (-(0 : ℝ))) := by
      rw [neg_zero]; exact hp
    have hneg := hp'.comp_neg_Iio
    simpa only [neg_zero, abs_neg, Function.comp_def] using hneg
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

/-- A polynomial loss in the completed vertical-line estimate is harmless. -/
theorem growth (A : ℝ → ℂ) (hA : Continuous A) (C : ℝ) (n : ℕ)
    (hd : ∀ t : ℝ, ‖A t‖ ≤ C * (1 + |t| ^ n) * Real.exp (-(Real.pi / 2) * |t|)) :
    Integrable (fun t => ‖A t‖ * Real.exp (Real.pi / 3 * |t|)) := by
  have hp : 0 < Real.pi / 6 := by positivity
  have h := ((abs_moment 0 hp).add (abs_moment n hp)).const_mul C
  have hc : Continuous (fun t => ‖A t‖ * Real.exp (Real.pi / 3 * |t|)) := by fun_prop
  refine h.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  change ‖‖A t‖ * Real.exp (Real.pi / 3 * |t|)‖ ≤
    C * (|t| ^ (0 : ℕ) * Real.exp (-(Real.pi / 6) * |t|) +
         |t| ^ n * Real.exp (-(Real.pi / 6) * |t|))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖A t‖ * Real.exp (Real.pi / 3 * |t|))]
  refine (mul_le_mul_of_nonneg_right (hd t) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc (C * (1 + |t| ^ n)), ← Real.exp_add,
    show -(Real.pi / 2) * |t| + Real.pi / 3 * |t| = -(Real.pi / 6) * |t| by ring]
  ring

end Sprint14


namespace Sprint14

open MeasureTheory Filter Set Complex
open scoped Topology

theorem shift (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a b : ℝ)
    (ha : Integrable (fun t : ℝ => f (a + t * I)))
    (hb : Integrable (fun t : ℝ => f (b + t * I)))
    (E : ℝ → ℝ) (he : Tendsto E atTop (𝓝 0))
    (h : ∀ x ∈ uIcc a b, ∀ t : ℝ, ‖f (x + t * I)‖ ≤ E |t|) :
    (∫ t : ℝ, f (a + t * I)) = ∫ t : ℝ, f (b + t * I) := by
  let H := fun y : ℝ => ∫ x : ℝ in a..b, f (x + y * I)
  have hz (g : ℝ → ℝ) (hg : ∀ t : ℝ, |g t| = |t|) :
      Tendsto (fun t => H (g t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun t : ℝ => E |t| * |b - a|) atTop (𝓝 0) := by
      have he' : Tendsto (fun t : ℝ => E |t|) atTop (𝓝 0) := by
        refine he.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact congrArg E (abs_of_nonneg ht).symm
      simpa only [zero_mul] using he'.mul_const |b - a|
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ht
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    simpa only [hg t] using h x (Set.uIoc_subset_uIcc hx) (g t)
  have hl := hz (fun t => -t) abs_neg
  have hu := hz (fun t => t) (fun _ => rfl)
  have hA := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hB := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hm := (((hl.sub hu).add (hB.const_mul I)).sub (hA.const_mul I))
  have heq := tendsto_nhds_unique_of_eventuallyEq hm
    (tendsto_const_nhds (x := (0 : ℂ))) (by
      refine Eventually.of_forall fun T => ?_
      have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        f ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + T * I) hf.differentiableOn
      simpa [H, smul_eq_mul] using hr)
  simp only [sub_self, zero_add, sub_eq_zero] at heq
  exact (mul_left_cancel₀ I_ne_zero heq).symm

/-- A single integrable strip majorant gives both vertical integrability
and the contour shift appearing in the additive converse argument. -/
theorem mellinShift (A : ℂ → ℂ) (hA : Differentiable ℂ A) (a b : ℝ)
    (E : ℝ → ℝ) (he : Tendsto E atTop (𝓝 0))
    (hi : Integrable (fun t : ℝ => E |t|))
    (h : ∀ u ∈ uIcc a b, ∀ t : ℝ, ‖A (u + t * I)‖ ≤ E |t|) :
    ∀ x : ℝ, 0 < x → mellinInv a A x = mellinInv b A x := by
  intro x hx
  let f := fun s : ℂ => (x : ℂ) ^ (-s) * A s
  have hf : Differentiable ℂ f :=
    (differentiable_id.neg.const_cpow (c := (x : ℂ))
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).mul hA
  have hc : Continuous (fun u : ℝ => x ^ (-u)) :=
    continuous_const.rpow continuous_id.neg (fun _ => Or.inl hx.ne')
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).bddAbove_image hc.continuousOn
  have hb : ∀ u ∈ uIcc a b, ∀ t : ℝ, ‖f (u + t * I)‖ ≤ C * E |t| := by
    intro u hu t
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hc' : x ^ (-u) ≤ C := hC (mem_image_of_mem _ hu)
    have hu' : (-((u : ℂ) + t * I)).re = -u := by simp
    rw [hu']
    exact mul_le_mul hc' (h u hu t) (norm_nonneg _)
      ((Real.rpow_pos_of_pos hx _).le.trans hc')
  have hv (u : ℝ) (hu : u ∈ uIcc a b) :
      Integrable (fun t : ℝ => f (u + t * I)) := by
    have ht : Continuous (fun t : ℝ => f (u + t * I)) :=
      hf.continuous.comp (by fun_prop : Continuous (fun t : ℝ => (u : ℂ) + t * I))
    exact (hi.const_mul C).mono' ht.aestronglyMeasurable (Eventually.of_forall (hb u hu))
  have hs := shift f hf a b (hv a left_mem_uIcc) (hv b right_mem_uIcc)
    (fun t => C * E t) (by simpa only [mul_zero] using he.const_mul C) hb
  unfold mellinInv
  simp only [smul_eq_mul]
  exact congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z) hs

end Sprint14


namespace Sprint14

open MeasureTheory Filter Set Complex UpperHalfPlane
open scoped Topology

private noncomputable def envelope (C : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  C * (1 + t ^ n) * Real.exp (-(Real.pi / 6) * t)

private theorem envelope_zero (C : ℝ) (n : ℕ) :
    Tendsto (envelope C n) atTop (𝓝 0) := by
  have hp : 0 < Real.pi / 6 := by positivity
  have ht (k : ℕ) : Tendsto (fun t : ℝ => t ^ k * Real.exp (-(Real.pi / 6) * t))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) _ hp
  have hs := ((ht 0).add (ht n)).const_mul C
  rw [zero_add, mul_zero] at hs
  refine hs.congr' (Eventually.of_forall fun t => ?_)
  unfold envelope
  ring

private theorem envelope_integrable (C : ℝ) (n : ℕ) :
    Integrable (fun t : ℝ => envelope C n |t|) := by
  have hp : 0 < Real.pi / 6 := by positivity
  refine (((abs_moment 0 hp).add (abs_moment n hp)).const_mul C).congr
    (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply, envelope, pow_zero, one_mul]
  ring

noncomputable def vertical (F : ℍ → ℂ) (r : ℚ) (x : ℝ) : ℂ :=
  F (ofComplex ((r : ℂ) + x * Complex.I))

end Sprint14



namespace Sprint14

open MeasureTheory Set

/-- Absolute coefficient convergence yields actual Mellin integrability.
The nonzero coefficient (for a normalised series use j=1) certifies that
the majorant integral cannot be the default value for a divergent integral. -/
theorem convergence {ι : Type*} [Countable ι] (a : ι → ℂ) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (j : ι) (hj : a j ≠ 0) (F : ℝ → ℂ)
    (hc : ContinuousOn F (Ioi 0))
    (he : ∀ x : ℝ, 0 < x → HasSum (fun i => a i * (Real.exp (-(p i * x)) : ℂ)) (F x))
    (σ : ℝ) (hσ : 0 < σ) (hs : Summable (fun i => ‖a i‖ / p i ^ σ)) :
    MellinConvergent F σ := by
  let g := fun (i : ι) (x : ℝ) => ‖a i‖ * (x ^ (σ - 1) * Real.exp (-(p i * x)))
  have hi (i : ι) : IntegrableOn (g i) (Ioi 0) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * Real.exp (-(p i * x))) (Ioi 0) :=
      Integrable.of_integral_ne_zero (by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hσ (hp i)]
        exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr (hp i)) _) (Real.Gamma_pos_of_pos hσ)).ne')
    exact hbase.const_mul _
  have heval (i : ι) : (∫ x in Ioi (0 : ℝ), g i x) =
      ‖a i‖ / p i ^ σ * Real.Gamma σ := by
    unfold g
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hσ (hp i),
      one_div, Real.inv_rpow (hp i).le, div_eq_mul_inv, mul_assoc]
  have hsum : Summable (fun i => ∫ x in Ioi (0 : ℝ), g i x) := by
    simp_rw [heval]
    exact hs.mul_right _
  have habs : Summable (fun i => ∫ x in Ioi (0 : ℝ), ‖g i x‖) := by
    refine hsum.congr fun i => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := hx
    exact (Real.norm_of_nonneg (by unfold g; positivity : 0 ≤ g i x)).symm
  have hpos : 0 < ∑' i, ∫ x in Ioi (0 : ℝ), g i x := by
    refine hsum.tsum_pos (fun i => ?_) j ?_
    · rw [heval]
      exact mul_nonneg (div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (hp i) _).le)
        (Real.Gamma_pos_of_pos hσ).le
    · rw [heval]
      exact mul_pos (div_pos (norm_pos_iff.mpr hj) (Real.rpow_pos_of_pos (hp j) _))
        (Real.Gamma_pos_of_pos hσ)
  have hmajor : IntegrableOn (fun x => ∑' i, g i x) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [← integral_tsum_of_summable_integral_norm (F := g) hi habs]
    exact hpos.ne'
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ ((σ : ℂ) - 1) • F x) (Ioi 0) := by
    have hpw : ContinuousOn (fun x : ℝ => (x : ℂ) ^ ((σ : ℂ) - 1)) (Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
        (fun _ hx => Complex.ofReal_mem_slitPlane.mpr hx)
    exact hpw.smul hc
  refine Integrable.mono' hmajor (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx' : 0 < x := hx
  have hsx := (he x hx').mul_left ((x : ℂ) ^ ((σ : ℂ) - 1))
  have hn (i : ι) :
      ‖(x : ℂ) ^ ((σ : ℂ) - 1) * (a i * (Real.exp (-(p i * x)) : ℂ))‖ = g i x := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx',
      Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re]
    unfold g
    ring
  rw [smul_eq_mul, ← hsx.tsum_eq]
  have hb := norm_tsum_le_tsum_norm hsx.summable.norm
  simp_rw [hn] at hb
  exact hb

end Sprint14


namespace Sprint14

open MeasureTheory Filter Set Complex UpperHalfPlane Function.Periodic Asymptotics
open scoped Topology Manifold

noncomputable def frequency (n : ℕ) : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)

noncomputable def phase (a : ℕ → ℂ) (r : ℚ) (n : ℕ) : ℂ :=
  a (n + 1) * qParam 1 (r : ℂ) ^ (n + 1)

theorem frequency_pos (n : ℕ) : 0 < frequency n := by unfold frequency; positivity

theorem phase_norm (a : ℕ → ℂ) (r : ℚ) (n : ℕ) :
    ‖phase a r n‖ = ‖a (n + 1)‖ := by
  simp [phase, norm_mul, norm_pow, norm_qParam]

theorem absolute (a : ℕ → ℂ) (ha : a =O[atTop] fun n : ℕ => (n : ℝ)) (r : ℚ) :
    Summable (fun n => ‖phase a r n‖ / frequency n ^ (3 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := ha.exists_pos
  have hsum := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide))
  refine (hsum.mul_left (C / (2 * Real.pi) ^ 3)).of_norm_bounded_eventually_nat ?_
  have hb := (tendsto_add_atTop_nat 1).eventually hC.bound
  filter_upwards [hb] with n hn
  change ‖a (n + 1)‖ ≤ C * ‖((n + 1 : ℕ) : ℝ)‖ at hn
  have hfreq := frequency_pos n
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖phase a r n‖ / frequency n ^ (3 : ℝ)),
    phase_norm, show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))] at hn
  have hp := frequency_pos n
  refine (div_le_div_of_nonneg_right hn (pow_nonneg hp.le 3)).trans_eq ?_
  unfold frequency
  have hn' : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  field_simp

theorem vertical_sum (a : ℕ → ℂ) (ha : a 0 = 0) (F : ℍ → ℂ)
    (hq : ∀ z : ℍ, HasSum (fun n : ℕ => a n • qParam 1 z ^ n) (F z))
    (r : ℚ) (x : ℝ) (hx : 0 < x) :
    HasSum (fun n => phase a r n * (Real.exp (-(frequency n * x)) : ℂ))
      (vertical F r x) := by
  have hp : 0 < ((r : ℂ) + x * Complex.I).im := by simpa [Complex.mul_im] using hx
  let z : ℍ := ⟨(r : ℂ) + x * Complex.I, hp⟩
  have hs := (hasSum_nat_add_iff' 1).mpr (hq z)
  simp only [Finset.sum_range_one, ha, zero_smul, zero_mul, sub_zero, smul_eq_mul] at hs
  unfold vertical
  rw [ofComplex_apply_of_im_pos hp]
  refine hs.congr_fun (fun n => ?_)
  unfold phase
  rw [mul_assoc]
  congr 1
  change qParam 1 (r : ℂ) ^ (n + 1) * _ = qParam 1 ((r : ℂ) + x * Complex.I) ^ (n + 1)
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold frequency
  push_cast
  linear_combination -2 * (Real.pi : ℂ) * (n + 1) * (x : ℂ) * Complex.I_sq

end Sprint14
namespace Next13
open MeasureTheory Complex UpperHalfPlane Matrix.SpecialLinearGroup
open scoped ModularForm MatrixGroups

namespace AdditiveConverse

private lemma reflectPower {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-(1-s)) = (x : ℂ)⁻¹ * (↑(x⁻¹) : ℂ) ^ (-s) := by
  have h : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h' : (↑(x⁻¹) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hx).ne'
  rw [show -(1-s) = -1 + s by ring, cpow_add _ _ h, cpow_neg, cpow_one]
  congr 1
  rw [cpow_def_of_ne_zero h, cpow_def_of_ne_zero h',
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log (inv_pos.mpr hx).le,
    Real.log_inv, Complex.ofReal_neg, neg_mul_neg]

theorem reflectInverse (A B : ℂ → ℂ) (σ : ℝ) (k : ℂ)
    (h : ∀ t : ℝ, A (1 - (σ + t * Complex.I)) = k * B (σ + t * Complex.I))
    {x : ℝ} (hx : 0 < x) :
    mellinInv (1-σ) A x = k * (x : ℂ)⁻¹ * mellinInv σ B x⁻¹ := by
  let g := fun t : ℝ =>
    (x : ℂ) ^ (-((↑(1-σ : ℝ) : ℂ) + t * Complex.I)) * A (↑(1-σ : ℝ) + t * Complex.I)
  have hn : (∫ t : ℝ, g (-t)) = ∫ t : ℝ, g t := by
    simpa using Measure.integral_comp_mul_left g (-1)
  have hp (t : ℝ) :
      g (-t) = k * (x : ℂ)⁻¹ * ((↑(x⁻¹) : ℂ) ^ (-(σ + t * Complex.I)) * B (σ + t * Complex.I)) := by
    have eq : (↑(1-σ : ℝ) : ℂ) + ↑(-t) * Complex.I = 1 - (σ + t * Complex.I) := by push_cast; ring
    unfold g
    rw [eq, h, reflectPower hx]
    ring
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul]
  change _ * (∫ t : ℝ, g t) = _
  rw [← hn]
  simp_rw [hp]
  rw [integral_const_mul]
  ring

/-- The transform on just one line, without assuming convergence at 1-σ. -/
structure RightLine (f : ℝ → ℂ) (A : ℂ → ℂ) (σ : ℝ) : Prop where
  cont : ∀ x : ℝ, 0 < x → ContinuousAt f x
  conv : MellinConvergent f σ
  vertical : VerticalIntegrable (mellin f) σ
  agree : ∀ t : ℝ, A (σ + t * Complex.I) = mellin f (σ + t * Complex.I)

theorem RightLine.invert {f : ℝ → ℂ} {A : ℂ → ℂ} {σ : ℝ} (h : RightLine f A σ)
    {x : ℝ} (hx : 0 < x) : mellinInv σ A x = f x := by
  rw [← mellinInv_mellin_eq σ f hx h.conv h.vertical (h.cont x hx)]
  unfold mellinInv
  simp_rw [h.agree]


end AdditiveConverse
end Next13
namespace ImaginaryVertical

open UpperHalfPlane Matrix.SpecialLinearGroup Function.Periodic

open scoped MatrixGroups ModularForm

private lemma translate (z : ℂ) (k : ℤ) :
    qParam 1 (z + k) = qParam 1 z := by
  simp only [qParam, Complex.ofReal_one, div_one, mul_add, Complex.exp_add]
  rw [mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma diagonal (γ : SL(2, ℤ)) (hc : γ 1 0 = 0) :
    (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) := by
  have h : γ 0 0 * γ 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using γ.det_coe
  have hd : γ 1 1 ∣ (1 : ℤ) := ⟨γ 0 0, h.symm.trans (mul_comm _ _)⟩
  have hu := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hd)
  by_cases hsgn : 0 ≤ γ 1 1
  · rw [abs_of_nonneg hsgn] at hu
    rw [hu, mul_one] at h
    exact Or.inl ⟨h, hu⟩
  · rw [abs_of_neg (lt_of_not_ge hsgn)] at hu
    have he : γ 1 1 = -1 := by omega
    rw [he, mul_neg_one] at h
    exact Or.inr ⟨by omega, he⟩

private lemma image (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / denom γ z := by
  have hpos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
  rw [ModularGroup.sl_moeb, coe_smul_of_det_pos hpos]
  simp [num]

set_option maxHeartbeats 800000 in
private lemma geometry (γ : SL(2, ℤ)) (z : ℍ) (hc : γ 1 0 ≠ 0) :
    let c := (γ 1 0 : ℝ)
    z.re = -(γ 1 1 : ℝ)/c →
      denom γ z = Complex.I * c * z.im ∧ ((γ • z : ℍ) : ℂ) =
        (((γ 0 0 : ℝ)/c : ℝ) : ℂ) + ((1/(c^2*z.im) : ℝ) : ℂ) * Complex.I := by
  intro c hl
  have det : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have det' : (γ 0 0 : ℂ)*γ 1 1 - (γ 0 1 : ℂ)*γ 1 0 = 1 := by exact_mod_cast det
  have hc' : (γ 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have ht : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have hd : denom γ z = (γ 1 0 : ℂ) * z + γ 1 1 := by simp [ModularGroup.denom_apply]
  have hz : (z : ℂ) = ((-(γ 1 1 : ℝ)/c : ℝ) : ℂ) + z.im * Complex.I := by
    rw [← hl]
    exact (Complex.re_add_im _).symm
  have he : denom γ z = Complex.I * c * z.im := by
    rw [hd, hz]
    dsimp only [c]
    push_cast
    field_simp <;> ring
  refine ⟨he, ?_⟩
  have hv : ((1/(c^2*z.im) : ℝ) : ℂ) * Complex.I * denom γ z = -1/(γ 1 0 : ℂ) := by
    rw [he]
    dsimp only [c]
    push_cast
    calc
      _ = Complex.I^2 / (γ 1 0 : ℂ) := by field_simp <;> ring
      _ = _ := by rw [Complex.I_sq]
  rw [image, div_eq_iff (denom_ne_zero _ _), add_mul, hv, hd]
  dsimp only [c]
  push_cast
  field_simp
  linear_combination -det'

end ImaginaryVertical
namespace Next13
open Sprint14 AdditiveConverse MeasureTheory Filter Set Complex UpperHalfPlane
open Function.Periodic Asymptotics Matrix.SpecialLinearGroup
open scoped Topology Manifold MatrixGroups ModularForm

noncomputable def wave (a : ℕ → ℂ) (z : ℍ) : ℂ := ∑' n : ℕ, a n * qParam 1 z ^ n

/-- This is the unscaled transform of x ↦ F(r + i x). The dual functional
equation therefore carries the full positive scale c² raised to s. -/
structure Continuation (a : ℕ → ℂ) (r : ℚ) (A : ℂ → ℂ) : Prop where
  holo : Differentiable ℂ A
  line : ∀ t : ℝ, let s := (3 : ℂ) + t * Complex.I
                  HasSum (fun n => Complex.Gamma s * phase a r n / (frequency n : ℂ) ^ s) (A s)
  growth : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
    ∀ u ∈ uIcc (3 : ℝ) (1-3), ∀ t : ℝ,
      ‖A (u + t * Complex.I)‖ ≤ C * (1 + |t| ^ k) * Real.exp (-(Real.pi / 2) * |t|)

variable {a : ℕ → ℂ} {r : ℚ} {A : ℂ → ℂ}

theorem Continuation.slide (h : Continuation a r A) :
    ∀ x : ℝ, 0 < x → mellinInv 3 A x = mellinInv (1-3) A x := by
  obtain ⟨C,k,hC,hb⟩ := h.growth
  refine mellinShift A h.holo 3 (1-3) (envelope C k)
    (envelope_zero C k) (envelope_integrable C k) ?_
  intro u hu t
  refine (hb u hu t).trans ?_
  unfold envelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (abs_nonneg t))

theorem Continuation.recover (h : Continuation a r A) (ha : a 0 = 0) (hn : a 1 = 1)
    (ho : a =O[atTop] fun n : ℕ => (n : ℝ)) (hF : MDiff (wave a))
    (hq : ∀ z : ℍ, HasSum (fun n : ℕ => a n • qParam 1 z ^ n) (wave a z)) :
    RightLine (vertical (wave a) r) A 3 := by
  have hc : ContinuousOn (vertical (wave a) r) (Ioi 0) := by
    have hh : Continuous (fun x : ℝ => (r : ℂ) + x * Complex.I) := by fun_prop
    refine (UpperHalfPlane.mdifferentiable_iff.mp hF).continuousOn.comp hh.continuousOn ?_
    intro x hx
    change 0 < ((r : ℂ) + x * Complex.I).im
    simpa [Complex.mul_im] using (show 0 < x from hx)
  have hj : phase a r 0 ≠ 0 := by
    rw [← norm_ne_zero_iff, phase_norm, zero_add, hn, norm_one]
    exact one_ne_zero
  have hconv := convergence (phase a r) frequency frequency_pos 0 hj _ hc
    (vertical_sum a ha (wave a) hq r) 3 (by norm_num) (absolute a ho r)
  have he (t : ℝ) : A (((3 : ℝ) : ℂ) + t * Complex.I) =
      mellin (vertical (wave a) r) (((3 : ℝ) : ℂ) + t * Complex.I) := by
    have ht : ((3 : ℂ) + t * Complex.I).re = 3 := by simp
    have hm := hasSum_mellin (a := phase a r) (p := frequency) (F := vertical (wave a) r)
      (s := (3 : ℂ) + t * Complex.I) (fun i => Or.inr (frequency_pos i))
      (by rw [ht]; norm_num) (fun x hx => by
        simpa only [neg_mul] using vertical_sum a ha (wave a) hq r x hx)
      (by rw [ht]; exact absolute a ho r)
    simpa only [Complex.ofReal_ofNat] using (h.line t).unique hm
  refine ⟨fun x hx => hc.continuousAt (Ioi_mem_nhds hx), hconv, ?_, he⟩
  obtain ⟨C,k,_,hb⟩ := h.growth
  have hcont : Continuous (fun t : ℝ => A (((3 : ℝ) : ℂ) + t * Complex.I)) :=
    h.holo.continuous.comp (by fun_prop : Continuous (fun t : ℝ => ((3 : ℝ) : ℂ) + t * Complex.I))
  unfold VerticalIntegrable
  simp_rw [← he]
  refine (Sprint14.growth _ hcont C k (hb 3 left_mem_uIcc)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))

/-- Scaling before inversion, with no integrability assumption on B. -/
theorem scale_inverse (σ C x : ℝ) (hC : 0 < C) (hx : 0 < x) (B : ℂ → ℂ) :
    mellinInv σ (fun s : ℂ => (C : ℂ)^s * B s) x = mellinInv σ B (x/C) := by
  have he (s : ℂ) :
      (x : ℂ)^(-s) * ((C : ℂ)^s * B s) = (↑(x/C) : ℂ)^(-s) * B s := by
    rw [← mul_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hC.ne'),
      Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hC).ne'),
      ← Complex.exp_add, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hC.le,
      ← Complex.ofReal_log (div_pos hx hC).le, Real.log_div hx.ne' hC.ne', ofReal_sub]
    congr 1
    ring
  unfold mellinInv
  simp only [smul_eq_mul, he]

theorem reflected {f g : ℝ → ℂ} {A B : ℂ → ℂ} (c : ℝ) (hc : c ≠ 0) (δ : ℂ)
    (hf : RightLine f A 3) (hg : RightLine g B 3)
    (hs : ∀ x : ℝ, 0 < x → mellinInv 3 A x = mellinInv (1-3) A x)
    (hfe : ∀ t : ℝ, let s := ((3 : ℝ) : ℂ) + t * Complex.I
      A (1-s) = (δ * Complex.I / c) * ((↑(c^2) : ℂ)^s * B s))
    (y : ℝ) (hy : 0 < y) :
    f (1/(c^2*y)) = δ * Complex.I * c * y * g y := by
  have hC : 0 < c^2 := sq_pos_of_ne_zero hc
  have hx : 0 < 1/(c^2*y) := by positivity
  have haux : (1/(c^2*y))⁻¹ / c^2 = y := by field_simp
  rw [← hf.invert hx, hs _ hx, reflectInverse A (fun s : ℂ => (↑(c^2) : ℂ)^s * B s)
    3 (δ * Complex.I / c) hfe hx, scale_inverse _ _ _ hC (inv_pos.mpr hx), haux, hg.invert hy]
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  rw [one_div, ofReal_inv, inv_inv, ofReal_mul, ofReal_pow]
  field_simp <;> ring

end Next13
namespace Next13
open Sprint14 UpperHalfPlane Function.Periodic Matrix.SpecialLinearGroup
open Asymptotics Filter

open scoped MatrixGroups ModularForm Manifold

noncomputable def sign (γ : SL(2, ℤ)) : ℂ := if (γ 1 1 : ZMod 3) = 1 then 1 else -1

def FE (A : ℚ → ℂ → ℂ) (γ : SL(2, ℤ)) : Prop :=
  let c := (γ 1 0 : ℝ)
  ∀ t : ℝ, let s := ((3 : ℝ) : ℂ) + t * Complex.I
    A ((γ 0 0 : ℚ) / γ 1 0) (1-s) =
      (sign γ * Complex.I / c) * ((↑(c^2) : ℂ)^s * A (-(γ 1 1 : ℚ) / γ 1 0) s)

set_option maxHeartbeats 1200000 in
theorem slash (a : ℕ → ℂ) (ha : a 0 = 0) (hn : a 1 = 1)
    (ho : a =O[atTop] fun n : ℕ => (n : ℝ)) (hF : MDiff (wave a))
    (hq : ∀ z : ℍ, HasSum (fun n : ℕ => a n • qParam 1 z ^ n) (wave a z))
    (γ : SL(2, ℤ)) (hf : γ 1 0 ≠ 0 → ∃ A B : ℂ → ℂ,
      Continuation a ((γ 0 0:ℚ) / γ 1 0) A ∧ Continuation a (-(γ 1 1:ℚ) / γ 1 0) B ∧
      ∀ t : ℝ, let s := ((3:ℝ):ℂ)+t*Complex.I
        A (1-s) = (sign γ * Complex.I / ((γ 1 0:ℝ):ℂ)) *
          ((↑((γ 1 0:ℝ)^2):ℂ)^s * B s))
    (z : ℍ) (hl : z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)) :
    (wave a ∣[(1 : ℤ)] (mapGL ℝ γ)) z =
      (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * wave a z := by
  let G := wave a
  let e := sign γ
  let c := (γ 1 0 : ℝ)
  have heq : G (γ • z) = e * denom γ z * G z := by
    by_cases hc : γ 1 0 = 0
    · have hv := ImaginaryVertical.diagonal γ hc
      have hshift : ((γ • z : ℍ) : ℂ) = (z : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ) := by
        rw [ImaginaryVertical.image]
        rcases hv with ⟨ha', hd⟩ | ⟨ha', hd⟩ <;>
          simp [ModularGroup.denom_apply, ha', hd, hc] <;> ring
      have hs : e * denom γ z = 1 := by
        have hne : (-1 : ZMod 3) ≠ 1 := by decide
        rcases hv with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
          simp [e, sign, ModularGroup.denom_apply, hc, hd, hne]
      rw [hs, one_mul]
      dsimp only [G, wave]
      refine tsum_congr fun n => ?_
      rw [hshift, ImaginaryVertical.translate]
    · have hc' : c ≠ 0 := Int.cast_ne_zero.mpr hc
      let r := (γ 0 0 : ℚ) / γ 1 0
      let u := -(γ 1 1 : ℚ) / γ 1 0
      obtain ⟨hd, hg⟩ := ImaginaryVertical.geometry γ z hc hl
      have left : G (γ • z) = vertical G r (1/(c^2*z.im)) := by
        have hr : (r : ℂ) = (((γ 0 0 : ℝ) / c : ℝ) : ℂ) := by
          dsimp only [r,c]
          push_cast <;> rfl
        rw [vertical, hr, ← hg, ofComplex_apply]
      have right : G z = vertical G u z.im := by
        have hu : (u : ℂ) = (z.re : ℂ) := by
          rw [hl]
          dsimp only [u]
          push_cast <;> rfl
        rw [vertical, hu]
        change G z = G (ofComplex (↑(z : ℂ).re + ↑(z : ℂ).im * Complex.I))
        rw [Complex.re_add_im, ofComplex_apply]
      obtain ⟨A,B,hA,hB,hFE⟩ := hf hc
      have h := reflected c hc' e (hA.recover ha hn ho hF hq)
        (hB.recover ha hn ho hF hq) hA.slide hFE z.im z.im_pos
      rw [left, right, hd]
      exact h.trans (by dsimp only [G,c]; ring)
  change (G ∣[(1 : ℤ)] γ) z = e * G z
  rw [ModularForm.SL_slash_apply, zpow_neg, zpow_one, heq, mul_right_comm e,
    mul_assoc (e * G z), mul_inv_cancel₀ (denom_ne_zero _ _), mul_one]

end Next13
namespace Next13
open Complex
noncomputable def correction (p D a b t X : ℂ) : ℂ :=
  a - D*b*X - b * (1-t*X+D*X^2) / ((p-1)*X)

theorem normalizeCorrection (p D a b t X : ℂ) (hp : p ≠ 1) (hx : X ≠ 0) :
    correction p D a b t X = a + b * (t - p*D*X - X⁻¹) / (p-1) := by
  have hp' := sub_ne_zero.mpr hp
  unfold correction
  field_simp
  <;> ring

theorem reflectCorrection (p D a b t X Y : ℂ) (hp : p ≠ 1)
    (hd : D^2 = 1) (hxy : p * X * Y = D) :
    correction p D a b t X = correction p D a b t Y := by
  have h : p * D * X * Y = 1 := by
    rw [show p*D*X*Y = D*(p*X*Y) by ring, hxy, ← pow_two, hd]
  have h' : p * D * Y * X = 1 := by rw [mul_right_comm]; exact h
  have hx : X ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h'
    exact zero_ne_one h'
  have hy : Y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  rw [normalizeCorrection _ _ _ _ _ _ hp hx, normalizeCorrection _ _ _ _ _ _ hp hy,
    show X⁻¹ = p*D*Y from inv_eq_of_mul_eq_one_left h',
    show Y⁻¹ = p*D*X from inv_eq_of_mul_eq_one_left h]
  ring

/-- The factor χ(−1) survives Gauss reflection and cancels against
the minus sign of the second additive numerator. -/
theorem primitiveSign (f τ τbar τdual ε parity : ℂ) (hf : f ≠ 0)
    (hτ : τ * τbar = parity * f) (hε : ε * (Complex.I*f) = τ * τdual) :
    ε * τbar = -Complex.I * parity * τdual := by
  apply mul_right_cancel₀ (mul_ne_zero I_ne_zero hf)
  calc
    _ = (ε * (Complex.I*f)) * τbar := by ring
    _ = τ * τbar * τdual := by rw [hε]; ring
    _ = _ := by rw [hτ]; linear_combination (parity * f * τdual) * I_sq

variable {X P : Type*} [Fintype X] [Fintype P]

/-- One representative per primitive character of conductor dividing
the additive denominator, with full depth at deleted primes. s is fixed.
Factors at primes dividing the character conductor, and 1/φ(f), are
collected in b. The remaining factors use the two-stratum correction. -/
theorem sumEquation (dual : Equiv.Perm X) (d : ℂ) (hd : d^2 = 1)
    (L R b τ τbar parity f ε A B : X → ℂ)
    (p D a prev t : P → ℂ) (u v : X → P → ℂ) (S : X → Finset P)
    (hS : ∀ x, S (dual x) = S x) (hb : ∀ x, b (dual x) = b x)
    (hp : ∀ i, p i ≠ 1) (hD : ∀ i, D i ^ 2 = 1)
    (huv : ∀ x, ∀ i ∈ S x, p i * u x i * v (dual x) i = D i)
    (hf : ∀ x, f x ≠ 0) (hτ : ∀ x, τ x * τbar x = parity x * f x)
    (hε : ∀ x, ε x * (Complex.I*f x) = τ x * τbar (dual x))
    (hL : ∀ x, R (dual x) = -d * parity x * L x)
    (hFE : ∀ x, A x = ε x * B (dual x)) :
    (∑ x, L x * τbar x * b x *
      (∏ i ∈ S x, correction (p i) (D i) (a i) (prev i) (t i) (u x i)) * A x) =
    Complex.I * d * (∑ x, R x * τbar x * b x *
      (∏ i ∈ S x, correction (p i) (D i) (a i) (prev i) (t i) (v x i)) * B x) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv dual _ _ ?_
  intro x
  have hprod :
      (∏ i ∈ S x, correction (p i) (D i) (a i) (prev i) (t i) (u x i)) =
      (∏ i ∈ S x, correction (p i) (D i) (a i) (prev i) (t i) (v (dual x) i)) := by
    exact Finset.prod_congr rfl fun i hi =>
      reflectCorrection _ _ _ _ _ _ _ (hp i) (hD i) (huv x i hi)
  rw [hS, hb, hprod, hL, hFE]
  have hsign := primitiveSign _ _ _ _ _ _ (hf x) (hτ x) (hε x)
  generalize (∏ i ∈ S x, correction (p i) (D i) (a i) (prev i) (t i) (v (dual x) i)) = Z
  linear_combination
    (L x * b x * Z * B (dual x)) * hsign +
    (Complex.I * parity x * L x * τbar (dual x) * b x * Z * B (dual x)) * hd

end Next13
namespace Next13
open Complex Set Matrix.SpecialLinearGroup
open scoped MatrixGroups
noncomputable section

/-- Entire functions are determined by the values on the right line alone. -/
theorem line_unique (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ t : ℝ, F ((3 : ℂ) + t * Complex.I) = G ((3 : ℂ) + t * Complex.I)) : F = G := by
  have acc : (3 : ℂ) ∈ closure ({z : ℂ | F z = G z} \ {(3 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := ε / 2
    have ht : 0 < t := half_pos hε
    let z := (3 : ℂ) + t * Complex.I
    have hd : dist z 3 = t := by simp [z, dist_eq_norm, abs_of_pos ht]
    refine ⟨z, ⟨h t, ?_⟩, ((dist_comm _ _).trans hd).trans_lt (half_lt_self hε)⟩
    change z ≠ 3
    exact dist_pos.mp (hd.symm ▸ ht)
  have ha := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hb := hG.differentiableOn.analyticOnNhd isOpen_univ
  have he := ha.eqOn_of_preconnected_of_mem_closure hb isPreconnected_univ (mem_univ _) acc
  exact funext fun z => he (mem_univ z)

/-- Data are fixed across the whole line. The conductor, Gauss sums,
duality and prime labels do not vary with the Mellin parameter. -/
structure Packet (X P : Type) [Fintype X] [Fintype P] (d : ℂ) where
  dual : Equiv.Perm X
  L : X → ℂ
  R : X → ℂ
  b : X → ℂ
  τ : X → ℂ
  τbar : X → ℂ
  parity : X → ℂ
  f : X → ℂ
  ε : X → ℂ
  W : X → ℂ → ℂ
  p : P → ℕ
  D : P → ℂ
  a : P → ℂ
  prev : P → ℂ
  t : P → ℂ
  χ : X → P → ℂ
  S : X → Finset P
  hS : ∀ x, S (dual x) = S x
  hb : ∀ x, b (dual x) = b x
  hp : ∀ i, (p i).Prime
  hD : ∀ i, D i ^ 2 = 1
  hχ : ∀ x, ∀ i ∈ S x, χ x i * χ (dual x) i = D i
  hf : ∀ x, f x ≠ 0
  hτ : ∀ x, τ x * τbar x = parity x * f x
  hε : ∀ x, ε x * (Complex.I*f x) = τ x * τbar (dual x)
  hL : ∀ x, R (dual x) = -d * parity x * L x
  entire : ∀ x, Differentiable ℂ (W x)
  hFE : ∀ x, ∀ t : ℝ, let s := (3 : ℂ) + t * Complex.I
    W x (1-s) = ε x * W (dual x) s

namespace Packet
variable {X P : Type} [Fintype X] [Fintype P] {d : ℂ} (T : Packet X P d)

def u (x : X) (i : P) (s : ℂ) := T.χ x i * (T.p i : ℂ)^(-s)

def sum (L : X → ℂ) (s : ℂ) :=
  ∑ x, L x * T.τbar x * T.b x *
    (∏ i ∈ T.S x, correction (T.p i) (T.D i) (T.a i) (T.prev i) (T.t i) (T.u x i s)) * T.W x s

theorem paired (s : ℂ) (x : X) (i : P) (hi : i ∈ T.S x) :
    (T.p i : ℂ) * T.u x i (1-s) * T.u (T.dual x) i s = T.D i := by
  have hp : (T.p i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (T.hp i).ne_zero
  unfold u
  calc
    _ = T.χ x i * T.χ (T.dual x) i *
        ((T.p i : ℂ) * ((T.p i : ℂ)^(-(1-s)) * (T.p i : ℂ)^(-s))) := by ring
    _ = _ := by
      rw [T.hχ x i hi, ← cpow_add _ _ hp, show -(1-s) + -s = -1 by ring,
        cpow_neg, cpow_one, mul_inv_cancel₀ hp, mul_one]

theorem regular (L : X → ℂ) : Differentiable ℂ (T.sum L) := by
  unfold sum
  apply Differentiable.fun_sum
  intro x _
  refine Differentiable.mul (Differentiable.mul (differentiable_const _) ?_) (T.entire x)
  apply Differentiable.fun_finsetProd
  intro i hi
  have hp : (T.p i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (T.hp i).ne_zero
  have hp1 : (T.p i : ℂ) ≠ 1 := by exact_mod_cast (T.hp i).ne_one
  have hχ : T.χ x i ≠ 0 := by
    intro hz
    have h := T.hχ x i hi
    rw [hz, zero_mul] at h
    have hd := T.hD i
    rw [← h, zero_pow (by decide : 2 ≠ 0)] at hd
    exact zero_ne_one hd
  have hu : Differentiable ℂ (T.u x i) :=
    (differentiable_const (T.χ x i)).mul (differentiable_id.neg.const_cpow (Or.inl hp))
  have hne (s : ℂ) : T.u x i s ≠ 0 := mul_ne_zero hχ (cpow_ne_zero_iff.mpr (Or.inl hp))
  simp_rw [fun s => normalizeCorrection (T.p i) (T.D i) (T.a i) (T.prev i) (T.t i)
    (T.u x i s) hp1 (hne s)]
  have hinv := hu.inv hne
  exact (differentiable_const _).add
    (((((hu.const_mul ((T.p i : ℂ) * T.D i)).const_sub (T.t i)).sub hinv).const_mul
      (T.prev i)).div_const ((T.p i : ℂ) - 1))

theorem reflected_sum (hd : d^2 = 1) (t : ℝ) :
    T.sum T.L (1-((3 : ℂ) + t*Complex.I)) = Complex.I*d*T.sum T.R ((3 : ℂ) + t*Complex.I) := by
  let s := (3 : ℂ) + t*Complex.I
  exact sumEquation T.dual d hd T.L T.R T.b T.τ T.τbar T.parity T.f T.ε
    (fun x => T.W x (1-s)) (fun x => T.W x s) (fun i => (T.p i : ℂ))
    T.D T.a T.prev T.t (fun x i => T.u x i (1-s)) (fun x i => T.u x i s) T.S
    T.hS T.hb (fun i => by exact_mod_cast (T.hp i).ne_one) T.hD
    (T.paired s) T.hf T.hτ T.hε T.hL (fun x => T.hFE x t)

end Packet
def numerator (γ : SL(2, ℤ)) : ℚ := (γ 0 0 : ℚ) / γ 1 0
def denominatorPoint (γ : SL(2, ℤ)) : ℚ := -(γ 1 1 : ℚ) / γ 1 0

def datumSign (γ : SL(2, ℤ)) : ℂ :=
  sign γ * ((γ 1 0 : ℝ) : ℂ) / (↑|(γ 1 0 : ℝ)| : ℂ)

theorem unscale (c : ℝ) (hc : c ≠ 0) (s U V δ : ℂ)
    (h : (↑|c| : ℂ)^(1-s) * U = Complex.I * (δ * c / (↑|c| : ℂ)) * ((↑|c| : ℂ)^s * V)) :
    U = (δ * Complex.I / c) * ((↑(c^2) : ℂ)^s * V) := by
  have hC : (↑|c| : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hc)
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have hsq : (↑|c| : ℂ)^2 = (c : ℂ)^2 := by rw [← ofReal_pow, sq_abs, ofReal_pow]
  have hp : (↑(c^2) : ℂ)^s = (↑|c| : ℂ)^s * (↑|c| : ℂ)^s := by
    rw [← sq_abs c, pow_two, ofReal_mul, mul_cpow_ofReal_nonneg (abs_nonneg c) (abs_nonneg c)]
  have ht := congrArg (fun z : ℂ => (↑|c| : ℂ)^s * z) h

  rw [← mul_assoc, ← cpow_add _ _ hC, show s + (1-s) = 1 by ring, cpow_one] at ht
  have ratio : (c : ℂ) / (↑|c| : ℂ) = (↑|c| : ℂ) / (c : ℂ) := by
    rw [div_eq_div_iff hC hc', ← pow_two, ← pow_two, hsq]
  apply mul_left_cancel₀ hC
  rw [ht, hp, mul_div_assoc δ (c : ℂ), ratio]
  ring

end
end Next13
namespace Next13
open Sprint13 Sprint14 Complex Set CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups Classical
noncomputable section

def RightValues {X P : Type} [Fintype X] [Fintype P]
    (a : ℕ → ℂ) (γ : SL(2, ℤ)) (T : Packet X P (datumSign γ)) : Prop :=
  ∀ t : ℝ, let s := (3 : ℂ) + t * Complex.I
    let F := fun r : ℚ => fun n => Complex.Gamma s * phase a r n / (frequency n : ℂ) ^ s
    HasSum (fun n => (↑|(γ 1 0 : ℝ)| : ℂ)^s * F (numerator γ) n) (T.sum T.L s) ∧
    HasSum (fun n => (↑|(γ 1 0 : ℝ)| : ℂ)^s * F (denominatorPoint γ) n) (T.sum T.R s)

end
end Next13




namespace Weight01
open scoped Classical

/-- Restriction of an absolutely convergent series to multiples of d. -/
theorem restrict (F : ℕ → ℂ) (d : ℕ) (hd : 0 < d) (b : ℂ)
    (hs : HasSum (fun n => F (d*n)) b) :
    HasSum (fun n => if d ∣ n then F n else 0) b := by
  have hi : Function.Injective (fun n : ℕ => d*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  refine (hi.hasSum_iff ?_).mp ?_
  · intro n hn
    apply if_neg
    rintro ⟨k,hk⟩
    exact hn ⟨k,hk.symm⟩
  · simpa only [Function.comp_def, if_pos (dvd_mul_right d _)] using hs

/-- The weight at a prime with exponent e+1 in the additive modulus
and zero exponent in the primitive conductor. -/
noncomputable def stratum (p e : ℕ) (X : ℂ) (n : ℕ) : ℂ :=
  ((p : ℂ) * (if p^(e+1) ∣ n then 1 else 0) - (if p^e ∣ n then 1 else 0)) /
    (((p : ℂ)-1)*X^(e+1))

def Euler (F : ℕ → ℂ) (p : ℕ) (t D X : ℂ) : Prop :=
  ∀ n, F (p*n) + D*X^2*(if p ∣ n then F (n/p) else 0) = t*X*F n

theorem primeSums (p : ℕ) (hp : p.Prime) (t D X : ℂ) (a F : ℕ → ℂ)
    (h0 : a 0 = 1) (h1 : a 1 = t)
    (ha : ∀ k, a (k+2) = t*a (k+1) - D*a k)
    (hF : Euler F p t D X) (S : ℂ) (hf : HasSum F S) :
    ∀ e, HasSum (fun n => F (p^(e+1)*n)) ((a (e+1)-D*a e*X)*X^(e+1)*S) := by
  have hbase : HasSum (fun n => F (p^1*n)) ((a 1-D*a 0*X)*X^1*S) := by
    have hback : HasSum (fun n => if p ∣ n then F (n/p) else 0) S := by
      apply restrict (fun n => F (n/p)) p hp.pos
      simpa only [Nat.mul_div_cancel_left _ hp.pos] using hf
    rw [pow_one, pow_one, h1, h0, show (t-D*1*X)*X*S = t*X*S - D*X^2*S by ring]
    refine ((hf.mul_left (t*X)).sub (hback.mul_left (D*X^2))).congr_fun ?_
    intro n
    exact eq_sub_of_add_eq (hF n)
  have step (k : ℕ) (U V : ℂ) (hu : HasSum (fun n => F (p^(k+1)*n)) U)
      (hv : HasSum (fun n => F (p^k*n)) V) :
      HasSum (fun n => F (p^(k+2)*n)) (t*X*U-D*X^2*V) := by
    refine ((hu.mul_left (t*X)).sub (hv.mul_left (D*X^2))).congr_fun ?_
    intro n
    have h := eq_sub_of_add_eq (hF (p^(k+1)*n))
    have he : p^(k+1)*n = p*(p^k*n) := by rw [pow_succ',mul_assoc]
    rw [if_pos (show p ∣ p^(k+1)*n from ⟨_,he⟩),
      show p^(k+1)*n/p = p^k*n by rw [he,Nat.mul_div_cancel_left _ hp.pos],
      show p*(p^(k+1)*n) = p^(k+2)*n by rw [← mul_assoc, ← pow_succ']] at h
    exact h
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => exact hbase
    | succ k =>
      cases k with
      | zero =>
        have hv : HasSum (fun n => F (p^0*n)) S := by simpa using hf
        have hh := step 0 _ _ hbase hv
        convert hh using 1
        rw [ha 0, h0, h1]
        ring
      | succ j =>
        have hh := step (j+1) _ _ (ih (j+1) (by omega)) (ih j (by omega))
        convert hh using 1
        rw [ha (j+1), ha j]
        ring

noncomputable def correction (p D a b t X : ℂ) : ℂ :=
  a - D*b*X - b * (1-t*X+D*X^2) / ((p-1)*X)

set_option maxHeartbeats 800000 in
theorem localSum (p e : ℕ) (hp : p.Prime) (t D X : ℂ) (hx : X ≠ 0) (a F : ℕ → ℂ)
    (h0 : a 0 = 1) (h1 : a 1 = t)
    (ha : ∀ k, a (k+2) = t*a (k+1) - D*a k)
    (hF : Euler F p t D X) (S : ℂ) (hf : HasSum F S) :
    HasSum (fun n => stratum p e X n * F n) (correction p D (a (e+1)) (a e) t X * S) := by
  have hs := primeSums p hp t D X a F h0 h1 ha hF S hf
  have hu := restrict F _ (pow_pos hp.pos (e+1)) _ (hs e)
  have hv : HasSum (fun n => if p^e ∣ n then F n else 0)
      ((a e * (1-t*X+D*X^2) + (a (e+1)-D*a e*X)*X) * X^e * S) := by
    apply restrict F _ (pow_pos hp.pos _)
    cases e with
    | zero =>
      simp only [pow_zero, one_mul, zero_add, h0, h1]
      convert hf using 1
      ring
    | succ k =>
      convert hs k using 1
      rw [ha k]
      ring
  have hv' := ((hu.mul_left (p : ℂ)).sub hv).div_const (((p : ℂ)-1)*X^(e+1))
  have hp' : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  unfold correction
  convert hv' using 1 <;> try rfl
  · funext n
    simp only [stratum, Pi.div_apply, Pi.sub_apply, ite_mul, mul_ite, zero_mul,
      one_mul, mul_one, mul_zero]
    split_ifs <;> ring
  · rw [pow_succ]
    field_simp
    ring

end Weight01

namespace Weight01

theorem stratum_invariant {p q : ℕ} (h : p.Coprime q) (e : ℕ) (X : ℂ) (n : ℕ) :
    stratum p e X (q*n) = stratum p e X n := by
  simp only [stratum, (h.pow_left (e+1)).dvd_mul_left, (h.pow_left e).dvd_mul_left]

theorem euler_mul {F : ℕ → ℂ} {p : ℕ} {t D X : ℂ} (hF : Euler F p t D X)
    (w : ℕ → ℂ) (hw : ∀ n, w (p*n) = w n) :
    Euler (fun n => w n * F n) p t D X := by
  intro n
  dsimp only
  rw [hw]
  have he : (if p ∣ n then w (n/p) * F (n/p) else 0) =
      w n * (if p ∣ n then F (n/p) else 0) := by
    split
    · next h => rw [← hw (n/p), Nat.mul_div_cancel' h]
    · rw [mul_zero]
  rw [he]
  linear_combination w n * hF n

theorem productSum {P : Type} (s : Finset P)
    (p e : P → ℕ) (t D X : P → ℂ) (a : P → ℕ → ℂ) (F : ℕ → ℂ)
    (hp : ∀ i, (p i).Prime) (hinj : Set.InjOn p ↑s)
    (hx : ∀ i ∈ s, X i ≠ 0)
    (h0 : ∀ i ∈ s, a i 0 = 1) (h1 : ∀ i ∈ s, a i 1 = t i)
    (ha : ∀ i ∈ s, ∀ k, a i (k+2) = t i*a i (k+1) - D i*a i k)
    (hF : ∀ i ∈ s, Euler F (p i) (t i) (D i) (X i)) (S : ℂ) (hf : HasSum F S) :
    HasSum (fun n => (∏ i ∈ s, stratum (p i) (e i) (X i) n) * F n)
      ((∏ i ∈ s, correction (p i) (D i) (a i (e i+1)) (a i (e i)) (t i) (X i)) * S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := Finset.subset_insert _ _
    have hm := Finset.mem_insert_self i s
    have hs := ih (hinj.mono (show (s : Set P) ⊆ ↑(insert i s) from sub))
      (fun j hj => hx j (sub hj)) (fun j hj => h0 j (sub hj))
      (fun j hj => h1 j (sub hj)) (fun j hj => ha j (sub hj))
      (fun j hj => hF j (sub hj))
    let w := fun n => ∏ j ∈ s, stratum (p j) (e j) (X j) n
    have hw (n : ℕ) : w (p i*n) = w n := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      apply stratum_invariant
      exact (Nat.coprime_primes (hp j) (hp i)).mpr (fun he =>
        hi ((hinj (sub hj) hm he) ▸ hj))
    have h := localSum (p i) (e i) (hp i) (t i) (D i) (X i) (hx i hm) (a i)
      _ (h0 i hm) (h1 i hm) (ha i hm) (euler_mul (hF i hm) w hw) _ hs
    simpa only [Finset.prod_insert hi, mul_assoc, w] using h

/-- The last layer at 3 survives multiplication by a character of conductor
3 as soon as the modulus has depth at least two. -/
theorem lastLayer {G : Type} [Group G] (χ δ : G →* ℂ) (g : G)
    (hχ : χ g ≠ 1) (hδ : δ g = 1) : δ g * χ g⁻¹ ≠ 1 := by
  rw [hδ, one_mul]
  intro h
  apply hχ
  calc
    χ g = χ g * χ g⁻¹ := by rw [h, mul_one]
    _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

end Weight01

namespace Weight01
open Complex Next13 Sprint14 Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups
noncomputable section

def twistTerm (a : ℕ → ℂ) (f : ℕ) (ψ : DirichletCharacter ℂ f) (s : ℂ) (n : ℕ) : ℂ :=
  Complex.Gamma s * ((f : ℂ)/(2 * Real.pi))^s * a n * ψ n * (n : ℂ)^(-s)

/-- Full depth is imposed at every deleted prime. In particular 9 divides
the primitive conductor, excluding the cancellation of the character at 3. -/
structure Labels {X P : Type} [Fintype X] [Fintype P]
    (a : ℕ → ℂ) (γ : SL(2, ℤ)) (T : Packet X P (datumSign γ)) where
  deleted : ℕ
  h3 : 3 ∣ deleted
  hdel : 0 < deleted
  hc : γ 1 0 ≠ 0
  f : X → ℕ
  ψ : ∀ x, DirichletCharacter ℂ (f x)
  primitive : ∀ x, (ψ x).IsPrimitive
  distinct : ∀ x y, f x = f y → (∀ n : ℕ, ψ x n = ψ y n) → x = y
  hf : ∀ x, f x ∣ (γ 1 0).natAbs
  deep : ∀ x p, Nat.Prime p → p ∣ deleted →
    p^2 ∣ f x ∧ (f x).factorization p = (γ 1 0).natAbs.factorization p
  hcast : ∀ x, T.f x = f x
  hv : ∀ x i, T.χ x i = ψ x (T.p i)
  hsupp : ∀ x i, i ∈ T.S x ↔ T.p i ∣ (γ 1 0).natAbs ∧ ¬ T.p i ∣ f x
  hinj : Function.Injective T.p
  e : P → ℕ
  he : ∀ x, ∀ i ∈ T.S x, (γ 1 0).natAbs.factorization (T.p i) = e i + 1
  m : X → ℕ
  hm : ∀ x, 0 < m x
  ratio : ∀ x, f x * m x * (∏ i ∈ T.S x, T.p i ^ (e i+1)) = (γ 1 0).natAbs
  ht : ∀ i, T.t i = a (T.p i)
  hd : ∀ i, T.D i = if T.p i % 3 = 1 then 1 else -1
  ha : ∀ i, T.a i = a (T.p i ^ (e i+1))
  hb : ∀ i, T.prev i = a (T.p i ^ e i)
  hwt : ∀ x, T.b x = a (m x) / (Nat.totient (f x) : ℂ)
  hL : ∀ x, T.L x = ψ x ((if γ 1 0 < 0 then -1 else 1 : ℤ) * γ 0 0)
  hR : ∀ x, T.R x = ψ x ((if γ 1 0 < 0 then 1 else -1 : ℤ) * γ 1 1)
  hpar : ∀ x, T.parity x = ψ x (-1)
  hzero : a 0 = 0
  hone : a 1 = 1
  bad : ∀ p, Nat.Prime p → p ∣ deleted → ∀ n, p ∣ n → a n = 0
  recu : ∀ i, ¬ T.p i ∣ deleted → ∀ n,
    a (T.p i*n) + T.D i * (if T.p i ∣ n then a (n/T.p i) else 0) = T.t i * a n
  primitiveLine : ∀ x, ∀ t : ℝ, let s := (3 : ℂ) + t * I
    HasSum (twistTerm a (f x) (ψ x) s) (T.W x s)

variable {X P : Type} [Fintype X] [Fintype P] {a : ℕ → ℂ}
    {γ : SL(2, ℤ)} {T : Packet X P (datumSign γ)} (B : Labels a γ T)

def term (x : X) (s : ℂ) (n : ℕ) : ℂ :=
  if B.m x ∣ n then
    (∏ i ∈ T.S x, stratum (T.p i) (B.e i) (T.u x i s) (n/B.m x)) *
      twistTerm a (B.f x) (B.ψ x) s (n/B.m x)
  else 0

def FourierAt (r : ℚ) (L : X → ℂ) : Prop :=
  ∀ t : ℝ, let s := (3 : ℂ) + t * I
    ∀ n : ℕ, (↑|(γ 1 0 : ℝ)| : ℂ)^s *
      (Complex.Gamma s * phase a r n / (frequency n : ℂ)^s) =
        ∑ x, L x * T.τbar x * T.b x * term B x s (n+1)

theorem away (x : X) (i : P) (hi : i ∈ T.S x) : ¬ T.p i ∣ B.deleted := by
  intro hd
  apply ((B.hsupp x i).mp hi).2
  exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (B.deep x _ (T.hp i) hd).1

theorem twistedEuler (x : X) (i : P) (hi : i ∈ T.S x) (s : ℂ) :
    Euler (twistTerm a (B.f x) (B.ψ x) s) (T.p i) (T.t i) (T.D i) (T.u x i s) := by
  let w := fun n : ℕ => B.ψ x n * (n : ℂ)^(-s)
  let C := Complex.Gamma s * ((B.f x : ℂ)/(2 * Real.pi))^s
  let p := T.p i
  let u := T.u x i s
  have hw (n : ℕ) : w (p*n) = u * w n := by
    unfold w u p Next13.Packet.u
    rw [B.hv, Nat.cast_mul, Nat.cast_mul, map_mul]
    have hpow : (((T.p i : ℂ) * n) ^ (-s)) =
        (T.p i : ℂ)^(-s) * (n : ℂ)^(-s) := by
      simpa using Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (α := ℝ) (T.p i)) (Nat.cast_nonneg (α := ℝ) n) (-s)
    rw [hpow]
    ring
  have he (n : ℕ) : twistTerm a (B.f x) (B.ψ x) s n = C*a n*w n := by
    unfold twistTerm C w
    ring
  intro n
  simp only [he]
  rw [hw]
  have h := B.recu i (away B x i hi) n
  by_cases hn : p ∣ n
  · rw [if_pos hn] at h ⊢
    have hh : w n = u*w (n/p) := by rw [← hw, Nat.mul_div_cancel' hn]
    rw [hh]
    change C * a (p*n) * (u * (u * w (n/p))) + T.D i*u^2*(C*a (n/p)*w (n/p)) =
      T.t i*u*(C*a n*(u*w (n/p)))
    linear_combination C * u^2 * w (n/p) * h
  · rw [if_neg hn] at h ⊢
    change C * a (p*n) * (u*w n) + T.D i*u^2*0 = T.t i*u*(C*a n*w n)
    linear_combination C * u * w n * h
theorem fibre (x : X) (t : ℝ) :
    let s := (3 : ℂ) + t * I
    HasSum (fun n => term B x s (n+1))
      ((∏ i ∈ T.S x, Next13.correction (T.p i) (T.D i) (T.a i) (T.prev i)
        (T.t i) (T.u x i s)) * T.W x s) := by
  intro s
  let v := fun (i : P) (k : ℕ) => a (T.p i ^ k)
  have hv0 (i : P) (_ : i ∈ T.S x) : v i 0 = 1 := by simp [v,B.hone]
  have hv1 (i : P) (_ : i ∈ T.S x) : v i 1 = T.t i := by simp [v,B.ht]
  have hv (i : P) (hi : i ∈ T.S x) (k : ℕ) :
      v i (k+2) = T.t i * v i (k+1) - T.D i * v i k := by
    have h := B.recu i (away B x i hi) (T.p i^(k+1))
    rw [← pow_succ', if_pos (dvd_pow_self _ (Nat.succ_ne_zero k)),
      show T.p i^(k+1)/T.p i = T.p i^k by
        rw [pow_succ', Nat.mul_div_cancel_left _ (T.hp i).pos]] at h
    exact eq_sub_of_add_eq h
  have hx (i : P) (hi : i ∈ T.S x) : T.u x i s ≠ 0 := by
    have he := T.paired (1-s) x i hi
    rw [sub_sub_cancel] at he
    intro hz
    rw [hz, mul_zero, zero_mul] at he
    have h := T.hD i
    rw [← he, zero_pow (by decide : 2 ≠ 0)] at h
    exact zero_ne_one h
  have h := productSum (T.S x) T.p B.e T.t T.D (fun i => T.u x i s) v
    (twistTerm a (B.f x) (B.ψ x) s) T.hp B.hinj.injOn hx hv0 hv1 hv
    (fun i hi => twistedEuler B x i hi s) (T.W x s) (B.primitiveLine x t)
  have hz : term B x s 0 = 0 := by simp [term, twistTerm, B.hzero]
  have htot : HasSum (term B x s)
      ((∏ i ∈ T.S x, Next13.correction (T.p i) (T.D i) (T.a i) (T.prev i)
        (T.t i) (T.u x i s)) * T.W x s) := by
    unfold term
    simp only [B.ha, B.hb]
    apply restrict _ _ (B.hm x)
    simpa only [Nat.mul_div_cancel_left _ (B.hm x), v, Next13.correction,
      Weight01.correction] using h
  simpa only [Finset.sum_range_one, hz, sub_zero] using (hasSum_nat_add_iff' 1).mpr htot

theorem onLine (r : ℚ) (L : X → ℂ) (h : FourierAt B r L) (t : ℝ) :
    let s := (3 : ℂ) + t * I
    HasSum (fun n => (↑|(γ 1 0 : ℝ)| : ℂ)^s *
      (Complex.Gamma s * phase a r n / (frequency n : ℂ)^s)) (T.sum L s) := by
  intro s
  have hh := hasSum_sum (s := Finset.univ) (fun x _ =>
    (fibre B x t).mul_left (L x * T.τbar x * T.b x))
  simp only [← mul_assoc] at hh
  unfold Next13.Packet.sum
  refine hh.congr_fun ?_
  intro n
  simpa only [← mul_assoc] using h t n

theorem rightValues (hl : FourierAt B (numerator γ) T.L)
    (hr : FourierAt B (denominatorPoint γ) T.R) : RightValues a γ T := by
  intro t s F
  exact ⟨onLine B _ _ hl t, onLine B _ _ hr t⟩

end
end Weight01



namespace Weight01
open Next13 Sprint14 Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups
noncomputable section
variable {X P : Type} [Fintype X] [Fintype P] {a : ℕ → ℂ}
    {γ : SL(2, ℤ)} {T : Packet X P (datumSign γ)} (B : Labels a γ T)

def rawTerm (x : X) (n : ℕ) : ℂ :=
  if B.m x ∣ n then
    (∏ i ∈ T.S x, stratum (T.p i) (B.e i) (T.χ x i) (n/B.m x)) *
      (a (n/B.m x) * B.ψ x (n/B.m x : ℕ))
  else 0

def RawAt (r : ℚ) (L : X → ℂ) : Prop :=
  ∀ n : ℕ, phase a r n = ∑ x, L x * T.τbar x * T.b x * rawTerm B x (n+1)


private def npow (s : ℂ) : ℕ →* ℂ where
  toFun n := (n : ℂ)^s
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul]
    simpa only [Complex.ofReal_natCast] using Complex.mul_cpow_ofReal_nonneg
      (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b) s

private lemma npow_apply (s : ℂ) (n : ℕ) : npow s n = (n : ℂ)^s := rfl

private lemma scale_ratio (s : ℂ) (f : ℕ) :
    ((f : ℂ)/(2 * Real.pi))^s = npow s f / ((2 * Real.pi : ℂ)^s) := by
  have h := Complex.mul_cpow_ofReal_nonneg
    (Nat.cast_nonneg (α := ℝ) f) (inv_nonneg.mpr (show 0 ≤ 2*Real.pi by positivity)) s
  rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity)] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    npow_apply,div_eq_mul_inv] using h

private lemma scale_frequency (s : ℂ) (n : ℕ) :
    (frequency n : ℂ)^s = (2 * Real.pi : ℂ)^s * npow s (n+1) := by
  unfold frequency
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, npow_apply]

private lemma scale_stratum (p e n : ℕ) (χ s : ℂ) :
    stratum p e (χ * (p : ℂ)^(-s)) n =
      npow s (p^(e+1)) * stratum p e χ n := by
  rw [map_pow, npow_apply, Complex.cpow_neg]
  unfold stratum
  simp only [div_eq_mul_inv, mul_pow, inv_pow, mul_inv, inv_inv]
  ring

theorem scale_term (x : X) (s : ℂ) (n : ℕ) :
    term B x s n = npow s (γ 1 0).natAbs * Complex.Gamma s /
        ((2 * Real.pi : ℂ)^s * npow s n) * rawTerm B x n := by
  unfold term rawTerm
  split
  · next hn =>
    have hprod :
        (∏ i ∈ T.S x, stratum (T.p i) (B.e i) (T.u x i s) (n/B.m x)) =
        npow s (∏ i ∈ T.S x, T.p i ^ (B.e i + 1)) *
          (∏ i ∈ T.S x, stratum (T.p i) (B.e i) (T.χ x i) (n/B.m x)) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => scale_stratum _ _ _ _ _)
    have hn' : npow s n = npow s (B.m x) * npow s (n/B.m x) := by
      rw [← map_mul, Nat.mul_div_cancel' hn]
    have hm : npow s (B.m x) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (B.hm x).ne'))
    rw [hprod, ← B.ratio x, map_mul, map_mul, hn']
    unfold twistTerm
    rw [scale_ratio, Complex.cpow_neg, ← npow_apply s (n/B.m x)]
    simp only [div_eq_mul_inv, mul_inv]
    field_simp
    <;> ring
  · simp

theorem raw_to_fourier (r : ℚ) (L : X → ℂ) (h : RawAt B r L) :
    FourierAt B r L := by
  intro t s n
  have hc : (↑|(γ 1 0 : ℝ)| : ℂ)^s = npow s (γ 1 0).natAbs := by
    rw [npow_apply, ← Complex.ofReal_natCast, Nat.cast_natAbs, Int.cast_abs]
  rw [hc, scale_frequency, h n]
  simp_rw [scale_term B]
  simp only [Finset.sum_mul, div_eq_mul_inv, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

end
end Weight01

namespace NormRecurrence

open Ideal (absNorm span)
open scoped NumberField Classical

private noncomputable def fibre (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset

section

variable {K : Type} [Field K] [NumberField K]

private theorem mem_fibre {I : Ideal (𝓞 K)} {n : ℕ} :
    I ∈ fibre K n ↔ absNorm I = n := by
  simp [fibre]

private noncomputable def coeff (ψ : Ideal (𝓞 K) →* ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ fibre K n, ψ I

private theorem coeff_one (ψ : Ideal (𝓞 K) →* ℂ) : coeff ψ 1 = 1 := by
  have he : fibre K 1 = {1} := by
    apply Finset.ext
    intro I
    rw [mem_fibre, Ideal.absNorm_eq_one_iff, Finset.mem_singleton, Ideal.one_eq_top]
  rw [coeff, he, Finset.sum_singleton, map_one]

private noncomputable def multiples (C : Ideal (𝓞 K)) (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (fibre K n).filter fun I => C ∣ I

private theorem mem_multiples {C I : Ideal (𝓞 K)} {n : ℕ} :
    I ∈ multiples C n ↔ absNorm I = n ∧ C ∣ I := by
  rw [multiples, Finset.mem_filter, mem_fibre]

-- Multiplication by C bijects the smaller norm fibre with the multiples of C.
private theorem sum_multiples (ψ : Ideal (𝓞 K) →* ℂ) (C : Ideal (𝓞 K))
    (hC : absNorm C ≠ 0) (m : ℕ) :
    (∑ I ∈ multiples C m, ψ I) =
      ψ C * (if absNorm C ∣ m then coeff ψ (m / absNorm C) else 0) := by
  have hc : C ≠ 0 := by
    intro he
    apply hC
    rw [he, map_zero]
  by_cases h : absNorm C ∣ m
  · rw [if_pos h, coeff, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun I _ => C * I) ?_ ?_ ?_ ?_
    · intro I hI
      refine mem_multiples.mpr ⟨?_, dvd_mul_right _ _⟩
      rw [map_mul, mem_fibre.mp hI, Nat.mul_div_cancel' h]
    · intro I _ J _ hIJ
      exact mul_left_cancel₀ hc hIJ
    · intro I hI
      obtain ⟨he, J, rfl⟩ := mem_multiples.mp hI
      rw [map_mul] at he
      exact ⟨J, mem_fibre.mpr (mul_left_cancel₀ hC (he.trans (Nat.mul_div_cancel' h).symm)), rfl⟩
    · intro I _
      exact (map_mul ψ C I).symm
  · rw [if_neg h, mul_zero]
    apply Finset.sum_eq_zero
    intro I hI
    obtain ⟨he, hd⟩ := mem_multiples.mp hI
    have hd' := map_dvd absNorm hd
    rw [he] at hd'
    exact (h hd').elim

private theorem maximal_of_norm_prime {A : Ideal (𝓞 K)} {p : ℕ}
    (hp : p.Prime) (ha : absNorm A = p) : A.IsMaximal := by
  have h : A.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [ha, Nat.irreducible_iff_prime, ← Nat.prime_iff]
    exact hp)
  apply h.isMaximal
  intro he
  exact hp.ne_zero (ha.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he))

private theorem relation (hdeg : Module.finrank ℚ K = 2) (ψ : Ideal (𝓞 K) →* ℂ)
    (p : ℕ) (hp : p.Prime) (d : ℂ) :
    let D := span {(p : 𝓞 K)}
    ((D.IsPrime ∧ ψ D = -d) ∨
      (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)) →
    ∃ z : ℂ, ∀ n : ℕ,
      coeff ψ (p*n) + d * (if p ∣ n then coeff ψ (n/p) else 0) = z * coeff ψ n := by
  intro D casesP
  have hD : absNorm D = p * p := by
    change absNorm (span {(p : 𝓞 K)}) = p * p
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg, pow_two]
  have hD0 : absNorm D ≠ 0 := by
    rw [hD]
    exact mul_ne_zero hp.ne_zero hp.ne_zero
  have sumD (n : ℕ) : (∑ I ∈ multiples D (p*n), ψ I) =
      ψ D * (if p ∣ n then coeff ψ (n/p) else 0) := by
    rw [sum_multiples ψ D hD0, hD, Nat.mul_div_mul_left _ _ hp.pos]
    simp only [Nat.mul_dvd_mul_iff_left hp.pos]
  have cover {I : Ideal (𝓞 K)} {n : ℕ} (hi : absNorm I = p * n) :
      ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ D ≤ Q ∧ Q ∣ I := by
    have hpi : p ∣ absNorm I := ⟨n, hi⟩
    obtain ⟨Q, hQ, hu, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpi
    have hm : (p : ℤ) ∈ Q.under ℤ := by
      rw [hu]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at hm
    refine ⟨Q, hQ, ?_, hd⟩
    change span {(p : 𝓞 K)} ≤ Q
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [map_natCast] using hm
  rcases casesP with ⟨hprime, hs⟩ | ⟨hs, A, B, hne, ha, hb, hab⟩
  · -- Inert primes contribute only in pairs of rational norm factors.
    have hmax := hprime.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp hD0)
    refine ⟨0, fun n => ?_⟩
    have hu : multiples D (p*n) = fibre K (p*n) := by
      apply Finset.ext
      intro I
      rw [mem_multiples, mem_fibre]
      refine ⟨And.left, fun hi => ⟨hi, ?_⟩⟩
      obtain ⟨Q, hQ, hle, hd⟩ := cover hi
      rw [hmax.eq_of_le hQ.ne_top hle]
      exact hd
    have he := sumD n
    rw [hu, hs, neg_mul] at he
    change coeff ψ (p*n) = -(d * (if p ∣ n then coeff ψ (n/p) else 0)) at he
    rw [he, neg_add_cancel, zero_mul]
  · -- In the split case the intersection consists of multiples of the product.
    have ma := maximal_of_norm_prime hp ha
    have mb := maximal_of_norm_prime hp hb
    have hcop : IsCoprime A B := Ideal.isCoprime_iff_sup_eq.mpr (ma.coprime_of_ne mb hne)
    refine ⟨ψ A + ψ B, fun n => ?_⟩
    have hu : multiples A (p*n) ∪ multiples B (p*n) = fibre K (p*n) := by
      apply Finset.ext
      intro I
      rw [Finset.mem_union, mem_multiples, mem_multiples, mem_fibre]
      refine ⟨fun h => h.elim And.left And.left, ?_⟩
      intro hi
      obtain ⟨Q, hQ, hle, hd⟩ := cover hi
      rw [← hab] at hle
      rcases hQ.isPrime.mul_le.mp hle with h | h
      · left
        rw [ma.eq_of_le hQ.ne_top h]
        exact ⟨hi, hd⟩
      · right
        rw [mb.eq_of_le hQ.ne_top h]
        exact ⟨hi, hd⟩
    have hi : multiples A (p*n) ∩ multiples B (p*n) = multiples D (p*n) := by
      apply Finset.ext
      intro I
      rw [Finset.mem_inter, mem_multiples, mem_multiples, mem_multiples, ← hab]
      constructor
      · rintro ⟨⟨hI, hA⟩, _, hB⟩
        exact ⟨hI, hcop.mul_dvd hA hB⟩
      · rintro ⟨hI, hd⟩
        exact ⟨⟨hI, dvd_trans (dvd_mul_right _ _) hd⟩, hI, dvd_trans (dvd_mul_left _ _) hd⟩
    have sumP (C : Ideal (𝓞 K)) (hC : absNorm C = p) :
        (∑ I ∈ multiples C (p*n), ψ I) = ψ C * coeff ψ n := by
      have hc : absNorm C ≠ 0 := by
        rw [hC]
        exact hp.ne_zero
      rw [sum_multiples ψ C hc, hC, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp.pos]
    have he := Finset.sum_union_inter (s₁ := multiples A (p*n)) (s₂ := multiples B (p*n))
      (f := fun I => ψ I)
    rw [hu, hi, sumD n, hs, sumP A ha, sumP B hb, ← add_mul] at he
    exact he

end

theorem recurrence :
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (ψ : Ideal (𝓞 K) →* ℂ),
      let a := fun n : ℕ => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I
      a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ d : ℂ,
        let D := span {(p : 𝓞 K)}
        ((D.IsPrime ∧ ψ D = -d) ∨
          (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)) →
        ∀ n : ℕ, a (p*n) + d * (if p ∣ n then a (n/p) else 0) = a p * a n := by
  intro K _ _ hdeg ψ a
  have ha : a = coeff ψ := by
    funext n
    exact finsum_mem_eq_finite_toFinset_sum (fun I => ψ I)
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n)
  rw [ha]
  refine ⟨coeff_one ψ, ?_⟩
  intro p hp d D hd
  obtain ⟨z, hz⟩ := relation hdeg ψ p hp d hd
  have he : coeff ψ p = z := by
    simpa only [mul_one, if_neg hp.not_dvd_one, mul_zero, add_zero, coeff_one] using hz 1
  intro n
  rw [he]
  exact hz n

end NormRecurrence

namespace ThetaIntegration
open Ideal (absNorm span)
open scoped NumberField Classical

def delta (p : ℕ) : ℂ := if p % 3 = 1 then 1 else -1

structure Coefficients (N : ℕ) (a : ℕ → ℂ) : Prop where
  hN : 1 < N
  h3 : 3 ∣ N
  bound : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ)
  one : a 1 = 1
  zero : a 0 = 0
  bad : ∀ p, Nat.Prime p → p ∣ N → ∀ n, p ∣ n → a n = 0
  good : ∀ p, Nat.Prime p → ¬ p ∣ N → ∀ n,
    a (p*n) + delta p * (if p ∣ n then a (n/p) else 0) = a p * a n

theorem Coefficients.mul {N : ℕ} {a : ℕ → ℂ} (h : Coefficients N a)
    (i j : ℕ) (hc : i.Coprime j) : a (i*j) = a i * a j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h0 : i = 0
    · simp [h0,h.zero]
    by_cases h1 : i = 1
    · simp [h1,h.one]
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h1
    have hlt : k < i := by
      have hk0 : k ≠ 0 := fun e => h0 (by rw [hk,e,mul_zero])
      rw [hk]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
    have hpj := Nat.Coprime.of_dvd_left (show p ∣ i from ⟨_,hk⟩) hc
    have hkj := Nat.Coprime.of_dvd_left (show k ∣ i by rw [hk]; exact dvd_mul_left _ _) hc
    rw [hk,mul_assoc]
    by_cases hbad : p ∣ N
    · rw [h.bad p hp hbad _ (dvd_mul_right _ _), h.bad p hp hbad _ (dvd_mul_right _ _), zero_mul]
    rw [eq_sub_of_add_eq (h.good p hp hbad (k*j)),eq_sub_of_add_eq (h.good p hp hbad k),
      ih k hlt hkj]
    simp only [hpj.dvd_mul_right]
    by_cases hpk : p ∣ k
    · obtain ⟨v,hv⟩ := hpk
      have hvd : v ∣ k := by rw [hv]; exact dvd_mul_left _ _
      have hvlt := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (show k ≠ 0 from fun e => h0 (by rw [hk,e,mul_zero]))) hvd) hlt
      rw [if_pos (show p ∣ k from ⟨_,hv⟩),if_pos (show p ∣ k from ⟨_,hv⟩),
        hv,mul_assoc p v j,Nat.mul_div_cancel_left _ hp.pos,Nat.mul_div_cancel_left _ hp.pos,
        ih v hvlt (Nat.Coprime.of_dvd_left hvd hkj)]
      ring
    · rw [if_neg hpk,if_neg hpk]
      ring

theorem coefficients (K : Type) [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ) (hN : 1 < N) (h3 : 3 ∣ N)
    (hz : ∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N)
    (ho : ∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1)
    (hs : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)) :
    Coefficients N (fun n => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I) := by
  have hb := LinearBound.bound K hk N ψ hN hz ho hs
  obtain ⟨h1,hh⟩ := NormRecurrence.recurrence K hk ψ
  refine ⟨hN,h3,hb,h1,?_,?_,fun p hp hn => hh p hp (delta p) (hs p hp hn)⟩
  · simpa using hb 0
  · intro p hp hn n hd
    apply finsum_mem_eq_zero_of_forall_eq_zero
    intro I hi
    apply (hz I).mpr
    change absNorm I = n at hi
    rw [hi]
    exact fun hc => hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hc) hn

end ThetaIntegration

namespace ThetaIntegration
open DirichletCharacter
open scoped Classical
noncomputable section

structure Seed where
  f : ℕ
  hf : 0 < f
  χ : DirichletCharacter ℂ f
  prim : χ.IsPrimitive

end
end ThetaIntegration
namespace ThetaIntegration
open DirichletCharacter
open scoped Classical

structure Table (C N : ℕ) (X P : Type) [Fintype X] [Fintype P] where
  f : X → ℕ
  hf : ∀ x, f x ∣ C
  ψ : ∀ x, DirichletCharacter ℂ (f x)
  primitive : ∀ x, (ψ x).IsPrimitive
  distinct : ∀ x y, f x = f y → (∀ n : ℕ, ψ x n = ψ y n) → x = y
  deep : ∀ x p, Nat.Prime p → p ∣ N →
    p^2 ∣ f x ∧ (f x).factorization p = C.factorization p
  complete : ∀ χ : DirichletCharacter ℂ C,
    (∀ p : ℕ, p.Prime → p ∣ N → ¬ χ.conductor ∣ C / p) →
    ∃ x, changeLevel (hf x) (ψ x) = χ
  p : P → ℕ
  hp : ∀ i, (p i).Prime
  hinj : Function.Injective p
  S : X → Finset P
  hsupp : ∀ x i, i ∈ S x ↔ p i ∣ C ∧ ¬ p i ∣ f x
  e : P → ℕ
  he : ∀ x, ∀ i ∈ S x, C.factorization (p i) = e i + 1
  m : X → ℕ
  hm : ∀ x, 0 < m x
  support : ∀ x q, Nat.Prime q → q ∣ m x → q ∣ f x
  ratio : ∀ x, f x * m x * (∏ i ∈ S x, p i ^ (e i+1)) = C
  dual : Equiv.Perm X
  hfdual : ∀ x, f (dual x) = f x
  pair : ∀ x (n : ℤ), IsUnit (n : ZMod (f x)) →
    ψ x n * ψ (dual x) n = if (n : ZMod 3) = 1 then (1 : ℂ) else -1

end ThetaIntegration

namespace ThetaIntegration
open DirichletCharacter ZMod Matrix.SpecialLinearGroup
open scoped MatrixGroups Classical
noncomputable section

theorem gauss_pair {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) :
    gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar = χ (-1) * f := by
  have he : ZMod.dft (χ : ZMod f → ℂ) =
      fun y => χ⁻¹ (-y) * gaussSum χ stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have hh := ZMod.dft_dft (χ : ZMod f → ℂ)
  rw [he, ZMod.dft_mul_const, ZMod.dft_comp_neg (⇑(χ⁻¹) : ZMod f → ℂ)] at hh
  have h := congrFun hh 1
  dsimp only at h
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, neg_neg,
    AddChar.mulShift_one, smul_eq_mul] at h
  exact (mul_comm _ _).trans (h.trans (mul_comm _ _))

namespace Table
variable {N C : ℕ} {X P : Type} [Fintype X] [Fintype P] (D : Table C N X P)

lemma Sdual (x : X) : D.S (D.dual x) = D.S x := by
  ext i
  rw [D.hsupp,D.hsupp,D.hfdual]

lemma fpos (hc : 0 < C) (x : X) : 0 < D.f x := Nat.pos_of_dvd_of_pos (D.hf x) hc

lemma mdual (hc : 0 < C) (x : X) : D.m (D.dual x) = D.m x := by
  have he := (D.ratio (D.dual x)).trans (D.ratio x).symm
  rw [D.Sdual, D.hfdual] at he
  apply Nat.eq_of_mul_eq_mul_left (D.fpos hc x)
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos
    (fun i _ => pow_pos (D.hp i).pos (D.e i + 1))) he

lemma local_pair (x : X) (i : P) (hi : i ∈ D.S x) :
    D.ψ x (D.p i) * D.ψ (D.dual x) (D.p i) =
      if D.p i % 3 = 1 then (1 : ℂ) else -1 := by
  have hu : IsUnit (D.p i : ZMod (D.f x)) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((D.hp i).coprime_iff_not_dvd.mpr ((D.hsupp x i).mp hi).2)
  have h := D.pair x (D.p i) (by simpa only [Int.cast_natCast] using hu)
  simp only [Int.cast_natCast] at h
  have he : (D.p i : ZMod 3) = 1 ↔ D.p i % 3 = 1 := by
    rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,ZMod.val_one]
  simpa only [he] using h

def leftArg (γ : SL(2, ℤ)) : ℤ := (if γ 1 0 < 0 then -1 else 1) * γ 0 0
def rightArg (γ : SL(2, ℤ)) : ℤ := (if γ 1 0 < 0 then 1 else -1) * γ 1 1

lemma args {γ : SL(2, ℤ)} {f : ℕ} (hf : f ∣ (γ 1 0).natAbs) :
    (leftArg γ : ZMod f) * (rightArg γ : ZMod f) = -1 := by
  have hz : (γ 1 0 : ZMod f) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (Int.ofNat_dvd.mpr hf)
      (by rw [Int.natCast_natAbs]; exact abs_dvd_self _)
  have det : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hdet := congrArg (fun z : ℤ => (z : ZMod f)) det
  simp only [Int.cast_sub,Int.cast_mul,hz,mul_zero,sub_zero,Int.cast_one] at hdet
  unfold leftArg rightArg
  split <;> simp [hdet]

lemma arg_sign (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) (h3 : 3 ∣ (γ 1 0).natAbs) :
    (if (rightArg γ : ZMod 3) = 1 then (1 : ℂ) else -1) = -Next13.datumSign γ := by
  have hc' : (γ 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hd : (γ 1 1 : ZMod 3) ≠ 0 := by
    intro h
    have hh := args h3
    simp [rightArg,h] at hh
  unfold rightArg Next13.datumSign Next13.sign
  by_cases hn : γ 1 0 < 0
  · rw [if_pos hn, abs_of_neg (show (γ 1 0 : ℝ) < 0 by exact_mod_cast hn)]
    push_cast
    field_simp
    <;> ring
  · have hp : 0 < γ 1 0 := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hc)
    rw [if_neg hn, abs_of_pos (show 0 < (γ 1 0 : ℝ) by exact_mod_cast hp)]
    have hiff : -(γ 1 1 : ZMod 3) = 1 ↔ (γ 1 1 : ZMod 3) ≠ 1 :=
      (by decide : ∀ z : ZMod 3, z ≠ 0 → (-z = 1 ↔ z ≠ 1)) _ hd
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_one,neg_one_mul,hiff,Complex.ofReal_intCast]
    split_ifs <;> first | contradiction | (field_simp <;> ring)

lemma global_pair {γ : SL(2, ℤ)} (D : Table (γ 1 0).natAbs N X P)
    (hc : γ 1 0 ≠ 0) (h3 : 3 ∣ (γ 1 0).natAbs) (x : X) :
    D.ψ (D.dual x) (rightArg γ) =
      -Next13.datumSign γ * D.ψ x (-1) * D.ψ x (leftArg γ) := by
  have he := args (D.hf x)
  have hu : IsUnit (rightArg γ : ZMod (D.f x)) := by
    refine isUnit_of_dvd_one ⟨-(leftArg γ : ZMod (D.f x)),?_⟩
    rw [mul_neg,mul_comm,he,neg_neg]
  have h := (D.pair x (rightArg γ) hu).trans (arg_sign γ hc h3)
  rw [← h]
  calc
    _ = D.ψ (D.dual x) (rightArg γ) * D.ψ x ((rightArg γ : ZMod (D.f x)) *
          leftArg γ * (-1)) := by
      rw [mul_comm (rightArg γ : ZMod (D.f x)), he, neg_mul_neg,one_mul,map_one,mul_one]
    _ = _ := by rw [map_mul,map_mul]; ring

end Table
end
end ThetaIntegration

namespace ThetaIntegration
open Weight01 Next13 Matrix.SpecialLinearGroup
open scoped MatrixGroups Classical
noncomputable section
namespace Table

variable {X P : Type} [Fintype X] [Fintype P] {γ : SL(2, ℤ)}
    {N : ℕ} {a : ℕ → ℂ} (D : Table (γ 1 0).natAbs N X P) (hc : γ 1 0 ≠ 0)

def label (x : X) : Seed :=
  ⟨D.f x,D.fpos (Int.natAbs_pos.mpr hc) x,D.ψ x,D.primitive x⟩

def tau (x : X) : ℂ :=
  letI : NeZero (D.f x) := ⟨(D.fpos (Int.natAbs_pos.mpr hc) x).ne'⟩
  gaussSum (D.ψ x) ZMod.stdAddChar

def tauBar (x : X) : ℂ :=
  letI : NeZero (D.f x) := ⟨(D.fpos (Int.natAbs_pos.mpr hc) x).ne'⟩
  gaussSum (D.ψ x)⁻¹ ZMod.stdAddChar

def root (x : X) : ℂ :=
  D.tau hc x * D.tauBar hc (D.dual x) / (Complex.I * D.f x)

structure Reflection (a : ℕ → ℂ) where
  W : X → ℂ → ℂ
  entire : ∀ x, Differentiable ℂ (W x)
  line : ∀ x, ∀ t : ℝ, let s := (3 : ℂ) + t * Complex.I
    HasSum (twistTerm a (D.f x) (D.ψ x) s) (W x s)
  fe : ∀ x, ∀ t : ℝ, let s := (3 : ℂ) + t * Complex.I
    W x (1-s) = D.root hc x * W (D.dual x) s

variable (h : Coefficients N a) (h3 : 3 ∣ (γ 1 0).natAbs) (V : D.Reflection hc a)

def packet : Packet X P (datumSign γ) where
  dual := D.dual
  L x := D.ψ x (leftArg γ)
  R x := D.ψ x (rightArg γ)
  b x := a (D.m x) / (Nat.totient (D.f x) : ℂ)
  τ := D.tau hc
  τbar := D.tauBar hc
  parity x := D.ψ x (-1)
  f x := D.f x
  ε := D.root hc
  W := V.W
  p := D.p
  D i := delta (D.p i)
  a i := a (D.p i ^ (D.e i+1))
  prev i := a (D.p i ^ D.e i)
  t i := a (D.p i)
  χ x i := D.ψ x (D.p i)
  S := D.S
  hS := D.Sdual
  hb x := by rw [D.mdual (Int.natAbs_pos.mpr hc),D.hfdual]
  hp := D.hp
  hD i := by unfold delta; split <;> norm_num
  hχ := D.local_pair
  hf x := Nat.cast_ne_zero.mpr (D.fpos (Int.natAbs_pos.mpr hc) x).ne'
  hτ x := by
    letI : NeZero (D.f x) := ⟨(D.fpos (Int.natAbs_pos.mpr hc) x).ne'⟩
    exact gauss_pair _ (D.primitive x)
  hε x := div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero
    (Nat.cast_ne_zero.mpr (D.fpos (Int.natAbs_pos.mpr hc) x).ne'))
  hL := D.global_pair hc h3
  entire := V.entire
  hFE := V.fe

def labels (coef : Coefficients N a) : Labels a γ (D.packet hc h3 V) where
  deleted := N
  h3 := coef.h3
  hdel := lt_trans Nat.one_pos coef.hN
  hc := hc
  f := D.f
  ψ := D.ψ
  primitive := D.primitive
  distinct := D.distinct
  hf := D.hf
  deep := D.deep
  hcast _ := rfl
  hv _ _ := rfl
  hsupp := D.hsupp
  hinj := D.hinj
  e := D.e
  he := D.he
  m := D.m
  hm := D.hm
  ratio := D.ratio
  ht _ := rfl
  hd _ := rfl
  ha _ := rfl
  hb _ := rfl
  hwt _ := rfl
  hL _ := by simp only [packet,leftArg,Int.cast_mul]
  hR _ := by simp only [packet,rightArg,Int.cast_mul]
  hpar _ := rfl
  hzero := coef.zero
  hone := coef.one
  bad := coef.bad
  recu i := coef.good _ (D.hp i)
  primitiveLine := V.line

end Table
end
end ThetaIntegration


noncomputable section
namespace IdealPoisson
open Filter Set Asymptotics HurwitzZeta MeasureTheory
open scoped Topology Classical

/-- Index n denotes the ideal norm n+1. No restriction on the bad factors. -/
structure Spectrum where
  a : ℕ → ℂ
  c : ℝ
  pos : 0 < c
  abs : Summable (fun n : ℕ => ‖a n‖ / (c * (n+1 : ℝ)) ^ (3 : ℝ))

namespace Spectrum
variable (A : Spectrum)
def p (n : ℕ) := A.c * (n+1 : ℝ)
def term (n : ℕ) (t : ℝ) := A.a n * (Real.exp (-A.p n*t) : ℂ)
def F (t : ℝ) := ∑' n, A.term n t
def W := mellin A.F

lemma lower (n : ℕ) : A.c ≤ A.p n := by
  unfold p
  nlinarith [A.pos, mul_nonneg A.pos.le (Nat.cast_nonneg (α := ℝ) n)]

lemma term_norm (n : ℕ) (t : ℝ) :
    ‖A.term n t‖ = ‖A.a n‖ * Real.exp (-A.p n*t) := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]

theorem expSum (t : ℝ) (ht : 0 < t) : Summable (fun n => A.term n t) := by
  refine (A.abs.mul_right (6/t^3)).of_norm_bounded ?_
  intro n
  have hp := A.pos.trans_le (A.lower n)
  have h := Real.pow_div_factorial_le_exp _ (mul_pos hp ht).le 3
  norm_num [Nat.factorial] at h
  rw [term_norm, neg_mul, Real.exp_neg]
  change ‖A.a n‖ * (Real.exp (A.p n * t))⁻¹ ≤ ‖A.a n‖ / A.p n ^ (3:ℝ) * (6/t^3)
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ ‖A.a n‖ * ((A.p n * t)^3 / 6)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h
    _ = _ := by field_simp

lemma continuous : ContinuousOn A.F (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have ht' : 0 < t/2 := by positivity
  have hs : Summable (fun n => ‖A.term n (t/2)‖) := (A.expSum _ ht').norm
  have h : ContinuousOn A.F (Ioi (t/2)) := by
    unfold F
    refine continuousOn_tsum (fun n => ?_) hs ?_
    · unfold term
      fun_prop
    · intro n x hx
      rw [term_norm, term_norm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt hx) (neg_nonpos.mpr
          (A.pos.le.trans (A.lower n))))) (norm_nonneg _)
  exact (h.continuousAt (Ioi_mem_nhds (show t/2 < t by linarith))).continuousWithinAt

lemma rapid (r : ℝ) : A.F =O[atTop] (fun t : ℝ => t ^ r) := by
  apply IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop
    (show 0 < A.c / 2 from half_pos A.pos) r).isBigO
  refine isBigO_iff.mpr ⟨∑' n, ‖A.term n 1‖, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.abs_exp]
  have hs : Summable (fun n => ‖A.term n 1‖) := (A.expSum 1 one_pos).norm
  apply tsum_of_norm_bounded (hs.hasSum.mul_right _)
  intro n
  rw [term_norm, term_norm, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr (A.lower n)) (show 0 ≤ t by linarith),
    mul_nonneg (A.pos.le.trans (A.lower n)) (sub_nonneg.mpr ht)]

theorem right (t : ℝ) :
    let s := (3:ℂ) + t * Complex.I
    HasSum (fun n => Complex.Gamma s * A.a n / (A.p n : ℂ)^s) (A.W s) := by
  intro s
  have hr : s.re = 3 := by simp [s]
  refine hasSum_mellin (F := A.F) (p := A.p) (a := A.a)
    (fun n => Or.inr (A.pos.trans_le (A.lower n))) (by rw [hr]; norm_num)
    (fun t ht => (A.expSum t ht).hasSum) ?_
  rw [hr]
  exact A.abs
open scoped NumberField in
def ideals {K : Type} [Field K] [NumberField K] (ψ : Ideal (𝓞 K) →* ℂ)
    (χ : ℕ → ℂ) (n : ℕ) : ℂ :=
  χ (n+1) * ∑ᶠ J ∈ {J : Ideal (𝓞 K) | Ideal.absNorm J = n+1}, ψ J

end Spectrum

structure Cell where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  x : UnitAddCircle
  y : UnitAddCircle
  w : ℂ

namespace Cell
def primal (B : Cell) (t : ℝ) : ℂ :=
  B.w * ↑(evenKernel B.x (B.a*t) * evenKernel B.y (B.b*t))
def dual (B : Cell) (t : ℝ) : ℂ :=
  B.w * ↑((cosKernel B.x (t/B.a) / Real.sqrt B.a) *
    (cosKernel B.y (t/B.b) / Real.sqrt B.b))

lemma one_axis (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (x : UnitAddCircle) :
    evenKernel x (a*(1/t)) = Real.sqrt t / Real.sqrt a * cosKernel x (t/a) := by
  rw [evenKernel_functional_equation, mul_one_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_div ha.le, one_div, inv_div, one_div, inv_div]

lemma transform (B : Cell) (t : ℝ) (ht : 0 < t) :
    B.primal (1/t) = (t : ℂ) * B.dual t := by
  unfold primal dual
  rw [one_axis _ _ B.ha ht, one_axis _ _ B.hb ht]
  have h (x y a b : ℝ) : Real.sqrt t / a * x * (Real.sqrt t / b * y) =
      t * (x / a * (y / b)) := by
    calc
      _ = Real.sqrt t ^ 2 * (x / a * (y / b)) := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]
  rw [h, Complex.ofReal_mul]
  ring
end Cell

/-- Both expansions are at ordinary positive argument. Neither assumes a
reflection in t or an identity of Mellin transforms. -/
structure Tiles (A B : Spectrum) (ε : ℂ) where
  n : ℕ
  cell : Fin n → Cell
  nz : ε ≠ 0
  primal : ∀ t : ℝ, 0 < t → A.F t = ∑ i, (cell i).primal t
  dual : ∀ t : ℝ, 0 < t → ε * B.F t = ∑ i, (cell i).dual t

namespace Tiles
variable {A B : Spectrum} {ε : ℂ} (T : Tiles A B ε)

def pair (T : Tiles A B ε) : WeakFEPair ℂ where
  f := A.F
  g := B.F
  k := 1
  ε := ε
  f₀ := 0
  g₀ := 0
  hf_int := A.continuous.locallyIntegrableOn measurableSet_Ioi
  hg_int := B.continuous.locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := T.nz
  hf_top r := by simpa only [sub_zero] using A.rapid r
  hg_top r := by simpa only [sub_zero] using B.rapid r
  h_feq t ht := by
    rw [Real.rpow_one, smul_eq_mul, mul_comm ε, mul_assoc, T.dual t ht,
      T.primal _ (one_div_pos.mpr ht), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (T.cell i).transform t ht)

include T in
theorem primitive : Differentiable ℂ A.W ∧ Differentiable ℂ B.W ∧
    ∀ s : ℂ, A.W (1-s) = ε * B.W s := by
  have h : IsStrongFEPair T.pair := ⟨rfl,rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have hd := h.differentiable_Λ
    rw [h.Λ_eq] at hd
    exact hd
  · have hd := h.symm.differentiable_Λ
    rw [h.symm_Λ_eq] at hd
    exact hd
  · intro s
    have he := T.pair.functional_equation s
    rw [h.Λ_eq, h.symm_Λ_eq, smul_eq_mul] at he
    change mellin A.F ((↑(1:ℝ) : ℂ) - s) = ε * mellin B.F s at he
    rw [Complex.ofReal_one] at he
    exact he

end Tiles

theorem packet {X : Type} (A : X → Spectrum) (dual : Equiv.Perm X)
    (ε : X → ℂ) (D : ∀ x, Tiles (A x) (A (dual x)) (ε x)) :
    (∀ x, Differentiable ℂ (A x).W) ∧
    (∀ x, ∀ t : ℝ, let s := (3 : ℂ) + t * Complex.I
      (A x).W (1-s) = ε x * (A (dual x)).W s) :=
  ⟨fun x => (D x).primitive.1, fun x _ => (D x).primitive.2.2 _⟩

end IdealPoisson

namespace IdealPoisson
open scoped Classical

def twist (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ))
    (f : ℕ) (hf : 0 < f) (ψ : DirichletCharacter ℂ f) : Spectrum where
  a n := a (n+1) * ψ ((n+1 : ℕ) : ZMod f)
  c := ((f:ℝ) / (2 * Real.pi))⁻¹
  pos := by positivity
  abs := by
    let c := ((f:ℝ) / (2 * Real.pi))⁻¹
    have hc : 0 < c := by unfold c; positivity
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide))
    refine (hs.mul_left (1 / c ^ 3)).of_norm_bounded ?_
    intro n
    have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    have hw : ‖a (n+1) * ψ ((n+1 : ℕ) : ZMod f)‖ ≤ ((n+1 : ℕ):ℝ) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (ha _)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤
      ‖a (n+1) * ψ ((n+1 : ℕ) : ZMod f)‖ / (c * (n+1 : ℝ)) ^ (3:ℝ)),
      show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    refine (div_le_div_of_nonneg_right hw (pow_nonneg (mul_nonneg hc.le (by positivity)) 3)).trans_eq ?_
    rw [show (n+1:ℝ) = ((n+1:ℕ):ℝ) by simp]
    field_simp

theorem primitiveLine (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ))
    (f : ℕ) (hf : 0 < f) (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    let s := (3:ℂ) + t * Complex.I
    HasSum (fun n : ℕ => Complex.Gamma s * ((f : ℂ)/(2 * Real.pi))^s * a n *
      ψ n * (n : ℂ)^(-s)) ((twist a ha f hf ψ).W s) := by
  intro s
  have h0 : a 0 = 0 := norm_le_zero_iff.mp (by simpa using ha 0)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, h0, mul_zero, zero_mul, sub_zero]
  refine ((twist a ha f hf ψ).right t).congr_fun ?_
  intro n
  symm
  let d := (f:ℝ)/(2*Real.pi)
  have hd : 0 ≤ d := by unfold d; positivity
  have hx : 0 ≤ (n+1:ℝ) := by positivity
  change Complex.Gamma s * (a (n+1) * ψ ((n+1 : ℕ) : ZMod f)) /
    (↑(d⁻¹ * (n+1:ℝ)) : ℂ)^s = _
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hd) hx,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hd, Complex.cpow_neg]
  unfold d
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

end IdealPoisson

namespace IdealPoisson
open HurwitzZeta Function Set
open scoped Classical

namespace Cell

def q (B : Cell) (u v : ℝ) (z : ℤ × ℤ) :=
  Real.pi * ((z.1 : ℝ)+u)^2 * B.a + Real.pi * ((z.2 : ℝ)+v)^2 * B.b

def qDual (B : Cell) (z : ℤ × ℤ) :=
  Real.pi * (z.1:ℝ)^2 / B.a + Real.pi * (z.2:ℝ)^2 / B.b

def phase (u : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * u * n)

def wt (B : Cell) (u v : ℝ) (z : ℤ × ℤ) : ℂ :=
  B.w * ((phase u z.1 / Real.sqrt B.a) * (phase v z.2 / Real.sqrt B.b))

private lemma paired (w : ℂ) {g h : ℤ → ℂ} {a b : ℂ} (hg : HasSum g a) (hh : HasSum h b) :
    HasSum (fun z : ℤ × ℤ => w * (g z.1 * h z.2)) (w * (a*b)) :=
  (hg.mul hh (summable_mul_of_summable_norm hg.summable.norm hh.summable.norm)).mul_left w

private lemma ev_axis (u t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => (Real.exp (-Real.pi * ((n:ℝ)+u)^2 * t):ℂ))
      (evenKernel u t:ℂ) := Complex.hasSum_ofReal.mpr (hasSum_int_evenKernel u ht)

private lemma co_axis (u t a : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => phase u n * (Real.exp (-Real.pi * (n:ℝ)^2 * t):ℂ) / a)
      ((cosKernel u t / a : ℝ):ℂ) := by
  rw [Complex.ofReal_div]
  exact (hasSum_int_cosKernel u ht).div_const (a:ℂ)

set_option maxHeartbeats 400000 in
theorem primal_sum (B : Cell) (u v : ℝ) (hu : (u : UnitAddCircle) = B.x)
    (hv : (v : UnitAddCircle) = B.y) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => B.w * (Real.exp (-B.q u v z * t) : ℂ))
      (B.primal t) := by
  have h := paired B.w (ev_axis u _ (mul_pos B.ha ht)) (ev_axis v _ (mul_pos B.hb ht))
  rw [hu,hv] at h
  unfold primal
  rw [Complex.ofReal_mul]
  refine h.congr_fun ?_
  intro z
  have he : -B.q u v z * t =
      -Real.pi * ((z.1:ℝ)+u)^2 * (B.a*t) + -Real.pi * ((z.2:ℝ)+v)^2 * (B.b*t) := by
    unfold q
    ring
  rw [he,Real.exp_add,Complex.ofReal_mul]

set_option maxHeartbeats 400000 in
theorem dual_sum (B : Cell) (u v : ℝ) (hu : (u : UnitAddCircle) = B.x)
    (hv : (v : UnitAddCircle) = B.y) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => B.wt u v z * (Real.exp (-B.qDual z * t) : ℂ))
      (B.dual t) := by
  have h := paired B.w (co_axis u _ (Real.sqrt B.a) (div_pos ht B.ha))
    (co_axis v _ (Real.sqrt B.b) (div_pos ht B.hb))
  rw [hu,hv] at h
  unfold dual
  rw [Complex.ofReal_mul]
  refine h.congr_fun ?_
  intro z
  have he : -B.qDual z * t =
      -Real.pi * (z.1:ℝ)^2 * (t / B.a) + -Real.pi * (z.2:ℝ)^2 * (t / B.b) := by
    unfold qDual
    ring
  rw [he,Real.exp_add,Complex.ofReal_mul]
  unfold wt
  ring


end Cell

def Shell {n : ℕ} (A : Spectrum) (d : ℂ) (Q : Fin n → ℤ × ℤ → ℝ)
    (w : Fin n → ℤ × ℤ → ℂ) : Prop :=
  ∀ r : ℝ, (∑ i, ∑' z : Q i ⁻¹' {r}, w i z) =
    extend A.p (fun k => d * A.a k) 0 r

theorem shell_sum {n : ℕ} (A : Spectrum) (d : ℂ)
    (Q : Fin n → ℤ × ℤ → ℝ) (w : Fin n → ℤ × ℤ → ℂ)
    (h : Shell A d Q w) (t : ℝ) (ht : 0 < t) (V : Fin n → ℂ)
    (hs : ∀ i, HasSum (fun z => w i z * (Real.exp (-Q i z * t) : ℂ)) (V i)) :
    d * A.F t = ∑ i, V i := by
  have inj : Injective A.p := by
    intro x y he
    have he' := mul_left_cancel₀ A.pos.ne' (show A.c * (x+1:ℝ) = A.c * (y+1:ℝ) from he)
    exact_mod_cast add_right_cancel he'
  have h1 := (hasSum_extend_zero inj).mpr ((A.expSum t ht).hasSum.mul_left d)
  have h2 := hasSum_sum (s := Finset.univ) (fun i _ => (hs i).tsum_fiberwise (Q i))
  refine h1.unique (h2.congr_fun ?_)
  intro r
  have hh (i : Fin n) :
      (∑' z : Q i ⁻¹' {r}, w i z * (Real.exp (-Q i z * t) : ℂ)) =
      (∑' z : Q i ⁻¹' {r}, w i z) * (Real.exp (-r * t) : ℂ) := by
    rw [← tsum_mul_right]
    apply tsum_congr
    intro z
    rw [show Q i z = r from z.property]
  simp only [hh, ← Finset.sum_mul, h r]
  by_cases hr : ∃ k, A.p k = r
  · obtain ⟨k,rfl⟩ := hr
    rw [inj.extend_apply, inj.extend_apply]
    unfold Spectrum.term
    ring
  · rw [extend_apply' _ _ _ hr, extend_apply' _ _ _ hr]
    simp

def tiles_of_shell {n : ℕ} {A B : Spectrum} {ε : ℂ} (he : ε ≠ 0)
    (C : Fin n → Cell) (u v : Fin n → ℝ)
    (hu : ∀ i, (u i : UnitAddCircle) = (C i).x)
    (hv : ∀ i, (v i : UnitAddCircle) = (C i).y)
    (h : Shell A 1 (fun i => (C i).q (u i) (v i)) (fun i _ => (C i).w))
    (k : Shell B ε (fun i => (C i).qDual) (fun i => (C i).wt (u i) (v i))) :
    Tiles A B ε where
  n := n
  cell := C
  nz := he
  primal t ht := by
    simpa only [one_mul] using shell_sum _ _ _ _ h t ht (fun i => (C i).primal t)
      (fun i => (C i).primal_sum _ _ (hu i) (hv i) t ht)
  dual t ht := shell_sum _ _ _ _ k t ht (fun i => (C i).dual t)
    (fun i => (C i).dual_sum _ _ (hu i) (hv i) t ht)

end IdealPoisson



namespace IdealPoisson
open scoped Classical
noncomputable section

structure Binary where
  A : ℤ
  B : ℤ
  C : ℤ
  M : ℕ
  w : ℤ × ℤ → ℂ
  hA : 0 < A
  hD : 0 < 4*A*C-B^2
  hM : 0 < M
  hz : w (0,0) = 0
  per : ∀ x y : ℤ × ℤ, w (x+M • y) = w x

namespace Binary
variable (P : Binary)
def Q (z : ℤ × ℤ) := P.A*z.1^2 + P.B*z.1*z.2 + P.C*z.2^2
def D : ℤ := 4*P.A*P.C-P.B^2
def L : ℕ := 2 * P.A.toNat * P.M
lemma L_pos : 0 < P.L := by
  have h := P.hA
  have hm := P.hM
  unfold L
  exact mul_pos (mul_pos (by decide) (by omega : 0 < P.A.toNat)) hm
lemma L_cast : (P.L : ℤ) = 2 * P.A * P.M := by
  simp [L, Int.toNat_of_nonneg P.hA.le]

lemma complete (z : ℤ × ℤ) :
    4*P.A*P.Q z = (2*P.A*z.1+P.B*z.2)^2 + P.D*z.2^2 := by
  unfold Q D
  ring

lemma pos {z : ℤ × ℤ} (h : z ≠ (0,0)) : 0 < P.Q z := by
  have hA := P.hA
  have hD : 0 < P.D := P.hD
  apply pos_of_mul_pos_right _ (show 0 ≤ 4 * P.A by positivity)
  rw [complete]
  by_cases h2 : z.2 = 0
  · have h1 : z.1 ≠ 0 := fun hz => h (Prod.ext hz h2)
    simp only [h2, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (mul_ne_zero (by positivity) h1)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD (sq_pos_of_ne_zero h2))

abbrev Residue := Fin P.M × Fin P.L
def point (i : P.Residue) : ℤ × ℤ := (i.1.val,i.2.val)
def lift (i : P.Residue) (u : ℤ × ℤ) : ℤ × ℤ :=
  ((i.1.val : ℤ) + P.M * (u.1-P.B*u.2), (i.2.val : ℤ) + P.L*u.2)

lemma weight (i : P.Residue) (u : ℤ × ℤ) :
    P.w (P.lift i u) = P.w (P.point i) := by
  rw [← P.per (P.point i) (u.1-P.B*u.2,2*P.A*u.2)]
  congr 1
  ext <;> simp [lift,point,nsmul_eq_mul,P.L_cast] <;> ring

private lemma residue {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ∃ (i : Fin m) (k : ℤ), (i.val:ℤ) + m*k = x := by
  have hp : (0:ℤ) < m := by omega
  have h := Int.emod_nonneg x hp.ne'
  have h' := Int.emod_lt_of_pos x hp
  refine ⟨⟨(x % m).toNat,by omega⟩,x/m,?_⟩
  simp only [Int.toNat_of_nonneg h, Int.emod_add_mul_ediv]

private lemma unique {m : ℕ} {i j : Fin m} {a b : ℤ}
    (h : (i.val:ℤ) + m*a = (j.val:ℤ) + m*b) : i = j ∧ a = b := by
  have hp : (0:ℤ) < m := by omega
  have h' := congrArg (· % (m:ℤ)) h
  simp only [Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ i.val) (by omega : (i.val:ℤ) < m),
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ j.val) (by omega : (j.val:ℤ) < m)] at h'
  obtain rfl : i = j := Fin.ext (by omega)
  exact ⟨rfl, mul_left_cancel₀ hp.ne' (add_left_cancel h)⟩

def decomp : P.Residue × (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  Equiv.ofBijective (fun z => P.lift z.1 z.2) (by
    constructor
    · rintro ⟨⟨i,j⟩,x,y⟩ ⟨⟨i',j'⟩,x',y'⟩ h
      change P.lift (i,j) (x,y) = P.lift (i',j') (x',y') at h
      unfold lift at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := unique h.2
      obtain ⟨rfl,hx⟩ := unique h.1
      rw [sub_left_inj.mp hx]
    · rintro ⟨x,y⟩
      obtain ⟨i,a,ha⟩ := residue P.hM x
      obtain ⟨j,b,hb⟩ := residue P.L_pos y
      refine ⟨((i,j),a+P.B*b,b),?_⟩
      simp only [lift, add_sub_cancel_right, ha, hb])

def u (i : P.Residue) : ℝ :=
  (2*(P.A:ℝ)*i.1.val + P.B*i.2.val)/(P.L:ℝ)
def v (i : P.Residue) : ℝ := (i.2.val:ℝ)/P.L

lemma diagonal (i : P.Residue) (z : ℤ × ℤ) :
    (P.Q (P.lift i z):ℝ) = P.A * (P.M:ℝ)^2 * ((z.1:ℝ)+P.u i)^2 +
      P.A * (P.M:ℝ)^2 * P.D * ((z.2:ℝ)+P.v i)^2 := by
  have hA : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hM : (0:ℝ) < P.M := by exact_mod_cast P.hM
  have hl : (P.L:ℝ) = 2 * P.A * P.M := by exact_mod_cast P.L_cast
  unfold Q lift u v D
  push_cast
  rw [hl]
  field_simp
  ring

end Binary
end
end IdealPoisson

namespace IdealPoisson
open Function Set
open scoped Classical
namespace Binary
variable (P : Binary)

noncomputable def cell (A : Spectrum) (i : P.Residue) : Cell where
  a := A.c * P.A * (P.M:ℝ)^2 / Real.pi
  b := A.c * P.A * (P.M:ℝ)^2 * P.D / Real.pi
  ha := by
    have hc := A.pos
    have ha := P.hA
    have hm := P.hM
    positivity
  hb := by
    have hc := A.pos
    have ha := P.hA
    have hm := P.hM
    have : 0 < P.D := P.hD
    positivity
  x := P.u i
  y := P.v i
  w := P.w (P.point i)

lemma frequency (A : Spectrum) (i : P.Residue) (z : ℤ × ℤ) :
    (P.cell A i).q (P.u i) (P.v i) z = A.c * P.Q (P.lift i z) := by
  rw [P.diagonal]
  simp only [cell, Cell.q]
  field_simp


lemma heat (A : Spectrum) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => P.w z * (Real.exp (-(A.c * P.Q z) * t) : ℂ))
      (∑ i, (P.cell A i).primal t) := by
  let f (z : ℤ × ℤ) := P.w z * (Real.exp (-(A.c * P.Q z) * t) : ℂ)
  have h (i : P.Residue) :
      HasSum (fun z => f (P.lift i z)) ((P.cell A i).primal t) := by
    refine ((P.cell A i).primal_sum (P.u i) (P.v i) rfl rfl t ht).congr_fun ?_
    intro z
    unfold f
    rw [P.weight, P.frequency]
    rfl
  have hs : Summable (fun z : P.Residue × (ℤ × ℤ) => f (P.lift z.1 z.2)) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (h i).summable.norm, (hasSum_fintype _).summable⟩
  apply P.decomp.hasSum_iff.mp
  have hu := hs.hasSum.prod_fiberwise h
  rw [← hu.unique (hasSum_fintype _)]
  exact hs.hasSum

noncomputable def coeff (n : ℤ) := ∑' z : {z : ℤ × ℤ // P.Q z = n}, P.w z

lemma coeff_nonpos {n : ℤ} (hn : n ≤ 0) : P.coeff n = 0 := by
  unfold coeff
  apply HasSum.tsum_eq
  refine hasSum_zero.congr_fun ?_
  intro z
  have hz : z.val = (0,0) := by
    by_contra h
    exact (not_lt.mpr hn) (z.property ▸ P.pos h)
  rw [hz, P.hz]

lemma heat_coeff (A : Spectrum) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => P.coeff n * (Real.exp (-(A.c * n) * t) : ℂ))
      (∑ i, (P.cell A i).primal t) := by
  refine ((P.heat A t ht).tsum_fiberwise P.Q).congr_fun ?_
  intro n
  unfold coeff
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  rw [show P.Q z = n from z.property]

theorem expand {k : ℕ} (A : Spectrum) (G : Fin k → Binary)
    (hc : ∀ n : ℕ, A.a n = ∑ i, (G i).coeff ((n:ℤ)+1))
    (t : ℝ) (ht : 0 < t) :
    A.F t = ∑ i, ∑ j, ((G i).cell A j).primal t := by
  let e : ℕ → ℤ := fun n => (n:ℤ)+1
  have hi : Injective e := by
    intro x y he
    unfold e at he
    omega
  have h := (hasSum_extend_zero hi).mpr (A.expSum t ht).hasSum
  have g := hasSum_sum (s := Finset.univ) (fun i _ => (G i).heat_coeff A t ht)
  refine h.unique (g.congr_fun ?_)
  intro n
  by_cases hn : ∃ j, e j = n
  · obtain ⟨j,rfl⟩ := hn
    rw [hi.extend_apply, ← Finset.sum_mul]
    simp only [Spectrum.term, Spectrum.p, hc, e, Int.cast_add, Int.cast_natCast, Int.cast_one]
  · have hl : n ≤ 0 := by
      by_contra hh
      exact hn ⟨n.toNat-1, by unfold e; omega⟩
    rw [extend_apply' _ _ _ hn]
    simp [fun i => (G i).coeff_nonpos hl]

end Binary
end IdealPoisson

namespace IdealPoisson
open scoped Classical NumberField
namespace Binary
variable (P : Binary)

noncomputable def twisted (f : ℕ) (hf : 0 < f) (ψ : DirichletCharacter ℂ f) : Binary where
  A := P.A
  B := P.B
  C := P.C
  M := P.M * f
  w z := P.w z * ψ (P.Q z)
  hA := P.hA
  hD := P.hD
  hM := mul_pos P.hM hf
  hz := by rw [P.hz, zero_mul]
  per x y := by
    have hw : P.w (x + (P.M*f) • y) = P.w x := by rw [mul_smul, P.per]
    rw [hw]
    have hq : (↑(P.Q (x + (P.M*f) • y)) : ZMod f) = (P.Q x : ZMod f) := by
      simp [Q, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul]
    rw [hq]

theorem twisted_coeff (f : ℕ) (hf : 0 < f) (ψ : DirichletCharacter ℂ f) (n : ℕ) :
    (P.twisted f hf ψ).coeff n = P.coeff n * ψ n := by
  change (∑' z : {z : ℤ × ℤ // P.Q z = (n:ℤ)}, P.w z * ψ (P.Q z)) = _
  unfold coeff
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  rw [z.property, Int.cast_natCast]

noncomputable def cells {k : ℕ} (G : Fin k → Binary) (A : Spectrum)
    (i : Σ j, (G j).Residue) : Cell := (G i.1).cell A i.2

theorem flattened {k : ℕ} (A : Spectrum) (G : Fin k → Binary)
    (hc : ∀ n : ℕ, A.a n = ∑ i, (G i).coeff ((n:ℤ)+1))
    (t : ℝ) (ht : 0 < t) :
    A.F t = ∑ i, (cells G A i).primal t := by
  rw [expand A G hc t ht, Fintype.sum_sigma]
  rfl

theorem from_weighted_shells (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n:ℝ))
    (N : ℕ) (hN : 1 < N)
    (hw : ∃ (k : ℕ) (A B C : Fin k → ℤ) (w : Fin k → ℤ × ℤ → ℂ),
      (∀ i, 0 < A i ∧ 0 < 4*A i*C i-B i^2 ∧ w i (0,0) = 0 ∧
        ∀ x y : ℤ × ℤ, w i (x + N • y) = w i x) ∧
      ∀ n : ℕ, n ≠ 0 → a n =
        ∑ i, ∑' z : {z : ℤ × ℤ // A i*z.1^2+B i*z.1*z.2+C i*z.2^2 = (n : ℤ)}, w i z.val)
    (f : ℕ) (hf : 0 < f) (ψ : DirichletCharacter ℂ f) :
    ∃ (k : ℕ) (G : Fin k → Binary),
      ∀ t : ℝ, 0 < t →
        (twist a ha f hf ψ).F t =
        ∑ i, (cells G (twist a ha f hf ψ) i).primal t := by
  obtain ⟨k,A,B,C,w,H,h⟩ := hw
  let G : Fin k → Binary := fun i =>
    ⟨A i,B i,C i,N,w i,(H i).1,(H i).2.1,by omega,(H i).2.2.1,(H i).2.2.2⟩
  refine ⟨k,fun i => (G i).twisted f hf ψ,flattened _ _ ?_⟩
  intro n
  rw [show (n:ℤ)+1 = (↑(n+1:ℕ):ℤ) by simp]
  simp only [twisted_coeff, ← Finset.sum_mul]
  change a (n+1) * ψ ((n+1:ℕ):ZMod f) = _
  rw [h (n+1) (Nat.succ_ne_zero n)]
  rfl

end Binary
end IdealPoisson



/-!
Finite weighted binary theta transform, for either signature.
Take R = ZMod c. Absorb the invertible phase coefficient into A,B,C.
For determinant D before scaling take t = c/(D N), so μ = t det
is a unit multiple of c/N. The two cancellations use the columns of
the adjugate. No division by two is needed, even at even modulus.
-/

namespace ThetaBinary

variable {R : Type*} [CommRing R] [Fintype R]

private theorem cancelShift {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G → ℂ) (u : G) (v : ℂ) (hv : v ≠ 1)
    (h : ∀ x, F (x + u) = v * F x) : ∑ x, F x = 0 := by
  have he : v * ∑ x, F x = ∑ x, F x := by
    rw [Finset.mul_sum]
    simp_rw [← h]
    exact Equiv.sum_comp (Equiv.addRight u) F
  exact (mul_eq_zero.mp (show (v - 1) * ∑ x, F x = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hv)

def Q (A B C : R) (x : R × R) : R :=
  A*x.1^2 + B*x.1*x.2 + C*x.2^2

def det (A B C : R) := 4*A*C - B^2

def col (A B C t : R) (i : Bool) : R × R :=
  if i then (2*C*t, -B*t) else (-B*t, 2*A*t)

def coord (i : Bool) (x : R × R) : R := if i then x.1 else x.2

def res (μ : R) (x : R × R) : R × R := (μ*x.1, μ*x.2)

private theorem translate (A B C t μ : R) (ht : μ*t = 0)
    (hd : t*det A B C = μ) (i : Bool) (x : R × R) :
    res μ (x + col A B C t i) = res μ x ∧
    Q A B C (x + col A B C t i) = Q A B C x + coord i (res μ x) := by
  unfold det at hd
  cases i <;> dsimp [col, Q, res, coord]
  · constructor
    · apply Prod.ext <;> dsimp only
      · linear_combination -B * ht
      · linear_combination 2*A * ht
    · linear_combination (x.2 + A*t) * hd + A * ht
  · constructor
    · apply Prod.ext <;> dsimp only
      · linear_combination 2*C * ht
      · linear_combination -B * ht
    · linear_combination (x.1 + C*t) * hd + C * ht

private theorem fibres (r : R × R → R × R) (F : R × R → ℂ)
    [DecidableEq (R × R)] :
    (∑ x, F x) = ∑ y, ∑ x, if r x = y then F x else 0 := by
  rw [Finset.sum_comm (f := fun y x => if r x = y then F x else 0)]
  simp

theorem weighted (A B C t μ : R) (ht : μ*t = 0)
    (hd : t*det A B C = μ) (e : AddChar R ℂ) (he : ∀ a, e a = 1 → a = 0)
    (W : R × R → ℂ) (hw : ∀ x y, res μ x = res μ y → W x = W y) :
    ∑ x, W x * e (Q A B C x) = W 0 * ∑ x, e (Q A B C x) := by
  classical
  rw [fibres (res μ) (fun x => W x * e (Q A B C x)),
      fibres (res μ) (fun x => e (Q A B C x)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y = 0
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : res μ x = y
    · rw [if_pos hx, if_pos hx, hw x 0 (by rw [hx, hy]; simp [res] <;> rfl)]
    · rw [if_neg hx, if_neg hx, mul_zero]
  obtain ⟨i, hi⟩ : ∃ i : Bool, coord i y ≠ 0 := by
    by_cases h : y.1 = 0
    · exact ⟨false, fun h' => hy (Prod.ext h h')⟩
    exact ⟨true, h⟩
  have hz : (∑ x, if res μ x = y then e (Q A B C x) else 0) = 0 := by
    apply cancelShift _ (col A B C t i) (e (coord i y)) (fun h => hi (he _ h))
    intro x
    obtain ⟨hr,hq⟩ := translate A B C t μ ht hd i x
    rw [hr, hq, e.map_add_eq_mul]
    by_cases hx : res μ x = y
    · rw [if_pos hx, if_pos hx, hx, mul_comm]
    · rw [if_neg hx, if_neg hx, mul_zero]
  rw [hz, mul_zero]
  apply cancelShift _ (col A B C t i) (e (coord i y)) (fun h => hi (he _ h))
  intro x
  obtain ⟨hr,hq⟩ := translate A B C t μ ht hd i x
  rw [hw _ _ hr, hr, hq, e.map_add_eq_mul]
  by_cases hx : res μ x = y
  · rw [if_pos hx, if_pos hx, hx]
    ring
  · rw [if_neg hx, if_neg hx, mul_zero]

def linear (l x : R × R) := l.1*x.1 + l.2*x.2

def polar (A B C : R) (y : R × R) :=
  (2*A*y.1 + B*y.2, B*y.1 + 2*C*y.2)

end ThetaBinary
namespace Sprint12.Reference

variable {R : Type*} [CommRing R] [Fintype R]

private theorem inversion (ψ : AddChar R ℂ) (hp : ψ.IsPrimitive)
    (f : R → ℂ) (a : R) :
    (Fintype.card R : ℂ) * f a =
      ∑ r, (∑ z, f z * ψ (r*z)) * ψ (-(r*a)) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (z r : R) : f z * ψ (r*z) * ψ (-(r*a)) = f z * ψ (r*(z-a)) := by
    rw [mul_assoc, ← ψ.map_add_eq_mul, mul_sub, sub_eq_add_neg]
  simp_rw [hterm, ← Finset.mul_sum, fun z => AddChar.sum_mulShift (z-a) hp]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [mul_comm]
  · intro z _ hz
    rw [if_neg (sub_ne_zero.mpr hz), Nat.cast_zero,mul_zero]

variable {q : ℕ} [NeZero q]

theorem primitiveTransform (χ : DirichletCharacter ℂ q) (hc : χ.IsPrimitive)
    (ψ : AddChar (ZMod q) ℂ) (hp : ψ.IsPrimitive) (a : ZMod q) :
    (Fintype.card (ZMod q) : ℂ) * χ a =
      gaussSum χ ψ * ∑ r, χ⁻¹ r * ψ (-(r*a)) := by
  rw [inversion ψ hp χ a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hg := gaussSum_mulShift_of_isPrimitive ψ hc r
  simp only [gaussSum, AddChar.mulShift_apply] at hg
  rw [hg]
  unfold gaussSum
  ring

theorem primitive_ne (χ : DirichletCharacter ℂ q) (hc : χ.IsPrimitive)
    (ψ : AddChar (ZMod q) ℂ) (hp : ψ.IsPrimitive) : gaussSum χ ψ ≠ 0 := by
  intro h
  have he := primitiveTransform χ hc ψ hp 1
  rw [map_one, mul_one, h, zero_mul] at he
  exact (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne') : (Fintype.card (ZMod q) : ℂ) ≠ 0) he

private theorem unitsOnly [DecidableEq R] (χ : MulChar R ℂ) (f : R → ℂ) :
    (∑ u : Rˣ, χ u * f u) = ∑ r, χ r * f r := by
  apply Fintype.sum_of_injective (fun u : Rˣ => (u : R)) Units.val_injective
  · intro r hr
    have hn : ¬ IsUnit r := fun h => hr ⟨h.unit, h.unit_spec⟩
    rw [MulChar.map_nonunit _ hn, zero_mul]
  · intro u
    rfl

private theorem invertUnits [DecidableEq R] (χ : MulChar R ℂ) (f : R → ℂ) :
    (∑ r, χ⁻¹ r * f r) = ∑ u : Rˣ, χ u * f (↑(u⁻¹)) := by
  rw [← unitsOnly]
  symm
  refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ ?_
  intro u
  have h : χ (↑(u⁻¹)) * χ (↑u) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have he : χ⁻¹ (↑(u⁻¹)) = χ u := by
    rw [MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right h
  change χ u * f (↑(u⁻¹)) = χ⁻¹ (↑(u⁻¹)) * f (↑(u⁻¹))
  rw [he]

end Sprint12.Reference
namespace ThetaBinary
variable {R : Type*} [CommRing R] [Fintype R]

def scale (r : R) (x : R × R) : R × R := (r*x.1,r*x.2)

lemma shifted (A B C : R) (u : Rˣ) (x z : R × R) :
    -(↑(u⁻¹) * Q A B C (x+scale (u:R) z)) +
      linear (polar A B C z) (x+scale (u:R) z) =
      -(↑(u⁻¹) * Q A B C x) + ↑u * Q A B C z := by
  simp only [Q, scale, linear, polar, Prod.fst_add, Prod.snd_add]
  linear_combination -(2*A*z.1*x.1 + B*z.1*x.2 + B*z.2*x.1 + 2*C*z.2*x.2 +
    (u:R)*(A*z.1^2+B*z.1*z.2+C*z.2^2)) * u.inv_mul

lemma twisted_inner (A B C t μ : R) (ht : μ*t = 0) (hd : t*det A B C = μ)
    (e : AddChar R ℂ) (hi : Function.Injective e)
    (W : R × R → ℂ) (hw : ∀ x y, res μ x = res μ y → W x = W y)
    (u : Rˣ) (z : R × R) :
    (∑ x, e (-(↑(u⁻¹)*Q A B C x)) * (W x * e (linear (polar A B C z) x))) =
      W (scale (u:R) z) * (∑ x, e (-(↑(u⁻¹)*Q A B C x))) * e (↑u * Q A B C z) := by
  have he (a : R) : e.mulShift (-(↑(u⁻¹):R)) a = 1 → a = 0 := by
    intro h
    rw [AddChar.mulShift_apply] at h
    have h0 := hi (h.trans e.map_zero_eq_one.symm)
    rw [neg_mul, neg_eq_zero] at h0
    simpa [← mul_assoc] using
      congrArg (fun r => (u:R)*r) h0
  have hs (x y : R × R) (h : res μ x = res μ y) :
      W (x + scale (u:R) z) = W (y + scale (u:R) z) := by
    apply hw
    simp only [res, Prod.mk.injEq,Prod.fst_add,Prod.snd_add,mul_add] at h ⊢
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  have h := weighted A B C t μ ht hd _ he (fun x => W (x + scale (u:R) z)) hs
  simp only [zero_add,AddChar.mulShift_apply,neg_mul] at h
  rw [← Equiv.sum_comp (Equiv.addRight (scale (u:R) z))
    (fun x => e (-(↑(u⁻¹)*Q A B C x)) * (W x * e (linear (polar A B C z) x)))]
  rw [← h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  change e (-(↑(u⁻¹)*Q A B C (x+scale (u:R) z))) * (W (x+scale (u:R) z) *
    e (linear (polar A B C z) (x+scale (u:R) z))) = _
  rw [mul_left_comm, ← e.map_add_eq_mul, shifted, e.map_add_eq_mul, mul_assoc]
end ThetaBinary

namespace Sprint12.Reference
open ThetaBinary
variable {q : ℕ} [NeZero q]

set_option maxHeartbeats 1100000 in
theorem twisted_binary (χ δ : DirichletCharacter ℂ q) (hc : χ.IsPrimitive)
    (hδ : (χ * δ).IsPrimitive)
    (e : AddChar (ZMod q) ℂ) (hp : e.IsPrimitive) (hi : Function.Injective e)
    (A B C t μ : ZMod q) (ht : μ*t = 0) (hd : t*det A B C = μ)
    (W : ZMod q × ZMod q → ℂ)
    (hw : ∀ x y, res μ x = res μ y → W x = W y)
    (K : ℂ) (z : ZMod q × ZMod q)
    (ref : ∀ u : (ZMod q)ˣ, W (scale (u:ZMod q) z) *
      (∑ x, e (-(↑(u⁻¹)*Q A B C x))) = W z * K * δ u) :
    (Fintype.card (ZMod q) : ℂ) *
      (∑ x, χ (Q A B C x) * (W x * e (linear (polar A B C z) x))) =
      W z * K * gaussSum χ e * gaussSum (χ*δ) e * (χ*δ)⁻¹ (Q A B C z) := by
  classical
  let f := fun r : ZMod q => ∑ x,
    e (-(r*Q A B C x)) * (W x * e (linear (polar A B C z) x))
  have h : (∑ r, χ⁻¹ r * f r) =
      W z * K * gaussSum (χ*δ) (e.mulShift (Q A B C z)) := by
    rw [invertUnits, gaussSum, ← unitsOnly (χ*δ) (fun r => e.mulShift (Q A B C z) r),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold f
    rw [twisted_inner A B C t μ ht hd e hi W hw, ref,
      MulChar.mul_apply, AddChar.mulShift_apply, mul_comm (Q A B C z)]
    ring
  calc
    _ = gaussSum χ e * ∑ r, χ⁻¹ r * f r := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc (Fintype.card (ZMod q) : ℂ), primitiveTransform χ hc e hp]
      simp_rw [mul_assoc (gaussSum χ e), ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_assoc]
    _ = _ := by rw [h,gaussSum_mulShift_of_isPrimitive e hδ]; ring

end Sprint12.Reference

namespace IdealPoisson
open Function Set
open scoped Classical
noncomputable section
namespace Binary
variable (P : Binary)

def polar (z : ℤ × ℤ) : ℤ × ℤ :=
  ((P.M:ℤ) * (2 * P.A * z.1 + P.B*z.2), (P.M:ℤ) * P.D * z.2)

lemma polar_inj : Injective P.polar := by
  have hm : (0:ℤ) < P.M := by exact_mod_cast P.hM
  have ha := P.hA
  have hd : 0 < P.D := P.hD
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  simp only [polar, Prod.mk.injEq] at he
  obtain rfl : y = v := mul_left_cancel₀ (by positivity : (P.M:ℤ) * P.D ≠ 0) he.2
  have hx : x = u := mul_left_cancel₀ (by positivity : 2 * P.A ≠ 0)
    (add_right_cancel (mul_left_cancel₀ hm.ne' he.1))
  rw [hx]

def dualQ (A : Spectrum) (z : ℤ × ℤ) : ℝ :=
  Real.pi * (z.1:ℝ)^2 / (A.c * P.A * (P.M:ℝ)^2 / Real.pi) +
  Real.pi * (z.2:ℝ)^2 / (A.c * P.A * (P.M:ℝ)^2 * P.D / Real.pi)

def weightSum (A : Spectrum) (z : ℤ × ℤ) : ℂ :=
  ∑ i, (P.cell A i).wt (P.u i) (P.v i) z

lemma dual_total (A : Spectrum) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z => P.weightSum A z * (Real.exp (-P.dualQ A z * t) : ℂ))
      (∑ i, (P.cell A i).dual t) := by
  have h := hasSum_sum (s := Finset.univ)
    (fun i _ => (P.cell A i).dual_sum (P.u i) (P.v i) rfl rfl t ht)
  refine h.congr_fun ?_
  intro z
  rw [weightSum, Finset.sum_mul]
  rfl

variable (f : ℕ) (hf : 0 < f) (ψ : DirichletCharacter ℂ f)

theorem polar_frequency (A : Spectrum) (hc : A.c = ((f:ℝ) / (2 * Real.pi))⁻¹)
    (z : ℤ × ℤ) :
    (P.twisted f hf ψ).dualQ A (P.polar z) = A.c * P.Q z := by
  have hA : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hM : (0:ℝ) < P.M := by exact_mod_cast P.hM
  have hd : (0:ℝ) < P.D := by exact_mod_cast (show 0 < P.D from P.hD)
  have h : 4*(P.A:ℝ)*P.Q z = (2*(P.A:ℝ)*z.1+P.B*z.2)^2 + (P.D:ℝ)*z.2^2 := by
    exact_mod_cast P.complete z
  have hq : (P.Q z:ℝ) = ((2*(P.A:ℝ)*z.1+P.B*z.2)^2 + (P.D:ℝ)*z.2^2)/(4*P.A) := by
    rw [← h]
    field_simp
  rw [dualQ, show (P.twisted f hf ψ).A = P.A from rfl,
    show (P.twisted f hf ψ).D = P.D from rfl,
    show (P.twisted f hf ψ).M = P.M*f from rfl, hq, hc]
  unfold polar
  push_cast
  field_simp
  ring

/-- Only the finite Fourier calculation remains here. Frequencies in the
image of the scaled polar matrix correspond to the original quadratic form. -/
structure FourierLaw (A : Spectrum) (v : ℤ × ℤ → ℂ) : Prop where
  off : ∀ z, z ∉ range P.polar → (P.twisted f hf ψ).weightSum A z = 0
  onImage : ∀ z, (P.twisted f hf ψ).weightSum A (P.polar z) = v z
  zero : v (0,0) = 0

theorem dual_heat (A : Spectrum) (hc : A.c = ((f:ℝ) / (2 * Real.pi))⁻¹)
    (v : ℤ × ℤ → ℂ) (h : P.FourierLaw f hf ψ A v) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => v z * (Real.exp (-(A.c * P.Q z) * t) : ℂ))
      (∑ i, ((P.twisted f hf ψ).cell A i).dual t) := by
  have g := (P.twisted f hf ψ).dual_total A t ht
  have g' := (P.polar_inj.hasSum_iff (f := fun z =>
    (P.twisted f hf ψ).weightSum A z *
      (Real.exp (-(P.twisted f hf ψ).dualQ A z * t) : ℂ))
    (fun z hz => by rw [h.off z hz, zero_mul])).mpr g
  refine g'.congr_fun ?_
  intro z
  rw [Function.comp_apply, h.onImage, P.polar_frequency f hf ψ A hc]

def dualForm (v : ℤ × ℤ → ℂ) (n : ℤ) :=
  ∑' z : {z : ℤ × ℤ // P.Q z = n}, v z

lemma dual_nonpos (v : ℤ × ℤ → ℂ) (hv : v (0,0) = 0) {n : ℤ} (hn : n ≤ 0) :
    P.dualForm v n = 0 := by
  unfold dualForm
  apply HasSum.tsum_eq
  refine hasSum_zero.congr_fun ?_
  intro z
  have hz : z.val = (0,0) := by
    by_contra h
    have hp := P.pos h
    rw [z.property] at hp
    exact (not_lt.mpr hn) hp
  rw [hz, hv]

theorem dual_coeff (A : Spectrum) (hc : A.c = ((f:ℝ) / (2 * Real.pi))⁻¹)
    (v : ℤ × ℤ → ℂ) (h : P.FourierLaw f hf ψ A v) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => P.dualForm v n * (Real.exp (-(A.c * n) * t) : ℂ))
      (∑ i, ((P.twisted f hf ψ).cell A i).dual t) := by
  refine ((P.dual_heat f hf ψ A hc v h t ht).tsum_fiberwise P.Q).congr_fun ?_
  intro n
  unfold dualForm
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  rw [show P.Q z = n from z.property]

theorem dual_expand {k : ℕ} (A B : Spectrum)
    (hc : A.c = ((f:ℝ) / (2 * Real.pi))⁻¹) (hb : B.c = A.c)
    (G : Fin k → Binary) (v : Fin k → ℤ × ℤ → ℂ)
    (h : ∀ i, (G i).FourierLaw f hf ψ A (v i))
    (ε : ℂ) (hs : ∀ n : ℕ, ε * B.a n = ∑ i, (G i).dualForm (v i) ((n:ℤ)+1))
    (t : ℝ) (ht : 0 < t) :
    ε * B.F t = ∑ i, ∑ j, (((G i).twisted f hf ψ).cell A j).dual t := by
  let e : ℕ → ℤ := fun n => (n:ℤ)+1
  have hi : Injective e := by intro x y he; unfold e at he; omega
  have h1 := (hasSum_extend_zero hi).mpr ((B.expSum t ht).hasSum.mul_left ε)
  have h2 := hasSum_sum (s := Finset.univ)
    (fun i _ => (G i).dual_coeff f hf ψ A hc (v i) (h i) t ht)
  refine h1.unique (h2.congr_fun ?_)
  intro n
  by_cases hn : ∃ j, e j = n
  · obtain ⟨j,rfl⟩ := hn
    rw [hi.extend_apply, ← Finset.sum_mul]
    simp only [Spectrum.term, Spectrum.p, hb, ← mul_assoc, hs, e, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
  · have hl : n ≤ 0 := by
      by_contra hh
      exact hn ⟨n.toNat-1,by unfold e; omega⟩
    rw [extend_apply' _ _ _ hn]
    simp [fun i => (G i).dual_nonpos (v i) (h i).zero hl]

def toTiles {k : ℕ} (A B : Spectrum)
    (hc : A.c = ((f:ℝ) / (2 * Real.pi))⁻¹) (hb : B.c = A.c)
    (G : Fin k → Binary) (v : Fin k → ℤ × ℤ → ℂ)
    (h : ∀ i, (G i).FourierLaw f hf ψ A (v i))
    (hw : ∀ n : ℕ, A.a n = ∑ i, ((G i).twisted f hf ψ).coeff ((n:ℤ)+1))
    (ε : ℂ) (he : ε ≠ 0)
    (hs : ∀ n : ℕ, ε * B.a n = ∑ i, (G i).dualForm (v i) ((n:ℤ)+1)) :
    Tiles A B ε :=
  let H := fun i => (G i).twisted f hf ψ
  let X := Σ i, (H i).Residue
  let E := (Fintype.equivFin X).symm
  { n := Fintype.card X
    cell := fun j => cells H A (E j)
    nz := he
    primal := by
      intro t ht
      rw [flattened A H hw t ht]
      exact (E.sum_comp (fun i => (cells H A i).primal t)).symm
    dual := by
      intro t ht
      rw [dual_expand f hf ψ A B hc hb G v h ε hs t ht]
      trans ∑ i : X, (cells H A i).dual t
      · rw [Fintype.sum_sigma]
        rfl
      · exact (E.sum_comp (fun i => (cells H A i).dual t)).symm }

end Binary
end
end IdealPoisson

namespace IdealPoisson.Binary
open scoped Classical
open Function Set
noncomputable section
variable (P : Binary)

def shift (h : ℤ × ℤ) (i : P.Residue) :=
  (P.decomp.symm (P.point i + h)).1

lemma shift_rep (h : ℤ × ℤ) (i : P.Residue) :
    ∃ z, P.lift (P.shift h i) z = P.point i + h :=
  ⟨(P.decomp.symm (P.point i + h)).2, P.decomp.apply_symm_apply _⟩

lemma shift_neg (h : ℤ × ℤ) (i : P.Residue) :
    P.shift (-h) (P.shift h i) = i := by
  obtain ⟨z,hz⟩ := P.shift_rep h i
  have hw : P.point (P.shift h i) + -h = P.lift i (-z) := by
    have hx := congrArg Prod.fst hz
    have hy := congrArg Prod.snd hz
    simp only [lift, point, Prod.fst_add, Prod.snd_add] at hx hy
    ext <;> simp only [point,lift,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
    · linear_combination hx
    · linear_combination hy
  unfold shift at *
  rw [hw]
  exact congrArg Prod.fst (P.decomp.symm_apply_apply (i,-z))

def translate (h : ℤ × ℤ) : Equiv.Perm P.Residue :=
  ⟨P.shift h,P.shift (-h),P.shift_neg h,by
    intro i
    simpa only [neg_neg] using P.shift_neg (-h) i⟩

def coord (h z : ℤ × ℤ) : ℝ :=
  ((2*(P.A:ℝ)*h.1 + P.B*h.2) * z.1 + (h.2:ℝ) * z.2) / P.L

def e (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma e_eq (x : ℝ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [mul_left_inj' (by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)]
  norm_cast

lemma coord_add (x y z : ℤ × ℤ) :
    P.coord (x+y) z = P.coord x z + P.coord y z := by
  simp [coord]
  ring

lemma coord_lift (i : P.Residue) (u z : ℤ × ℤ) :
    P.coord (P.lift i u) z = P.coord (P.point i) z +
      (↑(u.1*z.1+u.2*z.2) : ℝ) := by
  have hA : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hM : (0:ℝ) < P.M := by exact_mod_cast P.hM
  have hl : (P.L:ℝ) = 2 * P.A * P.M := by exact_mod_cast P.L_cast
  unfold coord lift point
  push_cast
  rw [hl]
  field_simp
  ring

lemma phase_eq (i : P.Residue) (z : ℤ × ℤ) :
    Cell.phase (P.u i) z.1 * Cell.phase (P.v i) z.2 = e (P.coord (P.point i) z) := by
  rw [Cell.phase,Cell.phase,← Complex.exp_add,e]
  congr 1
  unfold coord point u v
  push_cast
  ring

lemma wt_eq (A : Spectrum) (i : P.Residue) (z : ℤ × ℤ) :
    (P.cell A i).wt (P.u i) (P.v i) z =
    P.w (P.point i) * e (P.coord (P.point i) z) /
      (Real.sqrt (A.c * P.A * (P.M:ℝ)^2 / Real.pi) *
        (Real.sqrt (A.c * P.A * (P.M:ℝ)^2 * P.D / Real.pi):ℂ)) := by
  rw [← P.phase_eq]
  simp only [Cell.wt,cell]
  ring

theorem resonance (A : Spectrum) (z : ℤ × ℤ) (hz : P.weightSum A z ≠ 0)
    (h : ℤ × ℤ) (hw : ∀ x, P.w (x+h) = P.w x) :
    ∃ n : ℤ, P.coord h z = n := by
  have hu : P.weightSum A z = e (P.coord h z) * P.weightSum A z := by
    unfold weightSum
    rw [Finset.mul_sum]
    refine Eq.trans (Equiv.sum_comp (P.translate h) (fun i => (P.cell A i).wt (P.u i) (P.v i) z)).symm ?_
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨u,hr⟩ := P.shift_rep h i
    have hw' : P.w (P.point (P.shift h i)) = P.w (P.point i) := by
      rw [← P.weight _ u, hr, hw]
    have he : e (P.coord (P.point (P.shift h i)) z) =
        e (P.coord (P.point i) z) * e (P.coord h z) := by
      have ht := P.coord_lift (P.shift h i) u z
      rw [hr, P.coord_add] at ht
      have he' := congrArg e ht
      rw [e_add,e_add,(e_eq _).mpr ⟨_,rfl⟩,mul_one] at he'
      exact he'.symm
    rw [wt_eq,wt_eq]
    change P.w (P.point (P.shift h i)) * e (P.coord (P.point (P.shift h i)) z) / _ = _
    rw [hw',he]
    ring
  exact (e_eq _).mp (mul_right_cancel₀ hz (hu.symm.trans (one_mul _).symm))

def adj (r : ℤ) (x y : ℤ) : ℤ × ℤ :=
  (r*(2*P.C*x-P.B*y),r*(2*P.A*y-P.B*x))

lemma Q_adj (r x y : ℤ) (z : ℤ × ℤ) :
    P.Q (z + P.adj r x y) = P.Q z +
      P.D*r*(z.1*x+z.2*y+r*(P.C*x^2-P.B*x*y+P.A*y^2)) := by
  simp only [Q,adj,D,Prod.fst_add,Prod.snd_add]
  ring

variable (f : ℕ) (hf : 0 < f) (ψ : DirichletCharacter ℂ f)
lemma twisted_period (r : ℤ) (hr : (P.M:ℤ) ∣ r) (he : (f:ℤ) = P.D*r)
    (x y : ℤ) (z : ℤ × ℤ) :
    (P.twisted f hf ψ).w (z + P.adj r x y) = (P.twisted f hf ψ).w z := by
  have hu : P.w (z + P.adj r x y) = P.w z := by
    obtain ⟨s,rfl⟩ := hr
    have hh : P.adj ((P.M:ℤ)*s) x y = P.M • P.adj s x y := by
      ext <;> simp [adj,nsmul_eq_mul] <;> ring
    rw [hh,P.per]
  have hq : (↑(P.Q (z + P.adj r x y)) : ZMod f) = ↑(P.Q z) := by
    rw [P.Q_adj,← he]
    simp
  simp only [twisted,hu,hq]

lemma integer_coord (r : ℤ) (he : (f:ℤ) = P.D*r)
    (x y : ℤ) (z : ℤ × ℤ) (n : ℤ)
    (hn : (P.twisted f hf ψ).coord (P.adj r x y) z = n) :
    P.D*x*z.1 + (2*P.A*y-P.B*x)*z.2 = n*(2*P.A*P.M*P.D) := by
  let H := P.twisted f hf ψ
  have hv : (H.L:ℝ) ≠ 0 := by exact_mod_cast H.L_pos.ne'
  unfold coord at hn
  have hh := (div_eq_iff hv).mp hn
  have hx : (2*H.A*(P.adj r x y).1+H.B*(P.adj r x y).2)*z.1+
      (P.adj r x y).2*z.2 = n*(H.L:ℤ) := by exact_mod_cast hh
  rw [H.L_cast, show H.M = P.M*f from rfl,Nat.cast_mul, he] at hx
  have hr : r ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at he
    omega
  apply mul_left_cancel₀ hr
  simp only [H,twisted,adj,D] at hx ⊢
  linear_combination hx

/-- The large modulus must kill the primal weight and the discriminant.
The argument does not divide by 2 in the residue ring. -/
theorem support (r : ℤ) (hr : (P.M:ℤ) ∣ r) (he : (f:ℤ) = P.D*r)
    (A : Spectrum) (z : ℤ × ℤ) (hz : z ∉ range P.polar) :
    (P.twisted f hf ψ).weightSum A z = 0 := by
  by_contra h
  have vel (x y : ℤ) := (P.twisted f hf ψ).resonance A z h
    (P.adj r x y) (P.twisted_period f hf ψ r hr he x y)
  obtain ⟨u,hu⟩ := vel 1 0
  obtain ⟨v,hv⟩ := vel 0 1
  have h1 := P.integer_coord f hf ψ r he 1 0 z u hu
  have h2 := P.integer_coord f hf ψ r he 0 1 z v hv
  have ha := P.hA
  have hd : 0 < P.D := P.hD
  have hy : z.2 = (P.M:ℤ)*P.D*v := by
    apply mul_left_cancel₀ (by positivity : 2*P.A ≠ 0)
    linear_combination h2
  apply hz
  refine ⟨(u,v),Prod.ext ?_ hy.symm⟩
  change (P.M:ℤ) * (2*P.A*u+P.B*v) = z.1
  apply mul_left_cancel₀ hd.ne'
  rw [hy] at h1
  linear_combination -h1

end
end IdealPoisson.Binary

namespace IdealPoisson.Binary
open ThetaBinary
open scoped Classical
noncomputable section

private lemma repetition {f n b : ℕ} [NeZero f] (hn : n = b * f) (g : ZMod f → ℂ) :
    (∑ i : Fin n, g (i.val:ZMod f)) = (b:ℂ) * ∑ j : ZMod f, g j := by
  subst n
  let e : Fin f ≃ ZMod f := {
    toFun := fun i => i.val
    invFun := fun j => ⟨j.val,j.val_lt⟩
    left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    right_inv := fun j => ZMod.natCast_zmod_val j }
  have h0 : (∑ i ∈ Finset.range f, g (i:ZMod f)) = ∑ j, g j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact e.sum_comp g
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g (i:ZMod f))]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,h0]
    push_cast
    ring

variable (P : Binary) (f : ℕ) [NeZero f] (hf : 0 < f) (ψ : DirichletCharacter ℂ f)

lemma copies (g : ZMod f × ZMod f → ℂ) :
    (∑ i : (P.twisted f hf ψ).Residue, g (i.1.val,i.2.val)) =
    (P.M:ℂ) * (P.L:ℂ) * ∑ y, g y := by
  have hl : (P.twisted f hf ψ).L = P.L * f := by
    simp only [L,twisted,mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have inner (i : Fin (P.twisted f hf ψ).M) :
      (∑ j : Fin (P.twisted f hf ψ).L, g (i.val,j.val)) =
      (P.L:ℂ) * ∑ y, g (i.val,y) := repetition hl (fun y => g (i.val,y))
  simp_rw [inner]
  rw [← Finset.mul_sum]
  rw [repetition (show (P.twisted f hf ψ).M = P.M*f from rfl)
    (fun x => ∑ y, g (x,y))]
  ring

def reduce (z : ℤ × ℤ) : ZMod f × ZMod f := (z.1,z.2)
def low (z : ZMod f × ZMod f) := P.w (z.1.val,z.2.val)

lemma low_eq (hdiv : P.M ∣ f) (z : ℤ × ℤ) : P.low f (reduce f z) = P.w z := by
  obtain ⟨m,hm⟩ := hdiv
  have aux (x : ℤ) : ∃ k : ℤ, (((x:ZMod f).val:ℤ)) = x + (P.M:ℤ)*k := by
    have he : (↑((x:ZMod f).val:ℤ) : ZMod f) = (x:ZMod f) := by
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    have hd : (f:ℤ) ∣ ((x:ZMod f).val:ℤ) - x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,he,sub_self]
    obtain ⟨k,hk⟩ := hd
    have hf' : (f:ℤ) = (P.M:ℤ)*m := by exact_mod_cast hm
    rw [hf'] at hk
    exact ⟨(m:ℤ)*k,by linear_combination hk⟩
  obtain ⟨a,ha⟩ := aux z.1
  obtain ⟨b,hb⟩ := aux z.2
  unfold low reduce
  rw [← P.per z (a,b)]
  simp [ha,hb,nsmul_eq_mul] <;> rfl

def dot (x z : ℤ × ℤ) : ℤ :=
  (2*P.A*z.1+P.B*z.2)*x.1+(P.B*z.1+2*P.C*z.2)*x.2

lemma eval_coord (x z : ℤ × ℤ) :
    (P.twisted f hf ψ).coord x (P.polar z) = (P.dot x z:ℝ) / f := by
  have hm : (0:ℝ) < P.M := by exact_mod_cast P.hM
  have ha : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hl : ((P.twisted f hf ψ).L:ℝ) = 2*(P.A:ℝ)*((P.M:ℝ)*f) := by
    have h := (P.twisted f hf ψ).L_cast
    change ((P.twisted f hf ψ).L:ℤ) = 2*P.A*(↑(P.M*f):ℤ) at h
    exact_mod_cast h
  rw [coord,hl]
  simp only [twisted,polar,D,dot]
  push_cast
  field_simp
  ring

lemma phase_polar (x z : ℤ × ℤ) :
    e ((P.twisted f hf ψ).coord x (P.polar z)) =
    ZMod.stdAddChar (linear (ThetaBinary.polar (P.A:ZMod f) P.B P.C (reduce f z)) (reduce f x)) := by
  have he : linear (ThetaBinary.polar (P.A:ZMod f) P.B P.C (reduce f z)) (reduce f x) =
      (P.dot x z : ZMod f) := by
    simp [linear, ThetaBinary.polar,reduce,dot] <;> ring
  rw [he,ZMod.stdAddChar_coe,P.eval_coord,e]
  push_cast
  ring

def transform (z : ZMod f × ZMod f) : ℂ :=
  ∑ x : ZMod f × ZMod f, ψ (ThetaBinary.Q (P.A:ZMod f) P.B P.C x) *
    (P.low f x * ZMod.stdAddChar (linear (ThetaBinary.polar (P.A:ZMod f) P.B P.C z) x))

theorem reduce_sum (A : Spectrum) (hdiv : P.M ∣ f) (z : ℤ × ℤ) :
    (P.twisted f hf ψ).weightSum A (P.polar z) =
    (P.M:ℂ) * P.L * P.transform f ψ (reduce f z) /
      (Real.sqrt (A.c * P.A * ((P.M*f:ℕ):ℝ)^2 / Real.pi) *
       (Real.sqrt (A.c * P.A * ((P.M*f:ℕ):ℝ)^2 * P.D / Real.pi):ℂ)) := by
  unfold transform weightSum
  rw [← P.copies f hf ψ,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  let x := (P.twisted f hf ψ).point i
  have hr : reduce f x = (↑i.1.val,↑i.2.val) := by simp [x,point,reduce]
  have hq : ThetaBinary.Q (P.A:ZMod f) P.B P.C (reduce f x) = (P.Q x:ZMod f) := by
    simp [ThetaBinary.Q,Q,reduce]
  rw [wt_eq,← hr,P.low_eq f hdiv, hq,P.phase_polar]
  change (P.w x * ψ (P.Q x)) * _ / _ = _ / _
  apply congrArg₂ (· / ·) _ rfl
  ring

end
end IdealPoisson.Binary

namespace IdealPoisson.Binary
open ThetaBinary
open scoped Classical
noncomputable section
variable (P : Binary) (f : ℕ) [NeZero f] (hf : 0 < f) (ψ : DirichletCharacter ℂ f)

lemma low_res (u : ℤ) (h : (f:ℤ) = P.M*u)
    (x y : ZMod f × ZMod f) (hxy : res (u:ZMod f) x = res (u:ZMod f) y) :
    P.low f x = P.low f y := by
  have hu : u ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at h
    exact NeZero.ne f (by exact_mod_cast h)
  have aux (a b : ZMod f) (he : (u:ZMod f)*a = (u:ZMod f)*b) :
      ∃ j : ℤ, (a.val:ℤ) = b.val + P.M*j := by
    have hd : (f:ℤ) ∣ u*((a.val:ℤ)-b.val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_sub,
        Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val,mul_sub,he,sub_self]
    obtain ⟨j,hj⟩ := hd
    rw [h] at hj
    refine ⟨j,?_⟩
    apply mul_left_cancel₀ hu
    linear_combination hj
  obtain ⟨a,ha⟩ := aux x.1 y.1 (congrArg Prod.fst hxy)
  obtain ⟨b,hb⟩ := aux x.2 y.2 (congrArg Prod.snd hxy)
  unfold low
  rw [← P.per ((y.1.val:ℤ),(y.2.val:ℤ)) (a,b)]
  apply congrArg P.w
  ext <;> simp [ha,hb,nsmul_eq_mul]

lemma det_sqrt (A : Spectrum) (hc : A.c = ((f:ℝ)/(2*Real.pi))⁻¹) :
    Real.sqrt (A.c * P.A * ((P.M*f:ℕ):ℝ)^2 / Real.pi) *
    Real.sqrt (A.c * P.A * ((P.M*f:ℕ):ℝ)^2 * P.D / Real.pi) =
    P.M * (P.L:ℝ) * f * Real.sqrt P.D := by
  have hA : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hM : (0:ℝ) < P.M := by exact_mod_cast P.hM
  have hl : (P.L:ℝ) = 2*P.A*P.M := by exact_mod_cast P.L_cast
  have hf' : (0:ℝ) < f := by exact_mod_cast (NeZero.pos f)
  have hx := A.pos
  let a := A.c * P.A * ((P.M*f:ℕ):ℝ)^2 / Real.pi
  have ha : 0 ≤ a := by unfold a; positivity
  rw [show A.c * P.A * ((P.M*f:ℕ):ℝ)^2 * P.D / Real.pi = a*P.D by unfold a; ring,
    Real.sqrt_mul ha,← mul_assoc]
  change Real.sqrt a * Real.sqrt a * _ = _
  rw [Real.mul_self_sqrt ha,hl]
  unfold a
  rw [hc,Nat.cast_mul]
  field_simp


def K : ℂ := -Complex.I * f * (Real.sqrt P.D : ℂ)

def Local (δ : DirichletCharacter ℂ f) : Prop :=
  ∀ z : ZMod f × ZMod f, ∀ u : (ZMod f)ˣ, P.low f (scale (u:ZMod f) z) *
    (∑ x, ZMod.stdAddChar (-((↑(u⁻¹):ZMod f)*ThetaBinary.Q (P.A:ZMod f) P.B P.C x))) =
      P.low f z * P.K f * δ u

theorem dft (δ : DirichletCharacter ℂ f) (hp : ψ.IsPrimitive)
    (hp' : (ψ*δ).IsPrimitive) (hl : P.Local f δ)
    (hs : P.D * (P.M:ℤ)^2 ∣ (f:ℤ)) (z : ℤ × ℤ) :
    (f:ℂ) * P.transform f ψ (reduce f z) =
    P.w z * P.K f * gaussSum ψ ZMod.stdAddChar *
      gaussSum (ψ*δ) ZMod.stdAddChar * (ψ*δ)⁻¹ (P.Q z) := by
  obtain ⟨s,hs⟩ := hs
  let t : ℤ := P.M*s
  let μ : ℤ := t*P.D
  have hm : (f:ℤ) = P.M*μ := by unfold μ t; rw [hs]; ring
  have hd : P.M ∣ f := by
    exact_mod_cast (show (P.M:ℤ) ∣ f from ⟨μ,hm⟩)
  have h0 : (μ:ZMod f) * t = 0 := by
    rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨s, by unfold t; rw [hm]; ring⟩
  have he : (t:ZMod f)*ThetaBinary.det (P.A:ZMod f) P.B P.C = μ := by
    unfold μ D ThetaBinary.det
    push_cast
    ring
  have h := Sprint12.Reference.twisted_binary ψ δ hp hp' ZMod.stdAddChar
    (ZMod.isPrimitive_stdAddChar f) ZMod.injective_stdAddChar
    (P.A:ZMod f) P.B P.C t μ h0 he (P.low f) (P.low_res f μ hm)
    (P.K f) (reduce f z) (hl _)
  have hq : ThetaBinary.Q (P.A:ZMod f) P.B P.C (reduce f z) = (P.Q z:ZMod f) := by
    simp [ThetaBinary.Q,Q,reduce]
  rw [ZMod.card, P.low_eq f hd,hq] at h
  exact h

def root (δ : DirichletCharacter ℂ f) : ℂ :=
  -Complex.I * gaussSum ψ ZMod.stdAddChar * gaussSum (ψ*δ) ZMod.stdAddChar / f

theorem law (A : Spectrum) (hc : A.c = ((f:ℝ)/(2*Real.pi))⁻¹)
    (δ : DirichletCharacter ℂ f) (hp : ψ.IsPrimitive)
    (hp' : (ψ*δ).IsPrimitive) (hl : P.Local f δ)
    (hs : P.D * (P.M:ℤ)^2 ∣ (f:ℤ)) :
    P.FourierLaw f hf ψ A
      (fun z => root f ψ δ * P.w z * (ψ*δ)⁻¹ (P.Q z)) where
  zero := by rw [P.hz,mul_zero,zero_mul]
  off := by
    obtain ⟨s,hs⟩ := hs
    exact P.support f hf ψ ((P.M:ℤ)^2*s) (by exact ⟨(P.M:ℤ)*s,by ring⟩)
      (by rw [hs]; ring) A
  onImage z := by
    have hd : P.M ∣ f := by
      obtain ⟨s,h⟩ := hs
      exact_mod_cast (show (P.M:ℤ) ∣ f from ⟨P.D*P.M*s, by rw [h];ring⟩)
    rw [P.reduce_sum f hf ψ A hd z,← Complex.ofReal_mul,P.det_sqrt f A hc]
    push_cast
    have h := P.dft f ψ δ hp hp' hl hs z
    unfold K at h
    have hm : (P.M:ℂ) ≠ 0 := by exact_mod_cast P.hM.ne'
    have hn : (P.L:ℂ) ≠ 0 := by exact_mod_cast P.L_pos.ne'
    have hf' : (f:ℂ) ≠ 0 := by exact_mod_cast hf.ne'
    have hd' : (0:ℝ) < P.D := by exact_mod_cast (show 0 < P.D from P.hD)
    have hr : (Real.sqrt P.D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd').ne'
    unfold root
    field_simp
    apply mul_left_cancel₀ hf'
    linear_combination h

end
end IdealPoisson.Binary

namespace IdealPoisson.Binary
open scoped Classical
noncomputable section
variable (P : Binary) (f : ℕ) [NeZero f] (hf : 0 < f) (ψ δ : DirichletCharacter ℂ f)

lemma root_ne (hp : ψ.IsPrimitive) (hp' : (ψ*δ).IsPrimitive) :
    root f ψ δ ≠ 0 := by
  have hu := Sprint12.Reference.primitive_ne ψ hp ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar f)
  have hv := Sprint12.Reference.primitive_ne (ψ*δ) hp' ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar f)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu) hv)
    (Nat.cast_ne_zero.mpr (NeZero.ne f))

lemma dual_weight (n : ℕ) :
    P.dualForm (fun z => root f ψ δ * P.w z * (ψ*δ)⁻¹ (P.Q z)) n =
    root f ψ δ * (P.coeff n * (ψ*δ)⁻¹ n) := by
  unfold dualForm coeff
  rw [← tsum_mul_right,← tsum_mul_left]
  apply tsum_congr
  intro z
  dsimp only
  rw [z.property,Int.cast_natCast,mul_assoc]

def assemble (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n:ℝ))
    (hp : ψ.IsPrimitive) (hp' : (ψ*δ).IsPrimitive)
    {k : ℕ} (G : Fin k → Binary)
    (hg : ∀ n : ℕ, n ≠ 0 → a n = ∑ i, (G i).coeff n)
    (hs : ∀ i, (G i).D * ((G i).M:ℤ)^2 ∣ (f:ℤ))
    (hl : ∀ i, (G i).Local f δ) :
    Tiles (twist a ha f hf ψ) (twist a ha f hf (ψ*δ)⁻¹) (root f ψ δ) := by
  refine toTiles f hf ψ (twist a ha f hf ψ) (twist a ha f hf (ψ*δ)⁻¹) rfl rfl G
    (fun i z => root f ψ δ * (G i).w z * (ψ*δ)⁻¹ ((G i).Q z))
    (fun i => (G i).law f hf ψ (twist a ha f hf ψ) rfl δ hp hp' (hl i) (hs i)) ?_
    (root f ψ δ) (root_ne f ψ δ hp hp') ?_
  · intro n
    rw [show (n:ℤ)+1 = (↑(n+1:ℕ):ℤ) by simp]
    simp only [twisted_coeff, ← Finset.sum_mul]
    change a (n+1) * ψ ((n+1:ℕ):ZMod f) = _
    rw [hg (n+1) (Nat.succ_ne_zero n)]
  · intro n
    rw [show (n:ℤ)+1 = (↑(n+1:ℕ):ℤ) by simp]
    simp only [dual_weight, ← Finset.mul_sum,← Finset.sum_mul]
    change root f ψ δ * (a (n+1) * (ψ*δ)⁻¹ ((n+1:ℕ):ZMod f)) = _
    rw [hg (n+1) (Nat.succ_ne_zero n)]

end
end IdealPoisson.Binary

namespace IdealPoisson.Splitting
open NumberField Ideal
open scoped Classical

variable {F : Type} [Field F]

def isotropic (a b c : F) := ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ a*x^2+b*x*y+c*y^2 = 0

theorem criterion (a b c : F) (ht : (2:F) ≠ 0) :
    isotropic a b c ↔ IsSquare (b^2 - 4*a*c) := by
  constructor
  · rintro ⟨x,y,h,hq⟩
    by_cases hy : y = 0
    · have hx := h.resolve_right (not_not.mpr hy)
      have ha : a = 0 := by
        simp only [hy,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hq
        exact (mul_eq_zero.mp hq).resolve_right (pow_ne_zero _ hx)
      exact ⟨b,by rw [ha];ring⟩
    · refine ⟨(2*a*x+b*y)/y,?_⟩
      field_simp
      linear_combination -4*a*hq
  · rintro ⟨u,hu⟩
    by_cases ha : a = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
    · refine ⟨u-b,2*a,Or.inr (mul_ne_zero ht ha),?_⟩
      linear_combination -a*hu

variable {K : Type} [Field K] [NumberField K]
variable (J : Ideal (𝓞 K)) (hj : J ≠ ⊥)
variable (e : (Fin 2 → ℤ) ≃ₗ[ℤ] J)
variable (A B C : ℤ)
variable (hform : ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
  (absNorm J : ℤ) * (A*x^2+B*x*y+C*y^2))

lemma divisible (p : ℕ) (x y : ℤ) :
    (e ![x,y]).val ∈ span {(p : 𝓞 K)} * J ↔ (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  rw [mem_span_singleton_mul]
  have eq (z : J) : ((p:ℤ) • z).val = (p:𝓞 K) * z.val := by
    change (p:ℤ) • z.val = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  constructor
  · rintro ⟨z,hz,he⟩
    let v : Fin 2 → ℤ := e.symm ⟨z,hz⟩
    have hh : (p:ℤ) • v = ![x,y] := by
      apply e.injective
      rw [map_smul]
      apply Subtype.ext
      rw [eq]
      simpa [v] using he
    exact ⟨⟨v 0,(congrFun hh 0).symm⟩,⟨v 1,(congrFun hh 1).symm⟩⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    refine ⟨(e ![a,b]).val,(e ![a,b]).property,?_⟩
    rw [← eq,← map_smul]
    have hv : (p:ℤ) • (![a,b] : Fin 2 → ℤ) = ![p*a,p*b] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]

include hj hform in
lemma relative (x y : ℤ) (I : Ideal (𝓞 K))
    (he : span {(e ![x,y]).val} = J * I) :
    A*x^2+B*x*y+C*y^2 = (absNorm I:ℤ) := by
  have h := hform x y
  rw [he,map_mul,Int.natCast_mul] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj)) h.symm

include hj hform in
theorem inert (p : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hinert : (span {(p : 𝓞 K)}).IsPrime) :
    ¬ isotropic (A : ZMod p) B C := by
  rintro ⟨u,v,h,hq⟩
  let x : ℤ := u.val
  let y : ℤ := v.val
  have hx : (x:ZMod p) = u := by simp [x]
  have hy : (y:ZMod p) = v := by simp [y]
  have hs : J ∣ span {(e ![x,y]).val} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr (e ![x,y]).property)
  obtain ⟨I,hI⟩ := hs
  have hi : p ∣ absNorm I := by
    have hk : (p:ℤ) ∣ (absNorm I:ℤ) := by
      rw [← relative J hj e A B C hform x y I hI, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx,hy,hq]
    exact_mod_cast hk
  obtain ⟨Q,hQ,hu,hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hi
  have hm : (p : ℤ) ∈ Q.under ℤ := by
    rw [hu]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_under] at hm
  have hle : span {(p : 𝓞 K)} ≤ Q := by
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [map_natCast] using hm
  have hmax := hinert.isMaximal (by
    rw [Ne,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero)
  have hd' : span {(p:𝓞 K)} ∣ I := by rw [hmax.eq_of_le hQ.ne_top hle]; exact hd
  have hmem : (e ![x,y]).val ∈ span {(p:𝓞 K)} * J := by
    rw [← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,hI,mul_comm J]
    exact mul_dvd_mul hd' (dvd_refl _)
  obtain ⟨hu',hv'⟩ := (divisible J e p x y).mp hmem
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,hx] at hu'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,hy] at hv'
  exact h.elim (fun h' => h' hu') (fun h' => h' hv')

include hj hform in
theorem split (p : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hK : Module.finrank ℚ K = 2)
    (T : Ideal (𝓞 K)) (ht : absNorm T = p) :
    isotropic (A : ZMod p) B C := by
  have hn : ¬ J*T ≤ span {(p:𝓞 K)}*J := by
    intro hl
    have h := map_dvd absNorm (Ideal.dvd_iff_le.mpr hl)
    rw [map_mul,map_mul,ht,Ideal.absNorm_span_natCast,RingOfIntegers.rank,hK,
      mul_comm (p^2)] at h
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hj)
    have h2 := Nat.dvd_of_mul_dvd_mul_left hpos h
    have hle := Nat.le_of_dvd hp.pos h2
    nlinarith [hp.two_le]
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (show ¬ (↑(J*T) : Set (𝓞 K)) ⊆
    ↑(span {(p:𝓞 K)}*J) from hn)
  let w : J := ⟨z,Ideal.mul_le_left hz⟩
  let a := e.symm w
  have hv : e ![a 0,a 1] = w := by
    rw [show ![a 0,a 1] = a by ext i; fin_cases i <;> rfl]
    exact e.apply_symm_apply w
  have hs : J*T ∣ span {(e ![a 0,a 1]).val} := by
    rw [hv]
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  obtain ⟨I,hI⟩ := hs
  rw [mul_assoc] at hI
  have hq := relative J hj e A B C hform (a 0) (a 1) (T*I) hI
  rw [map_mul,ht] at hq
  refine ⟨a 0,a 1,?_,?_⟩
  · by_contra! h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hh := (divisible J e p (a 0) (a 1)).mpr h
    rw [hv] at hh
    exact hz' hh
  · have hh := congrArg (fun z : ℤ => (z:ZMod p)) hq
    simpa using hh

include hj hform in
theorem scalar (hK : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hodd : (2:ZMod p) ≠ 0) (χ : Ideal (𝓞 K) →* ℂ) (d : ℂ)
    (h : let D := span {(p : 𝓞 K)}
      (D.IsPrime ∧ χ D = -d) ∨
      (χ D = d ∧ ∃ U V : Ideal (𝓞 K), U ≠ V ∧ absNorm U = p ∧ absNorm V = p ∧ U*V = D)) :
    χ (span {(p : 𝓞 K)}) =
      d * (if IsSquare ((B:ZMod p)^2-4*(A:ZMod p)*(C:ZMod p)) then (1:ℂ) else -1) := by

  rcases h with ⟨hi,he⟩ | ⟨he,T,_,_,ht,_⟩
  · rw [if_neg (mt (criterion _ _ _ hodd).mpr (inert J hj e A B C hform p hp hi)),he,mul_neg_one]
  · rw [if_pos ((criterion _ _ _ hodd).mp (split J hj e A B C hform p hp hK T ht)),he,mul_one]

end IdealPoisson.Splitting

namespace IdealPoisson.Splitting
open NumberField Ideal
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable (J : Ideal (𝓞 K)) (hj : J ≠ ⊥)
variable (e : (Fin 2 → ℤ) ≃ₗ[ℤ] J)
variable (A B C : ℤ)
variable (hform : ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
  (absNorm J : ℤ) * (A*x^2+B*x*y+C*y^2))

private theorem max_of_norm {T : Ideal (𝓞 K)} {p : ℕ}
    (hp : p.Prime) (ha : absNorm T = p) : T.IsMaximal := by
  have h : T.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [ha,Nat.irreducible_iff_prime,← Nat.prime_iff]
    exact hp)
  apply h.isMaximal
  intro he
  exact hp.ne_zero (ha.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he))

private def q (z : Fin 2 → ℤ) := A*z 0^2+B*z 0*z 1+C*z 1^2

include hj hform in
private theorem cover_split (p : ℕ) (hp : p.Prime)
    (U V : Ideal (𝓞 K)) (hu : absNorm U = p) (hv : absNorm V = p)
    (he : U*V = span {(p:𝓞 K)}) (z : Fin 2 → ℤ) :
    (p:ℤ) ∣ q A B C z ↔ (e z).val ∈ J*U ∨ (e z).val ∈ J*V := by
  obtain ⟨I,hI⟩ : J ∣ span {(e z).val} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr (e z).property)
  have hr : q A B C z = (absNorm I:ℤ) := by
    apply relative J hj e A B C hform
    rw [show ![z 0,z 1] = z by ext i;fin_cases i <;> rfl,hI]
  have mem (T : Ideal (𝓞 K)) : (e z).val ∈ J*T ↔ T ∣ I := by
    rw [← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,hI,mul_dvd_mul_iff_left hj]
  rw [mem,mem,hr,Int.natCast_dvd_natCast]
  constructor
  · intro hi
    obtain ⟨Q,hQ,hq,hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hi
    have hm : (p : ℤ) ∈ Q.under ℤ := by
      rw [hq]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at hm
    have hle : U*V ≤ Q := by
      rw [he,Ideal.span_singleton_le_iff_mem]
      simpa only [map_natCast] using hm
    rcases hQ.isPrime.mul_le.mp hle with h|h
    · left
      rw [(max_of_norm hp hu).eq_of_le hQ.ne_top h]
      exact hd
    · right
      rw [(max_of_norm hp hv).eq_of_le hQ.ne_top h]
      exact hd
  · rintro (h | h)
    · rw [← hu]; exact map_dvd absNorm h
    · rw [← hv]; exact map_dvd absNorm h

include hj in
private theorem outside (U V : Ideal (𝓞 K)) (hu : U.IsMaximal) (hv : V.IsMaximal)
    (hne : U ≠ V) :
    ∃ z, (e z).val ∈ J*U ∧ (e z).val ∉ J*V := by
  have hn : ¬ J*U ≤ J*V := by
    intro hh
    rw [← Ideal.dvd_iff_le,mul_dvd_mul_iff_left hj,Ideal.dvd_iff_le] at hh
    exact hne (hu.eq_of_le hv.ne_top hh)
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
    (show ¬ (↑(J*U) : Set (𝓞 K)) ⊆ ↑(J*V) from hn)
  refine ⟨e.symm ⟨x, Ideal.mul_le_left hx⟩,?_⟩
  rw [e.apply_symm_apply]
  exact ⟨hx,hx'⟩

private theorem closed (p : ℕ) (hp : p.Prime) (hd : (p:ℤ) ∣ 4*A*C-B^2)
    (z w : Fin 2 → ℤ) (hz : (p:ℤ) ∣ q A B C z) (hw : (p:ℤ) ∣ q A B C w) :
    (p:ℤ) ∣ q A B C (z+w) := by
  have he : (q A B C (z+w)-q A B C z-q A B C w)^2 =
      4*q A B C z*q A B C w-(4*A*C-B^2)*(z 0*w 1-z 1*w 0)^2 := by
    simp only [q,Pi.add_apply]
    ring
  have hd' : (p:ℤ) ∣ (q A B C (z+w)-q A B C z-q A B C w)^2 :=
    he.symm ▸ dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz _) _) (dvd_mul_of_dvd_left hd _)
  have h0 := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd'
  have h := dvd_add (dvd_add h0 hw) hz
  simpa only [sub_add_cancel] using h

private theorem isotropic_two (a b c : ZMod 2) (h : 4*a*c-b^2=0) :
    isotropic a b c := by
  have h2 : (4:ZMod 2) = 0 := by decide
  rw [h2,zero_mul,zero_mul,zero_sub,neg_eq_zero] at h
  have hb : b = 0 := by
    by_contra he
    exact pow_ne_zero 2 he h
  by_cases ha : a = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
  by_cases hc : c = 0
  · exact ⟨0,1,Or.inr one_ne_zero,by simp [hc]⟩
  have he : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact ⟨1,1,Or.inl one_ne_zero,by rw [he a ha,he c hc,hb];decide⟩

include hj hform in
theorem unramified (p : ℕ) (hp : p.Prime)
    (hcase : (span {(p:𝓞 K)}).IsPrime ∨ ∃ U V : Ideal (𝓞 K),
      U ≠ V ∧ absNorm U = p ∧ absNorm V = p ∧ U*V = span {(p:𝓞 K)}) :
    ¬ (p:ℤ) ∣ 4*A*C-B^2 := by
  intro hd
  rcases hcase with hi|⟨U,V,hne,hu,hv,he⟩
  · letI : Fact p.Prime := ⟨hp⟩
    by_cases hodd : p = 2
    · subst p
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
      push_cast at hd
      exact inert J hj e A B C hform 2 hp hi (isotropic_two _ _ _ hd)
    have ht : (2:ZMod p) ≠ 0 := by
      intro h
      have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
      have := hp.two_le
      omega
    apply inert J hj e A B C hform p hp hi
    rw [criterion _ _ _ ht]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    push_cast at hd
    rw [← sub_eq_zero.mp hd,sub_self]
    exact ⟨0,by ring⟩
  · have hm := max_of_norm hp hu
    have hn := max_of_norm hp hv
    obtain ⟨z,hz,hz'⟩ := outside J hj e U V hm hn hne
    obtain ⟨w,hw,hw'⟩ := outside J hj e V U hn hm hne.symm
    have cover := cover_split J hj e A B C hform p hp U V hu hv he
    have hh := closed A B C p hp hd z w ((cover z).mpr (.inl hz)) ((cover w).mpr (.inr hw))
    have hh' := (cover _).mp hh
    rw [map_add] at hh'
    change (e z).val + (e w).val ∈ J*U ∨ (e z).val + (e w).val ∈ J*V at hh'
    rcases hh' with h|h
    · exact hw' (by simpa using (J*U).sub_mem h hz)
    · exact hz' (by simpa using (J*V).sub_mem h hw)

include hj hform in
theorem depth (N : ℕ) (hn : 0 < N) (hpos : 0 < 4*A*C-B^2)
    (hcase : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      (span {(p:𝓞 K)}).IsPrime ∨ ∃ U V : Ideal (𝓞 K),
      U ≠ V ∧ absNorm U = p ∧ absNorm V = p ∧ U*V = span {(p:𝓞 K)}) :
    ∃ m : ℕ, (4*A*C-B^2)*(N:ℤ)^2 ∣ (↑(N^m):ℤ) := by
  let D := 4*A*C-B^2
  have hd : D.toNat ≠ 0 := by unfold D;omega
  have hsup : D.toNat.primeFactors ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hn.ne'⟩
    by_contra he
    apply unramified J hj e A B C hform p hpr (hcase p hpr he)
    have h' : (p:ℤ) ∣ (D.toNat:ℤ) := by exact_mod_cast hpd
    rw [Int.toNat_of_nonneg (show 0 ≤ D from hpos.le)] at h'
    exact h'
  obtain ⟨k,hk⟩ := (Nat.exists_dvd_pow_iff hd hn.ne').mpr hsup
  refine ⟨k+2,?_⟩
  have hh : (D.toNat:ℤ) ∣ (↑(N^k):ℤ) := by exact_mod_cast hk
  rw [Int.toNat_of_nonneg (show 0 ≤ D from hpos.le)] at hh
  rw [pow_add,Int.natCast_mul,Int.natCast_pow N 2]
  exact mul_dvd_mul hh (dvd_refl _)

end IdealPoisson.Splitting

namespace IdealPoisson.Splitting
open NumberField Ideal
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

theorem scalar_jacobi (J : Ideal (𝓞 K)) (hj : J ≠ ⊥)
    (e : (Fin 2 → ℤ) ≃ₗ[ℤ] J) (A B C : ℤ)
    (hform : ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
      (absNorm J : ℤ) * (A*x^2+B*x*y+C*y^2))
    (hK : Module.finrank ℚ K = 2) (N : ℕ)
    (χ : Ideal (𝓞 K) →* ℂ)
    (hp : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      let D := span {(p : 𝓞 K)}
      let d := if p % 3 = 1 then (1 : ℂ) else -1
      (D.IsPrime ∧ χ D = -d) ∨
      (χ D = d ∧ ∃ U V : Ideal (𝓞 K), U ≠ V ∧ absNorm U = p ∧ absNorm V = p ∧ U*V = D))
    {f : ℕ} (hN : N ∣ f)
    (δ : DirichletCharacter ℂ f)
    (hδ : ∀ p : ℕ, p.Prime → ¬ p ∣ (2*f) → δ p = if p % 3 = 1 then (1:ℂ) else -1)
    (n : ℕ) (hn : n.Coprime (2*f)) :
    χ (span {(n:𝓞 K)}) = δ n * (jacobiSym (-(4*A*C-B^2)) n:ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1,jacobiSym.one_right]
      rw [← Ideal.one_eq_top,map_one]
    have h0 : n ≠ 0 := by
      intro h
      rw [h,Nat.coprime_zero_left] at hn
      omega
    obtain ⟨p,hpr,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m,rfl⟩ := hd
    obtain ⟨hc,hm⟩ := Nat.coprime_mul_iff_left.mp hn
    have hm' := right_ne_zero_of_mul h0
    have hl : m < p * m := by nlinarith [Nat.pos_of_ne_zero hm',hpr.two_le]
    letI : Fact p.Prime := ⟨hpr⟩
    have hpf := hpr.coprime_iff_not_dvd.mp hc
    have ht : (2:ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      exact hpf (hd.trans (dvd_mul_right _ _))
    have hu := hp p hpr (fun hh => hpf (hh.trans (hN.trans (dvd_mul_left _ _))))
    have hd' := unramified J hj e A B C hform p hpr
      (hu.imp And.left And.right)
    have hdisc : ((-(4*A*C-B^2):ℤ) : ZMod p) = (B:ZMod p)^2 - 4*(A:ZMod p)*(C:ZMod p) := by
      push_cast
      ring
    have hnz : ((-(4*A*C-B^2):ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg,neg_ne_zero]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd'
    have hs : (jacobiSym (-(4*A*C-B^2)) p:ℂ) =
        if IsSquare ((B:ZMod p)^2-4*(A:ZMod p)*(C:ZMod p)) then (1:ℂ) else -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      split_ifs with hh
      · rw [(legendreSym.eq_one_iff p hnz).mpr (by rw [hdisc]; exact hh),Int.cast_one]
      · rw [(legendreSym.eq_neg_one_iff p).mpr (by rw [hdisc]; exact hh),Int.cast_neg,Int.cast_one]
    rw [Nat.cast_mul,← Ideal.span_singleton_mul_span_singleton,map_mul,
      scalar J hj e A B C hform hK p hpr ht χ _ hu, ih m hl hm, Nat.cast_mul,map_mul,
      jacobiSym.mul_right' _ hpr.ne_zero hm',Int.cast_mul,hs,hδ _ hpr hpf]
    ring

end IdealPoisson.Splitting

namespace IdealPoisson.Jacobi
open Polynomial
open scoped Classical
noncomputable section

variable {q : ℕ} [NeZero q]

private lemma transfer {L : Type} [Field L] {x : ℂ} {y : L}
    (hx : IsPrimitiveRoot x q) (hy : IsRoot (cyclotomic q L) y)
    (P : ℤ[X]) (h : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd (hx.isIntegral (NeZero.pos q)) h
  rw [← cyclotomic_eq_minpoly hx (NeZero.pos q)] at hQ
  rw [IsRoot.def] at hy
  rw [hQ,map_mul,aeval_def,eval₂_eq_eval_map,show algebraMap ℤ L = Int.castRingHom L from rfl,map_cyclotomic_int,hy,zero_mul]

private lemma same_square {ι : Type} [Fintype ι] (a : ι → ℕ)
    {x : ℂ} (hx : IsPrimitiveRoot x q) (d : ℤ)
    (h : (∑ i, x ^ a i)^2 = (d:ℂ) * q^2)
    {L : Type} [Field L] {y : L} (hy : IsRoot (cyclotomic q L) y) :
    (∑ i, y ^ a i)^2 = (d:L) * q^2 := by
  let P : ℤ[X] := (∑ i, X ^ a i)^2 - (d:ℤ[X]) * (q:ℤ[X])^2
  have hP : aeval x P = 0 := by simp [P,h]
  simpa [P,sub_eq_zero] using transfer hx hy P hP

private lemma same_sign {ι : Type} [Fintype ι] (a : ι → ℕ)
    {x : ℂ} (hx : IsPrimitiveRoot x q) (p : ℕ) (d : ℤ)
    (h : (∑ i, (x ^ a i)^p) = (d:ℂ) * ∑ i, x ^ a i)
    {L : Type} [Field L] {y : L} (hy : IsRoot (cyclotomic q L) y) :
    (∑ i, (y ^ a i)^p) = (d:L) * ∑ i, y ^ a i := by
  let P : ℤ[X] := (∑ i, (X ^ a i)^p) - (d:ℤ[X]) * ∑ i, X ^ a i
  have hP : aeval x P = 0 := by simp [P,h]
  simpa [P,sub_eq_zero] using transfer hx hy P hP

private lemma prime_Frobenius {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq : ¬p ∣ q) (d : ℤ) {L : Type} [Field L] [Algebra (ZMod p) L]
    (x : L) (h : x^2 = (d:L)*q^2) :
    x^p = (legendreSym p d:L)*x := by
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have he : 2*(p/2) = p-1 := by omega
  have hf := ZMod.pow_card_sub_one_eq_one
    (show (q:ZMod p) ≠ 0 from mt (ZMod.natCast_eq_zero_iff q p).mp hq)
  have hl := congrArg (algebraMap (ZMod p) L) (legendreSym.eq_pow p d)
  have hg := congrArg (algebraMap (ZMod p) L) hf
  simp only [map_pow,map_natCast,map_intCast,map_one] at hl hg
  calc
    x^p = (x^2)^(p/2) * x := by rw [← pow_mul,← pow_succ,show 2*(p/2)+1=p by omega]
    _ = _ := by rw [h,mul_pow,← pow_mul,he,hg,mul_one,hl]

set_option maxHeartbeats 800000 in
private lemma prime {ι : Type} [Fintype ι] (a : ι → ℕ)
    {x : ℂ} (hx : IsPrimitiveRoot x q) (d : ℤ) (hd : d ∣ (q:ℤ))
    (h : (∑ i, x ^ a i)^2 = (d:ℂ) * q^2)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq : ¬p ∣ q) :
    (∑ i, (x^a i)^p) = (legendreSym p d:ℂ) * ∑ i, x^a i := by
  have hp' : p.Prime := Fact.out
  have hc : p.Coprime q := hp'.coprime_iff_not_dvd.mpr hq
  have hq' : (q:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q p).mp hq
  have hd' : (d:ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨b,hb⟩ := hd
    apply hq'
    rw [← Int.cast_natCast,hb,Int.cast_mul,h0,zero_mul]
  have hxs := same_square a hx d h
    ((hx.pow_of_coprime p hc).isRoot_cyclotomic (NeZero.pos q))
  have hh : (∑ i, (x^a i)^p)^2 =
      ((legendreSym p d:ℂ) * ∑ i, x^a i)^2 := by
    have hχ : (legendreSym p d:ℂ)^2 = 1 := by exact_mod_cast legendreSym.sq_one p hd'
    rw [mul_pow,hχ,one_mul,h]
    convert hxs using 2
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul,← pow_mul,mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he | he
  · exact he
  exfalso
  let L := AlgebraicClosure (ZMod p)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root (cyclotomic q L)
    (degree_cyclotomic_pos q L (NeZero.pos q)).ne.symm
  have h1 := same_square a hx d h hy
  have h2 := same_sign a hx p (-legendreSym p d) (by rw [Int.cast_neg,neg_mul,he]) hy
  have h3 := prime_Frobenius hp hq d _ h1
  have ht : (2:L) ≠ 0 := by
    intro h0
    have hn : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hn
    have := hp'.two_le
    omega
  have hx0 : (∑ i, y^a i) ≠ 0 := by
    intro hh'
    rw [hh', zero_pow (by decide : 2 ≠ 0)] at h1
    have hd0 : (d:L) ≠ 0 := by
      simpa only [map_intCast,map_natCast] using ((map_ne_zero_iff (algebraMap (ZMod p) L)
        (algebraMap (ZMod p) L).injective).mpr hd')
    have hq0 : (q:L) ≠ 0 := by
      simpa only [map_intCast,map_natCast] using ((map_ne_zero_iff (algebraMap (ZMod p) L)
        (algebraMap (ZMod p) L).injective).mpr hq')
    exact (mul_ne_zero hd0 (pow_ne_zero 2 hq0)) h1.symm
  rw [← sum_pow_char,Int.cast_neg,neg_mul,← h3] at h2
  exact (mul_ne_zero ht (pow_ne_zero p hx0)) (by rw [two_mul,add_eq_zero_iff_eq_neg];exact h2)

theorem all {ι : Type} [Fintype ι] (a : ι → ℕ)
    {x : ℂ} (hx : IsPrimitiveRoot x q) (d : ℤ) (hd : d ∣ (q:ℤ))
    (h : (∑ i, x ^ a i)^2 = (d:ℂ) * q^2)
    (n : ℕ) (hn : n.Coprime (2*q)) :
    (∑ i, (x^a i)^n) = (jacobiSym d n:ℂ) * ∑ i, x^a i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1,jacobiSym.one_right]
    have h0 : n ≠ 0 := by intro hz;rw [hz,Nat.coprime_zero_left] at hn;omega
    obtain ⟨p,hpr,hdv⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m,rfl⟩ := hdv
    obtain ⟨hc,hm⟩ := Nat.coprime_mul_iff_left.mp hn
    have hm' := right_ne_zero_of_mul h0
    have hl : m < p*m := by nlinarith [Nat.pos_of_ne_zero hm',hpr.two_le]
    letI : Fact p.Prime := ⟨hpr⟩
    have hpq := hpr.coprime_iff_not_dvd.mp hc
    have hp : p ≠ 2 := by intro h';subst p; exact hpq (dvd_mul_right 2 q)
    have hmx := hx.pow_of_coprime m (hm.of_dvd_right (dvd_mul_left q 2))
    have hms := same_square a hx d h (hmx.isRoot_cyclotomic (NeZero.pos q))
    have hmul (i : ι) : (x^m)^a i = (x^a i)^m := by rw [← pow_mul,← pow_mul,mul_comm]
    have hfinal := prime a hmx d hd hms hp (fun he => hpq (he.trans (dvd_mul_left q 2)))
    simp_rw [hmul] at hfinal
    rw [ih m hl hm] at hfinal
    rw [jacobiSym.mul_right' _ hpr.ne_zero hm',Int.cast_mul,← jacobiSym.legendreSym.to_jacobiSym,
      mul_assoc,← hfinal]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm p m,pow_mul (x ^ a i) m p]

theorem transport {ι : Type} [Fintype ι] (Q : ι → ZMod q)
    (d : ℤ) (hd : d ∣ (q:ℤ))
    (h : (∑ i, ZMod.stdAddChar (Q i))^2 = (d:ℂ) * q^2)
    (n : ℕ) (u : (ZMod q)ˣ) (hn : n.Coprime (2*q)) (hu : (n:ZMod q) = u) :
    (jacobiSym d n:ℂ) * (∑ i, ZMod.stdAddChar ((↑(u⁻¹):ZMod q)*Q i)) =
      ∑ i, ZMod.stdAddChar (Q i) := by
  let x := ZMod.stdAddChar (↑(u⁻¹):ZMod q)
  have hx : IsPrimitiveRoot x q := by
    have h1 : IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod q)) q := by
      have he := ZMod.stdAddChar_coe (N := q) 1
      simp only [Int.cast_one,mul_one] at he
      rw [he]
      exact Complex.isPrimitiveRoot_exp q (NeZero.ne q)
    have hw := h1.pow_of_coprime _ (ZMod.val_coe_unit_coprime (u⁻¹))
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at hw
    exact hw
  let a : ι → ℕ := fun i => (Q i).val
  have he (i : ι) : x ^ a i = ZMod.stdAddChar ((↑(u⁻¹):ZMod q)*Q i) := by
    simp only [x,a,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  have he' (i : ι) : (x ^ a i)^n = ZMod.stdAddChar (Q i) := by
    rw [he,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,hu,← mul_assoc,Units.mul_inv,one_mul]
  have hw : (∑ i, x^a i)^2 = (d:ℂ)*q^2 := by
    have h1 : IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod q)) q := by
      have ht := ZMod.stdAddChar_coe (N := q) 1
      simp only [Int.cast_one,mul_one] at ht
      rw [ht]
      exact Complex.isPrimitiveRoot_exp q (NeZero.ne q)
    refine same_square a h1 d ?_ (hx.isRoot_cyclotomic (NeZero.pos q))
    simpa only [a,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,
      ZMod.natCast_zmod_val] using h
  have hh := all a hx d hd hw n hn
  simp_rw [he',he] at hh
  exact hh.symm

end
end IdealPoisson.Jacobi

namespace IdealPoisson
open NumberField Ideal ThetaBinary
open scoped Classical

/-- A purely finite arithmetic statement. No series or weight in this input.
The argument of the Jacobi symbol is the negative discriminant determinant. -/
def QuadraticGauss : Prop :=
  ∀ (a b c : ℤ), 0 < a → 0 < 4*a*c-b^2 →
  ∀ (f : ℕ) [NeZero f], (4*a*c-b^2) ∣ (f:ℤ) →
  ∀ (n : ℕ) (u : (ZMod f)ˣ), n.Coprime (2*f) → (n:ZMod f) = u →
  (jacobiSym (-(4*a*c-b^2)) n:ℂ) *
    (∑ x : ZMod f × ZMod f, ZMod.stdAddChar (-((↑(u⁻¹):ZMod f)*Q (a:ZMod f) b c x))) =
    -Complex.I * f * (Real.sqrt (4*a*c-b^2 : ℤ):ℂ)

variable {K : Type} [Field K] [NumberField K]

def PrimeLaw (χ : Ideal (𝓞 K) →* ℂ) (N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    let D := span {(p : 𝓞 K)}
    let d := if p % 3 = 1 then (1 : ℂ) else -1
    (D.IsPrime ∧ χ D = -d) ∨
    (χ D = d ∧ ∃ U V : Ideal (𝓞 K), U ≠ V ∧ absNorm U = p ∧ absNorm V = p ∧ U*V = D)

structure Realises (χ : Ideal (𝓞 K) →* ℂ) (P : Binary) where
  J : Ideal (𝓞 K)
  hj : J ≠ ⊥
  e : (Fin 2 → ℤ) ≃ₗ[ℤ] J
  form : ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
    (absNorm J : ℤ) * (P.A*x^2 + P.B*x*y + P.C*y^2)
  scalar : ∀ (u : ℤ) (z : ℤ × ℤ), P.w (u • z) = χ (span {(u:𝓞 K)}) * P.w z

namespace Realises
variable {χ : Ideal (𝓞 K) →* ℂ} {P : Binary} (T : Realises χ P)

include T in
theorem power (hN : PrimeLaw χ P.M) : ∃ m : ℕ, P.D*(P.M:ℤ)^2 ∣ (↑(P.M^m):ℤ) :=
  Splitting.depth T.J T.hj T.e P.A P.B P.C T.form P.M P.hM P.hD
    (fun p hp hn => (hN p hp hn).imp And.left And.right)

include T in
theorem local_data (hK : Module.finrank ℚ K = 2) (hN : PrimeLaw χ P.M)
    (hG : QuadraticGauss) {f : ℕ} [NeZero f] (δ : DirichletCharacter ℂ f)
    (hδ : ∀ p : ℕ, p.Prime → ¬ p ∣ (2*f) → δ p = if p % 3 = 1 then (1:ℂ) else -1)
    (hd : P.D * (P.M:ℤ)^2 ∣ (f:ℤ)) : P.Local f δ := by
  have hf : P.M ∣ f := by
    obtain ⟨k,hk⟩ := hd
    exact_mod_cast (show (P.M:ℤ) ∣ (f:ℤ) from ⟨P.D*P.M*k,by rw [hk];ring⟩)
  intro z u
  have hd' : P.D ∣ (f:ℤ) := (dvd_mul_right _ _).trans hd
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective (dvd_mul_left f 2) u
  let n := (v : ZMod (2*f)).val
  have hn : n.Coprime (2*f) := ZMod.val_coe_unit_coprime v
  have hn' : (n:ZMod f) = u := by
    rw [← hv,ZMod.unitsMap_val]
    have he := ZMod.cast_natCast (R := ZMod f) (dvd_mul_left f 2) n
    rw [show (n:ZMod (2*f)) = v from ZMod.natCast_zmod_val _] at he
    exact he.symm
  let x : ℤ × ℤ := (z.1.val,z.2.val)
  have hx : Binary.reduce f x = z := by simp [Binary.reduce,x]
  have hy : Binary.reduce f ((n:ℤ) • x) = scale (u:ZMod f) z := by
    simp [Binary.reduce,scale,x,zsmul_eq_mul,hn']
  have hs := Splitting.scalar_jacobi T.J T.hj T.e P.A P.B P.C T.form
    hK P.M χ hN hf δ hδ n hn
  rw [hn'] at hs
  have base := hG P.A P.B P.C P.hA P.hD f hd' n u hn hn'
  change _ = P.low f z * P.K f * δ u
  rw [← hy,P.low_eq f hf,← hx,P.low_eq f hf,T.scalar,Int.cast_natCast,hs]
  unfold Binary.K Binary.D
  linear_combination P.w x * δ u * base

end Realises

theorem deep {N k : ℕ} (hK : Module.finrank ℚ K = 2)
    (χ : Ideal (𝓞 K) →* ℂ) (hlaw : PrimeLaw χ N) (hG : QuadraticGauss)
    (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n:ℝ))
    (G : Fin k → Binary) (hN : ∀ i, (G i).M = N)
    (T : ∀ i, Realises χ (G i))
    (hg : ∀ n : ℕ, n ≠ 0 → a n = ∑ i, (G i).coeff n) :
    ∃ m : ℕ, ∀ (f : ℕ) [NeZero f] (hf : 0 < f), N^m ∣ f →
    ∀ (ψ δ : DirichletCharacter ℂ f), ψ.IsPrimitive → (ψ*δ).IsPrimitive →
      (∀ p : ℕ, p.Prime → ¬ p ∣ (2*f) → δ p = if p % 3 = 1 then (1:ℂ) else -1) →
      Nonempty (Tiles (twist a ha f hf ψ) (twist a ha f hf (ψ*δ)⁻¹)
        (Binary.root f ψ δ)) := by
  have law (i : Fin k) : PrimeLaw χ (G i).M := (hN i).symm ▸ hlaw
  choose m hm using fun i => (T i).power (law i)
  refine ⟨∑ i, m i,?_⟩
  intro f _ hf h ψ δ hψ hψ' hδ
  have hd (i : Fin k) : (G i).D * ((G i).M:ℤ)^2 ∣ (f:ℤ) := by
    refine (hm i).trans ?_
    have hle : m i ≤ ∑ j, m j := Finset.single_le_sum
      (f := m) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hN i]
    exact_mod_cast (pow_dvd_pow N hle).trans h
  exact ⟨Binary.assemble f hf ψ δ a ha hψ hψ' G hg hd
    (fun i => (T i).local_data hK (law i) hG δ hδ (hd i))⟩

theorem from_ideals (hK : Module.finrank ℚ K = 2)
    (N : ℕ) (hn : 1 < N) (χ : Ideal (𝓞 K) →* ℂ) (hlaw : PrimeLaw χ N)
    (hG : QuadraticGauss)
    (hw : ∃ (k : ℕ) (A B C : Fin k → ℤ) (w : Fin k → ℤ × ℤ → ℂ),
      (∀ i, 0 < A i ∧ 0 < 4*A i*C i-B i^2 ∧ w i (0,0) = 0 ∧
        (∀ x y : ℤ × ℤ, w i (x + N • y) = w i x) ∧
        (∀ (u : ℤ) (z : ℤ × ℤ), w i (u • z) = χ (span {(u : 𝓞 K)}) * w i z) ∧
        ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ ∃ e : (Fin 2 → ℤ) ≃ₗ[ℤ] J,
          ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
            (absNorm J : ℤ)*(A i*x^2+B i*x*y+C i*y^2)) ∧
      ∀ n : ℕ, n ≠ 0 →
        (∑ᶠ I ∈ {I : Ideal (𝓞 K) | absNorm I = n}, χ I) =
        ∑ i, ∑' z : {z : ℤ × ℤ // A i*z.1^2+B i*z.1*z.2+C i*z.2^2 = (n : ℤ)}, w i z.val) :
    let a := fun n : ℕ => ∑ᶠ I ∈ {I : Ideal (𝓞 K) | absNorm I = n}, χ I
    ∀ ha : (∀ n : ℕ, ‖a n‖ ≤ (n:ℝ)), ∃ m : ℕ, ∀ (f : ℕ) [NeZero f] (hf : 0 < f), N^m ∣ f →
    ∀ (ψ δ : DirichletCharacter ℂ f), ψ.IsPrimitive → (ψ*δ).IsPrimitive →
      (∀ p : ℕ, p.Prime → ¬ p ∣ (2*f) → δ p = if p % 3 = 1 then (1:ℂ) else -1) →
      Nonempty (Tiles (twist a ha f hf ψ) (twist a ha f hf (ψ*δ)⁻¹)
        (Binary.root f ψ δ)) := by
  intro a ha
  obtain ⟨k,A,B,C,w,H,h⟩ := hw
  let G : Fin k → Binary := fun i =>
    ⟨A i,B i,C i,N,w i,(H i).1,(H i).2.1,by omega,(H i).2.2.1,(H i).2.2.2.1⟩
  have hT (i : Fin k) : Nonempty (Realises χ (G i)) := by
    obtain ⟨J,hj,e,he⟩ := (H i).2.2.2.2.2
    exact ⟨⟨J,hj,e,he,(H i).2.2.2.2.1⟩⟩
  exact deep hK χ hlaw hG a ha G (fun _ => rfl)
    (fun i => Classical.choice (hT i)) h

end IdealPoisson

namespace Weight19

open NumberField Ideal

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

/-- The principal weight descends even at residue classes which are nonunits. -/
theorem periodic (hK : Module.finrank ℚ K = 2) (hN : 1 < N)
    (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ J, ψ J = 0 ↔ ¬ (absNorm J).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = 1)
    (x y : 𝓞 K) (hd : (N : 𝓞 K) ∣ x - y) :
    ψ (span {x}) = ψ (span {y}) := by
  have ray (a : 𝓞 K) (ha : (N : 𝓞 K) ∣ a - 1) : ψ (span {a}) = 1 := by
    refine hr a ?_ ha
    intro he
    rw [he, zero_sub, dvd_neg] at ha
    have ht : span {(N : 𝓞 K)} = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_singleton.mpr ha)
    have h := Ideal.absNorm_eq_one_iff.mpr ht
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, pow_two] at h
    nlinarith
  have aux (a b : 𝓞 K) (hab : (N : 𝓞 K) ∣ a - b) (ha : ψ (span {a}) ≠ 0) :
      ψ (span {a}) = ψ (span {b}) := by
    have hc : (absNorm (span {a})).Coprime N := by
      by_contra hn
      exact ha ((hz _).mpr hn)
    have hc' : IsCoprime ((absNorm (span {a}) : ℕ) : 𝓞 K) (N : 𝓞 K) := hc.cast
    obtain ⟨u,v,hu⟩ := hc'
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (span {a}))
    rw [hw] at hu
    let z := u*w
    have h1 : (N : 𝓞 K) ∣ a*z - 1 := by
      refine ⟨-v, ?_⟩
      dsimp [z]
      linear_combination hu
    have h2 : (N : 𝓞 K) ∣ b*z - 1 := by
      rw [show b*z - 1 = a*z - 1 - (a-b)*z by ring]
      exact dvd_sub h1 (dvd_mul_of_dvd_left hab z)
    have ea := ray _ h1
    have eb := ray _ h2
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul] at ea eb
    have hn : ψ (span {z}) ≠ 0 := by
      intro h
      rw [h, mul_zero] at ea
      exact zero_ne_one ea
    exact mul_right_cancel₀ hn (ea.trans eb.symm)
  by_cases hx : ψ (span {x}) = 0
  · by_cases hy : ψ (span {y}) = 0
    · exact hx.trans hy.symm
    exact (aux y x (by rw [← neg_sub, dvd_neg]; exact hd) hy).symm
  exact aux x y hd hx


end Weight19



namespace ImagAttack

open NumberField Ideal

variable {K : Type} [Field K] [NumberField K]

/-- Ideals in the inverse class, without any choice of class group model. -/
abbrev Fibre (J : Ideal (𝓞 K)) (n : ℕ) :=
  {I : Ideal (𝓞 K) // absNorm I = n ∧ ∃ a : 𝓞 K, span {a} = J * I}

abbrev Shell (J : Ideal (𝓞 K)) (n : ℕ) :=
  {x : 𝓞 K // x ∈ J ∧ absNorm (span {x}) = absNorm J * n}

/-- Every ideal contributes exactly one orbit of generators to the norm shell. -/
theorem parameterize (J : Ideal (𝓞 K)) (hJ : J ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ e : (Fibre J n × (𝓞 K)ˣ) ≃ Shell J n,
      ∀ i u, span {(e (i,u)).val} = J * i.val := by
  classical
  have hnorm : absNorm J ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hJ
  choose a ha using (fun i : Fibre J n => i.property.2)
  have hgen (i : Fibre J n) (u : (𝓞 K)ˣ) :
      span {a i * (u : 𝓞 K)} = J * i.val := by
    rw [← ha i]
    symm
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u, rfl⟩
  have hne (i : Fibre J n) : a i ≠ 0 := by
    intro hz
    have hh := congrArg (Ideal.absNorm : Ideal (𝓞 K) → ℕ) (ha i)
    rw [hz, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.absNorm_eq_zero_iff.mpr rfl,
      map_mul, i.property.1] at hh
    exact mul_ne_zero hnorm hn hh.symm
  let f : Fibre J n × (𝓞 K)ˣ → Shell J n := fun p =>
    ⟨a p.1 * (p.2 : 𝓞 K), by
      apply (Ideal.span_singleton_le_iff_mem _).mp
      rw [hgen]
      exact Ideal.dvd_iff_le.mp (dvd_mul_right _ _), by
      rw [hgen, map_mul, p.1.property.1]⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have he : a i * (u : 𝓞 K) = a j * (v : 𝓞 K) := congrArg Subtype.val h
    have hij : i = j := by
      apply Subtype.ext
      apply mul_left_cancel₀ hJ
      rw [← hgen i u, ← hgen j v, he]
    subst j
    have huv : u = v := Units.ext (mul_left_cancel₀ (hne i) he)
    subst v
    rfl
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr x.property.1)
    have hi := x.property.2
    rw [hI, map_mul] at hi
    let i : Fibre J n := ⟨I, mul_left_cancel₀ hnorm hi, x.val, hI⟩
    have he : span {a i} = span {x.val} := (ha i).trans hI.symm
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
    exact ⟨(i,u), Subtype.ext hu⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, hgen⟩

theorem shell_sum (J : Ideal (𝓞 K)) (hJ : J ≠ 0) (n : ℕ) (hn : n ≠ 0)
    [Fintype (Fibre J n)] [Fintype (Shell J n)] [Fintype (𝓞 K)ˣ]
    (ψ : Ideal (𝓞 K) →* ℂ) :
    (∑ x : Shell J n, ψ (span {x.val})) =
      (Fintype.card (𝓞 K)ˣ : ℂ) * ψ J * ∑ i : Fibre J n, ψ i.val := by
  classical
  obtain ⟨e,he⟩ := parameterize J hJ n hn
  rw [← Equiv.sum_comp e (fun x => ψ (span {x.val})), Fintype.sum_prod_type]
  simp_rw [he, map_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_assoc]


open NumberField.InfinitePlace

theorem finite_units (hK : Module.finrank ℚ K = 2) (nr : ∀ _e : K →+* ℝ, False) :
    Finite (𝓞 K)ˣ := by
  classical
  haveI : IsEmpty {w : InfinitePlace K // IsReal w} :=
    ⟨fun w => nr (embedding_of_isReal w.property)⟩
  have h0 : nrRealPlaces K = 0 := Fintype.card_eq_zero
  have hr : NumberField.Units.rank K = 0 := by
    unfold NumberField.Units.rank
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have hd := card_add_two_mul_card_eq_rank K
    omega
  letI : IsEmpty (Fin (NumberField.Units.rank K)) := by rw [hr]; infer_instance
  apply Finite.of_surjective (fun u : NumberField.Units.torsion K => u.val)
  intro x
  obtain ⟨z,hz,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  exact ⟨z.1, by simpa using hz.symm⟩

set_option maxHeartbeats 1200000 in
theorem all_classes (hK : Module.finrank ℚ K = 2) (nr : ∀ _e : K →+* ℝ, False)
    (N f : ℕ) (hN : 0 < N) (hf : 0 < f) (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) :
    ∃ (k : ℕ) (J : Fin k → Ideal (𝓞 K)),
    (∀ i, J i ≠ ⊥ ∧ (N*f).Coprime (absNorm (J i))) ∧
    (∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃! i, Submodule.IsPrincipal (J i * I)) ∧
    ∀ n : ℕ, n ≠ 0 →
      (∑ᶠ I ∈ {I : Ideal (𝓞 K) | absNorm I = n}, ψ I) =
        ∑ i, (∑ᶠ x : Shell (J i) n, ψ (span {x.val})) /
          ((Nat.card (𝓞 K)ˣ : ℂ) * ψ (J i)) := by
  classical
  haveI := finite_units hK nr
  letI := Fintype.ofFinite (𝓞 K)ˣ
  obtain ⟨k,J,hJ,hclass⟩ := Boundary.CoprimeRepresentatives.representatives K (N*f) (Nat.mul_pos hN hf)
  refine ⟨k,J,hJ,hclass,?_⟩
  intro n hn
  let U := {I : Ideal (𝓞 K) | absNorm I = n}
  haveI : Finite U := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  letI := Fintype.ofFinite U
  let f (z : Σ i, Fibre (J i) n) : U := ⟨z.2.val,z.2.property.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,⟨I,hi,ai,ei⟩⟩ ⟨j,⟨B,hb,aj,ej⟩⟩ h
      have he : I = B := congrArg Subtype.val h
      subst B
      have hne : I ≠ ⊥ := by intro h; rw [h,Ideal.absNorm_bot] at hi; exact hn hi.symm
      have hij : i = j := (hclass I hne).unique ⟨ai,ei.symm⟩ ⟨aj,ej.symm⟩
      subst j
      rfl
    · rintro ⟨I,hi⟩
      change absNorm I = n at hi
      have hne : I ≠ ⊥ := by intro h; rw [h,Ideal.absNorm_bot] at hi; exact hn hi.symm
      obtain ⟨i,hp⟩ := (hclass I hne).exists
      letI : Submodule.IsPrincipal (J i * I) := hp
      exact ⟨⟨i,I,hi,_,Ideal.span_singleton_generator (J i * I)⟩,rfl⟩
  let e := Equiv.ofBijective f hf
  haveI : ∀ i, Finite (Fibre (J i) n) := fun i =>
    Finite.of_injective (fun x : Fibre (J i) n => (⟨x.val,x.property.1⟩ : U))
      (fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h))
  letI : ∀ i, Fintype (Fibre (J i) n) := fun i => Fintype.ofFinite _
  rw [← finsum_set_coe_eq_finsum_mem U, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp e (fun x => ψ x.val), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨d,_⟩ := parameterize (J i) (hJ i).1 n hn
  letI := Fintype.ofEquiv _ d
  have hpsi : ψ (J i) ≠ 0 := fun h => (hz _).mp h ((hJ i).2.symm.of_dvd_right (dvd_mul_right N _))
  have hu : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [finsum_eq_sum_of_fintype, shell_sum (J i) (hJ i).1 n hn ψ,
    ← Nat.card_eq_fintype_card]
  exact (mul_div_cancel_left₀ _ (mul_ne_zero hu hpsi)).symm

end ImagAttack

namespace ImagBinary

open NumberField NumberField.InfinitePlace
open Ideal (absNorm span)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem complex_norm (hK : Module.finrank ℚ K = 2) (nr : ∀ _e : K →+* ℝ, False) :
    ∃ φ : 𝓞 K →+* ℂ, ∀ a, (absNorm (span {a}) : ℝ) = Complex.normSq (φ a) := by
  haveI : IsEmpty {w : InfinitePlace K // IsReal w} :=
    ⟨fun w => nr (embedding_of_isReal w.property)⟩
  have h0 : nrRealPlaces K = 0 := Fintype.card_eq_zero
  have hc : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have hd := card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hc
  letI : Unique (InfinitePlace K) := hu
  let w : InfinitePlace K := default
  have hw : mult w = 2 := if_neg (fun h => nr (embedding_of_isReal h))
  refine ⟨(embedding w).comp (algebraMap (𝓞 K) K), ?_⟩
  intro a
  have ha := prod_eq_abs_norm (a : K)
  rw [Fintype.prod_unique] at ha
  change w (a : K) ^ mult w = _ at ha
  rw [hw, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast] at ha
  change (absNorm (span {a}) : ℝ) = Complex.normSq (embedding w (a : K))
  rw [Complex.normSq_eq_norm_sq, norm_embedding_eq, ha,
    Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem polynomial (hK : Module.finrank ℚ K = 2) (nr : ∀ _e : K →+* ℝ, False)
    (a b : 𝓞 K) (x y : ℤ) :
    (absNorm (span {(x : 𝓞 K)*a + (y : 𝓞 K)*b}) : ℤ) =
      (absNorm (span {a}) : ℤ) * x^2 +
      ((absNorm (span {a + b}) : ℤ) - absNorm (span {a}) - absNorm (span {b})) * x*y +
      (absNorm (span {b}) : ℤ) * y^2 := by
  obtain ⟨φ,hφ⟩ := complex_norm hK nr
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [hφ, map_add, map_mul, map_intCast, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

set_option maxHeartbeats 900000 in
theorem binary (hK : Module.finrank ℚ K = 2) (nr : ∀ _e : K →+* ℝ, False)
    (J : Ideal (𝓞 K)) (hj : J ≠ ⊥) :
    ∃ (e : (Fin 2 → ℤ) ≃ₗ[ℤ] J) (A B C : ℤ),
      0 < A ∧ 0 < 4*A*C-B^2 ∧
      ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
        (absNorm J : ℤ) * (A*x^2+B*x*y+C*y^2) := by
  have hr : Module.finrank ℤ J = 2 := by
    have h := Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) J hj
    rw [RingOfIntegers.rank,hK] at h
    exact h
  let e := (Module.finBasisOfFinrankEq ℤ J hr).equivFun.symm
  let a := e ![1,0]
  let b := e ![0,1]
  have decomp (x y : ℤ) : (e ![x,y]).val = (x : 𝓞 K)*a.val + (y : 𝓞 K)*b.val := by
    have h : ![x,y] = x • (![1,0] : Fin 2 → ℤ) + y • (![0,1] : Fin 2 → ℤ) := by
      ext i
      fin_cases i <;> simp
    rw [h, map_add, map_smul, map_smul]
    change x • a.val + y • b.val = _
    rw [zsmul_eq_mul,zsmul_eq_mul]
  have div (v : J) : absNorm J ∣ absNorm (span {v.val}) :=
    map_dvd absNorm (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr v.property))
  obtain ⟨A,ha⟩ := div a
  obtain ⟨C,hc⟩ := div b
  obtain ⟨T,ht⟩ := div (a+b)
  change absNorm (span {a.val+b.val}) = absNorm J * T at ht
  let B : ℤ := (T : ℤ) - A - C
  have form (x y : ℤ) : (absNorm (span {(e ![x,y]).val}) : ℤ) =
      (absNorm J : ℤ) * ((A : ℤ)*x^2+B*x*y+(C : ℤ)*y^2) := by
    rw [decomp, polynomial hK nr, ha, hc, ht]
    dsimp [B]
    push_cast
    ring
  have pos (x y : ℤ) (hne : x ≠ 0 ∨ y ≠ 0) :
      0 < (A : ℤ)*x^2+B*x*y+(C : ℤ)*y^2 := by
    have hv : (e ![x,y]).val ≠ 0 := by
      intro h
      have he : e ![x,y] = 0 := Subtype.ext h
      have he' := e.injective (he.trans e.map_zero.symm)
      rcases hne with hx|hy
      · exact hx (congrFun he' 0)
      exact hy (congrFun he' 1)
    have hp : 0 < absNorm (span {(e ![x,y]).val}) :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hv))
    have hp' : 0 < (absNorm (span {(e ![x,y]).val}) : ℤ) := by exact_mod_cast hp
    rw [form] at hp'
    exact pos_of_mul_pos_right hp' (by positivity)
  have hA : 0 < (A : ℤ) := by simpa using pos 1 0 (Or.inl one_ne_zero)
  refine ⟨e,A,B,C,hA,?_,form⟩
  refine pos_of_mul_pos_right (a := (A : ℤ)) ?_ hA.le
  have hp' := pos (-B) (2 * (A : ℤ)) (Or.inr (by positivity))
  linarith only [hp']

end ImagBinary

namespace ImagAttack

open NumberField Ideal
variable {K : Type} [Field K] [NumberField K]

abbrev ZShell (A B C : ℤ) (n : ℕ) :=
  {z : ℤ × ℤ // A*z.1^2 + B*z.1*z.2 + C*z.2^2 = (n : ℤ)}

set_option maxHeartbeats 900000 in
theorem transport (hK : Module.finrank ℚ K = 2)
    (N : ℕ) (hN : 1 < N) (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ J, ψ J = 0 ↔ ¬ (absNorm J).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = 1)
    (J : Ideal (𝓞 K)) (hj : J ≠ ⊥)
    (hf : ∀ n : ℕ, n ≠ 0 → Finite (Shell J n))
    (e : (Fin 2 → ℤ) ≃ₗ[ℤ] J) (A B C : ℤ)
    (form : ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
        (absNorm J : ℤ) * (A*x^2+B*x*y+C*y^2)) :
    ∃ w : ℤ × ℤ → ℂ,
      (∀ z, w z = ψ (span {(e ![z.1,z.2]).val}) / ((Nat.card (𝓞 K)ˣ : ℂ) * ψ J)) ∧
      w (0,0) = 0 ∧
      (∀ x y : ℤ × ℤ, w (x + N • y) = w x) ∧
      (∀ (u : ℤ) (z : ℤ × ℤ), w (u • z) = ψ (span {(u : 𝓞 K)}) * w z) ∧
      ∀ n : ℕ, n ≠ 0 →
        (∑ᶠ x : Shell J n, ψ (span {x.val})) / ((Nat.card (𝓞 K)ˣ : ℂ) * ψ J) =
          ∑' z : ZShell A B C n, w z.val := by
  classical
  let g (z : ℤ × ℤ) := e ![z.1,z.2]
  let c := (Nat.card (𝓞 K)ˣ : ℂ) * ψ J
  refine ⟨fun z => ψ (span {(g z).val}) / c, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · have hg : g (0,0) = 0 := by
      unfold g
      rw [show (![(0 : ℤ),0] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> rfl, map_zero]
    have hψ : ψ ⊥ = 0 := (hz _).mpr (by rw [Ideal.absNorm_bot, Nat.coprime_zero_left]; omega)
    change ψ (span {(g (0,0)).val}) / c = 0
    rw [hg]
    change ψ (span {(0 : 𝓞 K)}) / c = 0
    rw [Ideal.span_singleton_zero,hψ,zero_div]
  · intro x y
    have hg : g (x + N • y) = g x + N • g y := by
      unfold g
      rw [← map_nsmul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> rfl
    have hd : (N : 𝓞 K) ∣ (g (x + N • y)).val - (g x).val := by
      rw [hg]
      change (N : 𝓞 K) ∣ (g x).val + N • (g y).val - (g x).val
      rw [add_sub_cancel_left, nsmul_eq_mul]
      exact dvd_mul_right _ _
    change ψ (span {(g (x + N • y)).val}) / c = ψ (span {(g x).val}) / c
    rw [Weight19.periodic hK hN ψ hz hr _ _ hd]
  · intro u z
    have hg : g (u • z) = u • g z := by
      unfold g
      rw [← map_smul]
      congr 1
      ext i
      fin_cases i <;> rfl
    change ψ (span {(g (u • z)).val}) / c = ψ (span {(u : 𝓞 K)}) * (ψ (span {(g z).val}) / c)
    rw [hg]
    change ψ (span {u • (g z).val}) / c = _
    rw [zsmul_eq_mul, ← Ideal.span_singleton_mul_span_singleton, map_mul, mul_div_assoc]
  intro n hn
  have hnorm : (absNorm J : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj)
  have test (z : ℤ × ℤ) : A*z.1^2+B*z.1*z.2+C*z.2^2 = (n : ℤ) ↔
      absNorm (span {(g z).val}) = absNorm J * n := by
    rw [← Int.natCast_inj, Int.natCast_mul]
    change _ ↔ (absNorm (span {(e ![z.1,z.2]).val}) : ℤ) = _
    rw [form, mul_right_inj' hnorm]
  let F : ZShell A B C n → Shell J n := fun z =>
    ⟨(g z.val).val, (g z.val).property, (test _).mp z.property⟩
  have bij : Function.Bijective F := by
    constructor
    · intro x y h
      have he : g x.val = g y.val := Subtype.ext (congrArg (fun z : Shell J n => z.val) h)
      have ht := e.injective he
      exact Subtype.ext (Prod.ext (congrFun ht 0) (congrFun ht 1))
    · intro x
      let u := e.symm ⟨x.val,x.property.1⟩
      let z := (u 0,u 1)
      have he : g z = ⟨x.val,x.property.1⟩ := by
        have hu : (![z.1,z.2] : Fin 2 → ℤ) = u := by ext i; fin_cases i <;> rfl
        unfold g
        rw [hu]
        exact e.apply_symm_apply _
      have hz' := (test z).mpr (by rw [he]; exact x.property.2)
      exact ⟨⟨z,hz'⟩, Subtype.ext (congrArg (fun z : J => z.val) he)⟩
  let d := Equiv.ofBijective F bij
  haveI := hf n hn
  letI := Fintype.ofFinite (Shell J n)
  letI := Fintype.ofEquiv _ d.symm
  rw [finsum_eq_sum_of_fintype, tsum_fintype, Finset.sum_div]
  exact (Equiv.sum_comp d (fun x => ψ (span {x.val}) / c)).symm

end ImagAttack

namespace ImagAttack

open NumberField Ideal

variable {K : Type} [Field K] [NumberField K]

theorem arithmetic_shells (hK : Module.finrank ℚ K = 2) (nr : ∀ _e : K →+* ℝ, False)
    (N f : ℕ) (hN : 1 < N) (hf : 0 < f) (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ J, ψ J = 0 ↔ ¬ (absNorm J).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = 1) :
    ∃ (k : ℕ) (J : Fin k → Ideal (𝓞 K)) (e : ∀ i, (Fin 2 → ℤ) ≃ₗ[ℤ] J i)
        (A B C : Fin k → ℤ) (w : Fin k → ℤ × ℤ → ℂ),
      (∀ i, J i ≠ ⊥ ∧ (N*f).Coprime (absNorm (J i))) ∧
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃! i, Submodule.IsPrincipal (J i * I)) ∧
      (∀ i, ∀ x y : ℤ, (absNorm (span {((e i) ![x,y]).val}) : ℤ) =
        (absNorm (J i) : ℤ)*(A i*x^2+B i*x*y+C i*y^2)) ∧
      (∀ i z, w i z = ψ (span {((e i) ![z.1,z.2]).val}) / ((Nat.card (𝓞 K)ˣ : ℂ) * ψ (J i))) ∧
      (∀ i, 0 < A i ∧ 0 < 4*A i*C i-B i^2 ∧ w i (0,0) = 0 ∧
        (∀ x y : ℤ × ℤ, w i (x + N • y) = w i x) ∧
        (∀ (u : ℤ) (z : ℤ × ℤ), w i (u • z) = ψ (span {(u : 𝓞 K)}) * w i z) ∧
        ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ ∃ e : (Fin 2 → ℤ) ≃ₗ[ℤ] J,
          ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
            (absNorm J : ℤ)*(A i*x^2+B i*x*y+C i*y^2)) ∧
      ∀ n : ℕ, n ≠ 0 →
        (∑ᶠ I ∈ {I : Ideal (𝓞 K) | absNorm I = n}, ψ I) =
        ∑ i, ∑' z : {z : ℤ × ℤ // A i*z.1^2+B i*z.1*z.2+C i*z.2^2 = (n : ℤ)}, w i z.val := by
  classical
  obtain ⟨k,J,hj,hc,hclasses⟩ := all_classes hK nr N f (by omega) hf ψ hz
  haveI := finite_units hK nr
  have finite (i : Fin k) (n : ℕ) (hn : n ≠ 0) : Finite (Shell (J i) n) := by
    haveI : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    haveI : Finite (Fibre (J i) n) := Finite.of_injective
      (fun x : Fibre (J i) n => (⟨x.val,x.property.1⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {I : Ideal (𝓞 K) // absNorm I = n} => z.val) h))
    obtain ⟨d,_⟩ := parameterize (J i) (hj i).1 n hn
    exact Finite.of_equiv _ d
  choose e A B C h using fun i => ImagBinary.binary hK nr (J i) (hj i).1
  choose w hw0 using fun i =>
    transport hK N hN ψ hz hr (J i) (hj i).1 (finite i) (e i) (A i) (B i) (C i) (h i).2.2
  have hw := fun i => (hw0 i).2
  refine ⟨k,J,e,A,B,C,w,hj,hc,fun i => (h i).2.2,fun i => (hw0 i).1,fun i => ⟨(h i).1,(h i).2.1,(hw i).1,(hw i).2.1,
    (hw i).2.2.1,J i,(hj i).1,e i,(h i).2.2⟩,?_⟩
  intro n hn
  rw [hclasses n hn]
  exact Finset.sum_congr rfl (fun i _ => (hw i).2.2.2 n hn)

theorem weighted_shells (hK : Module.finrank ℚ K = 2) (nr : ∀ _e : K →+* ℝ, False)
    (N : ℕ) (hN : 1 < N) (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ J, ψ J = 0 ↔ ¬ (absNorm J).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = 1) :
    ∃ (k : ℕ) (A B C : Fin k → ℤ) (w : Fin k → ℤ × ℤ → ℂ),
      (∀ i, 0 < A i ∧ 0 < 4*A i*C i-B i^2 ∧ w i (0,0) = 0 ∧
        (∀ x y : ℤ × ℤ, w i (x + N • y) = w i x) ∧
        (∀ (u : ℤ) (z : ℤ × ℤ), w i (u • z) = ψ (span {(u : 𝓞 K)}) * w i z) ∧
        ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ ∃ e : (Fin 2 → ℤ) ≃ₗ[ℤ] J,
          ∀ x y : ℤ, (absNorm (span {(e ![x,y]).val}) : ℤ) =
            (absNorm J : ℤ)*(A i*x^2+B i*x*y+C i*y^2)) ∧
      ∀ n : ℕ, n ≠ 0 →
        (∑ᶠ I ∈ {I : Ideal (𝓞 K) | absNorm I = n}, ψ I) =
        ∑ i, ∑' z : {z : ℤ × ℤ // A i*z.1^2+B i*z.1*z.2+C i*z.2^2 = (n : ℤ)}, w i z.val := by
  obtain ⟨k,_,_,A,B,C,w,_,_,_,_,hw,hs⟩ := arithmetic_shells hK nr N 1 hN one_pos ψ hz hr
  exact ⟨k,A,B,C,w,hw,hs⟩

end ImagAttack

namespace Attack02.Base
open Complex Filter Set HurwitzZeta
open scoped Topology Classical
noncomputable section

def right : Set ℂ := {z | 0 < z.re}

lemma right_open : IsOpen right := isOpen_lt continuous_const continuous_re

lemma right_ne {z : ℂ} (h : z ∈ right) : z ≠ 0 := by
  intro he
  subst z
  exact lt_irrefl (0 : ℝ) h

lemma right_inv {z : ℂ} (h : z ∈ right) : z⁻¹ ∈ right := by
  change 0 < (z⁻¹).re
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (right_ne h))

structure Heat (ι : Type) where
  freq : ι → ℝ
  wt : ι → ℂ
  pos : ∀ i, 0 ≤ freq i
  conv : ∀ t : ℝ, 0 < t → Summable (fun i => ‖wt i‖ * Real.exp (-freq i * t))

variable {ι κ : Type}

def Heat.eval (H : Heat ι) (z : ℂ) : ℂ :=
  ∑' i, H.wt i * exp (-↑(H.freq i) * z)

theorem Heat.holo (H : Heat ι) : DifferentiableOn ℂ H.eval right := by
  intro z hz
  have hz' : 0 < z.re := hz
  let V := {w : ℂ | z.re/2 < w.re}
  have hv : IsOpen V := isOpen_lt continuous_const continuous_re
  have hmem : z ∈ V := half_lt_self hz'
  let F := fun i (w : ℂ) => H.wt i * exp (-↑(H.freq i)*w)
  have h : DifferentiableOn ℂ H.eval V := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := F)
      (H.conv _ (half_pos hz')) (fun i => by unfold F; fun_prop) hv
    intro i w hw
    change z.re/2 < w.re at hw
    simp only [F,norm_mul,norm_exp,mul_re,neg_re,ofReal_re,neg_im,ofReal_im,neg_zero,
      zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_of_lt hw) (neg_nonpos.mpr (H.pos i)))) (norm_nonneg _)
  exact (h.differentiableAt (hv.mem_nhds hmem)).differentiableWithinAt

theorem Heat.period (H : Heat ι) (q : ℝ)
    (he : ∀ i, H.wt i ≠ 0 → ∃ k : ℤ, H.freq i * q = 2 * Real.pi * k)
    (z : ℂ) : H.eval (z+q*I) = H.eval z := by
  unfold Heat.eval
  apply tsum_congr
  intro i
  by_cases h : H.wt i = 0
  · simp [h]
  obtain ⟨k,hk⟩ := he i h
  have he' : -↑(H.freq i) * ((q : ℂ)*I) = ((-k : ℤ) : ℂ)*(2*Real.pi*I) := by
    have h' := congrArg Complex.ofReal hk
    push_cast at h' ⊢
    rw [← mul_assoc,neg_mul,h']
    ring
  rw [mul_add,exp_add,he',Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem Heat.atInfinity (H : Heat ι) (i₀ : ι) (h0 : H.freq i₀ = 0)
    (hpos : ∀ i, i ≠ i₀ → 0 < H.freq i) (u : ℝ) :
    Tendsto (fun t : ℝ => H.eval (t + u * I)) atTop (𝓝 (H.wt i₀)) := by
  let F := fun (t : ℝ) i => H.wt i * exp (-↑(H.freq i)*((t : ℂ) + u*I))
  let g := fun i => if i = i₀ then H.wt i₀ else 0
  have hg : (∑' i, g i) = H.wt i₀ := by simp [g]
  have hn (t : ℝ) (i : ι) : ‖F t i‖ = ‖H.wt i‖ * Real.exp (-H.freq i*t) := by
    simp [F,norm_mul,norm_exp]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence (f := F) (g := g) (H.conv 1 one_pos) ?_ ?_
  · intro i
    by_cases hi : i = i₀
    · subst i
      simp [F,g,h0]
    · rw [show g i = 0 from if_neg hi]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp_rw [hn]
      simpa [Function.comp_def] using (tendsto_const_nhds (x := ‖H.wt i‖)).mul
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (hpos i hi))))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht i
    rw [hn]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (H.pos i)))) (norm_nonneg _)

theorem reflect (H : Heat ι) (G : Heat κ)
    (heat : ∀ t : ℝ, 0 < t → (t : ℂ) * H.eval t = G.eval (t : ℂ)⁻¹)
    (z : ℂ) (hz : z ∈ right) : z * H.eval z = G.eval z⁻¹ := by
  have h1 : DifferentiableOn ℂ (fun w => w * H.eval w) right :=
    differentiableOn_id.mul H.holo
  have h2 : DifferentiableOn ℂ (fun w => G.eval w⁻¹) right :=
    G.holo.comp (differentiableOn_id.inv fun _ h => right_ne h) (fun _ h => right_inv h)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (1 : ℝ)) (𝓝[≠] ((1 : ℝ) : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ hx h =>
      hx (Complex.ofReal_injective h)
  have hf : ∀ᶠ (t : ℝ) in 𝓝[≠] (1 : ℝ), (t : ℂ) * H.eval t = G.eval (t : ℂ)⁻¹ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h
    exact heat t h
  exact (h1.analyticOnNhd right_open).eqOn_of_preconnected_of_frequently_eq
    (h2.analyticOnNhd right_open) (convex_halfSpace_re_gt 0).isPreconnected
    (show ((1 : ℝ) : ℂ) ∈ right by simp [right]) (ht.frequently hf.frequently) hz

theorem reciprocal (H : Heat ι) (G : Heat κ)
    (heat : ∀ t : ℝ, 0 < t → (t : ℂ) * H.eval t = G.eval (t : ℂ)⁻¹)
    (q : ℝ) (hq : 0 < q)
    (he : ∀ i, G.wt i ≠ 0 → ∃ k : ℤ, G.freq i * q = 2 * Real.pi * k)
    (t : ℝ) (ht : 0 < t) :
    H.eval (1 / ((q : ℂ)^2 * t) + I/q) / t =
      -I * q * H.eval (t + (-q⁻¹ : ℝ)*I) := by
  let z : ℂ := 1 / ((q : ℂ)^2 * t) + I/q
  let w : ℂ := t + (-q⁻¹ : ℝ)*I
  have hz : z ∈ right := by
    have hz' : z = ((1/(q^2*t) : ℝ) : ℂ) + (q⁻¹ : ℝ)*I := by
      unfold z
      push_cast
      rw [div_eq_inv_mul I]
    rw [hz']
    simp only [right,mem_setOf_eq,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    positivity
  have hw : w ∈ right := by simpa [w,right] using ht
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hr : w = -I * q * t * z := by
    unfold w z
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
    <;> ring
  have hv : w⁻¹ = z⁻¹ + q*I := by
    have hzz := right_ne hz
    have hww := right_ne hw
    have hw' : 1 - w * (q * I) = -I * q * t := by
      unfold w
      push_cast
      field_simp
      ring_nf
      simp [Complex.I_sq]
      <;> ring
    have ha : w = (1 - w*(q*I))*z := by rw [hw',hr]
    have hb : w * z⁻¹ = 1 - w*(q*I) := by rw [← div_eq_mul_inv, div_eq_iff hzz]; exact ha
    apply mul_left_cancel₀ hww
    rw [mul_inv_cancel₀ hww,mul_add,hb,sub_add_cancel]
  have ha := reflect H G heat w hw
  rw [hv,G.period q he,← reflect H G heat z hz] at ha
  apply (div_eq_iff ht').mpr
  apply mul_left_cancel₀ (right_ne hz)
  change z * H.eval z = z * (-I * q * H.eval w * t)
  rw [← ha]
  calc
    _ = (-I * q * t * z) * H.eval w := congrArg (· * H.eval w) hr
    _ = _ := by ring

theorem cos_limit (a : UnitAddCircle) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun t : ℝ => cosKernel a (t/b)) atTop (𝓝 1) := by
  obtain ⟨p,hp,h⟩ := isBigO_atTop_cosKernel_sub a
  have hh := h.trans_tendsto (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp)))
  have h' : Tendsto (cosKernel a) atTop (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using hh.add (tendsto_const_nhds (x := (1 : ℝ)))
  exact h'.comp (Tendsto.atTop_div_const hb tendsto_id)

theorem shifted (a : UnitAddCircle) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun t : ℝ => evenKernel a (b*(1/t)) / Real.sqrt t)
      atTop (𝓝 (1 / Real.sqrt b)) := by
  have h : Tendsto (fun t : ℝ => cosKernel a (t/b) / Real.sqrt b)
      atTop (𝓝 (1 / Real.sqrt b)) := (cos_limit a b hb).div_const _
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hs := (Real.sqrt_pos.mpr ht).ne'
  have hs' := (Real.sqrt_pos.mpr hb).ne'
  rw [evenKernel_functional_equation, mul_one_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hb.le, one_div, inv_div, one_div, inv_div]
  field_simp

theorem cells {R : Type} [Fintype R] (k : ℕ) (hk : 0 < k) (D : ℝ) (hD : 0 < D)
    (u v : R → Fin k → UnitAddCircle) (E : R → ℂ) :
    Tendsto (fun t : ℝ =>
      (∑ r, ∑ j, E r * ↑(evenKernel (u r j) (k*(1/t)) *
        evenKernel (v r j) ((k*D)*(1/t)))) / t) atTop
        (𝓝 ((∑ r, E r) / Real.sqrt D)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let f := fun r j (t : ℝ) =>
    E r * ↑(evenKernel (u r j) (k*(1/t)) * evenKernel (v r j) ((k*D)*(1/t))) / (t : ℂ)
  have hf (r : R) (j : Fin k) :
      Tendsto (f r j) atTop (𝓝 (E r / (k * (Real.sqrt D : ℂ)))) := by
    have hh := (shifted (u r j) k hk').mul (shifted (v r j) (k*D) (mul_pos hk' hD))
    have hlim : 1 / Real.sqrt (k : ℝ) * (1 / Real.sqrt ((k:ℝ)*D)) =
        1 / ((k:ℝ)*Real.sqrt D) := by
      rw [Real.sqrt_mul hk'.le,div_mul_div_comm,one_mul,← mul_assoc,Real.mul_self_sqrt hk'.le]
    rw [hlim] at hh
    have h' := (continuous_ofReal.tendsto _ |>.comp hh).const_mul (E r)
    simp only [ofReal_div,ofReal_one,ofReal_mul,ofReal_natCast,mul_one_div] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold f
    simp only [Function.comp_apply,div_mul_div_comm,Real.mul_self_sqrt ht.le,ofReal_div,mul_one_div]
    simp only [mul_div_assoc]
  have hh := tendsto_finsetSum Finset.univ fun r _ =>
    tendsto_finsetSum Finset.univ fun j _ => hf r j
  have hkn : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hc (r : R) : (∑ _j : Fin k, E r / (k * (Real.sqrt D : ℂ))) =
      E r / Real.sqrt D := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp only [hc,f,← Finset.sum_div] at hh
  exact hh

theorem scalar {R : Type} [Fintype R] (H : Heat ι) (G : Heat κ)
    (i₀ : ι) (h0 : H.freq i₀ = 0) (hw : H.wt i₀ = 1)
    (hpos : ∀ i, i ≠ i₀ → 0 < H.freq i)
    (heat : ∀ t : ℝ, 0 < t → (t : ℂ) * H.eval t = G.eval (t : ℂ)⁻¹)
    (q : ℝ) (hq : 0 < q)
    (he : ∀ i, G.wt i ≠ 0 → ∃ l : ℤ, G.freq i * q = 2 * Real.pi * l)
    (k : ℕ) (hk : 0 < k) (D : ℝ) (hD : 0 < D)
    (u v : R → Fin k → UnitAddCircle) (E : R → ℂ)
    (hcell : ∀ t : ℝ, 0 < t → H.eval (1 / ((q : ℂ)^2 * t) + I/q) =
      ∑ r, ∑ j, E r * ↑(evenKernel (u r j) (k*(1/t)) *
        evenKernel (v r j) ((k*D)*(1/t)))) :
    (∑ r, E r) = -I * q * Real.sqrt D := by
  have h₁ := cells k hk D hD u v E
  have h₂ := (H.atInfinity i₀ h0 hpos (-q⁻¹)).const_mul (-I * q)
  rw [hw,mul_one] at h₂
  apply (div_eq_iff (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne')).mp
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← hcell t ht,reciprocal H G heat q hq he t ht]

end
end Attack02.Base
namespace Attack02.Unweighted
open Filter Set Asymptotics HurwitzZeta MeasureTheory Function
open scoped Classical Topology
noncomputable section
structure Spectrum where
  c : ℝ
  pos : 0 < c
structure Cell where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  x : UnitAddCircle
  y : UnitAddCircle
  w : ℂ

namespace Cell
def primal (B : Cell) (t : ℝ) : ℂ :=
  B.w * ↑(evenKernel B.x (B.a*t) * evenKernel B.y (B.b*t))
def dual (B : Cell) (t : ℝ) : ℂ :=
  B.w * ↑((cosKernel B.x (t/B.a) / Real.sqrt B.a) *
    (cosKernel B.y (t/B.b) / Real.sqrt B.b))

lemma one_axis (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (x : UnitAddCircle) :
    evenKernel x (a*(1/t)) = Real.sqrt t / Real.sqrt a * cosKernel x (t/a) := by
  rw [evenKernel_functional_equation, mul_one_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_div ha.le, one_div, inv_div, one_div, inv_div]

lemma transform (B : Cell) (t : ℝ) (ht : 0 < t) :
    B.primal (1/t) = (t : ℂ) * B.dual t := by
  unfold primal dual
  rw [one_axis _ _ B.ha ht, one_axis _ _ B.hb ht]
  have h (x y a b : ℝ) : Real.sqrt t / a * x * (Real.sqrt t / b * y) =
      t * (x / a * (y / b)) := by
    calc
      _ = Real.sqrt t ^ 2 * (x / a * (y / b)) := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]
  rw [h, Complex.ofReal_mul]
  ring
end Cell
namespace Cell

def q (B : Cell) (u v : ℝ) (z : ℤ × ℤ) :=
  Real.pi * ((z.1 : ℝ)+u)^2 * B.a + Real.pi * ((z.2 : ℝ)+v)^2 * B.b

def qDual (B : Cell) (z : ℤ × ℤ) :=
  Real.pi * (z.1:ℝ)^2 / B.a + Real.pi * (z.2:ℝ)^2 / B.b

def phase (u : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * u * n)

def wt (B : Cell) (u v : ℝ) (z : ℤ × ℤ) : ℂ :=
  B.w * ((phase u z.1 / Real.sqrt B.a) * (phase v z.2 / Real.sqrt B.b))

private lemma paired (w : ℂ) {g h : ℤ → ℂ} {a b : ℂ} (hg : HasSum g a) (hh : HasSum h b) :
    HasSum (fun z : ℤ × ℤ => w * (g z.1 * h z.2)) (w * (a*b)) :=
  (hg.mul hh (summable_mul_of_summable_norm hg.summable.norm hh.summable.norm)).mul_left w

private lemma ev_axis (u t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => (Real.exp (-Real.pi * ((n:ℝ)+u)^2 * t):ℂ))
      (evenKernel u t:ℂ) := Complex.hasSum_ofReal.mpr (hasSum_int_evenKernel u ht)

private lemma co_axis (u t a : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => phase u n * (Real.exp (-Real.pi * (n:ℝ)^2 * t):ℂ) / a)
      ((cosKernel u t / a : ℝ):ℂ) := by
  rw [Complex.ofReal_div]
  exact (hasSum_int_cosKernel u ht).div_const (a:ℂ)

set_option maxHeartbeats 400000 in
theorem primal_sum (B : Cell) (u v : ℝ) (hu : (u : UnitAddCircle) = B.x)
    (hv : (v : UnitAddCircle) = B.y) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => B.w * (Real.exp (-B.q u v z * t) : ℂ))
      (B.primal t) := by
  have h := paired B.w (ev_axis u _ (mul_pos B.ha ht)) (ev_axis v _ (mul_pos B.hb ht))
  rw [hu,hv] at h
  unfold primal
  rw [Complex.ofReal_mul]
  refine h.congr_fun ?_
  intro z
  have he : -B.q u v z * t =
      -Real.pi * ((z.1:ℝ)+u)^2 * (B.a*t) + -Real.pi * ((z.2:ℝ)+v)^2 * (B.b*t) := by
    unfold q
    ring
  rw [he,Real.exp_add,Complex.ofReal_mul]

set_option maxHeartbeats 400000 in
theorem dual_sum (B : Cell) (u v : ℝ) (hu : (u : UnitAddCircle) = B.x)
    (hv : (v : UnitAddCircle) = B.y) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => B.wt u v z * (Real.exp (-B.qDual z * t) : ℂ))
      (B.dual t) := by
  have h := paired B.w (co_axis u _ (Real.sqrt B.a) (div_pos ht B.ha))
    (co_axis v _ (Real.sqrt B.b) (div_pos ht B.hb))
  rw [hu,hv] at h
  unfold dual
  rw [Complex.ofReal_mul]
  refine h.congr_fun ?_
  intro z
  have he : -B.qDual z * t =
      -Real.pi * (z.1:ℝ)^2 * (t / B.a) + -Real.pi * (z.2:ℝ)^2 * (t / B.b) := by
    unfold qDual
    ring
  rw [he,Real.exp_add,Complex.ofReal_mul]
  unfold wt
  ring


end Cell
structure Binary where
  A : ℤ
  B : ℤ
  C : ℤ
  M : ℕ
  w : ℤ × ℤ → ℂ
  hA : 0 < A
  hD : 0 < 4*A*C-B^2
  hM : 0 < M
  per : ∀ x y : ℤ × ℤ, w (x+M • y) = w x

namespace Binary
variable (P : Binary)
def Q (z : ℤ × ℤ) := P.A*z.1^2 + P.B*z.1*z.2 + P.C*z.2^2
def D : ℤ := 4*P.A*P.C-P.B^2
def L : ℕ := 2 * P.A.toNat * P.M
lemma L_pos : 0 < P.L := by
  have h := P.hA
  have hm := P.hM
  unfold L
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hm
lemma L_cast : (P.L : ℤ) = 2 * P.A * P.M := by
  simp [L, Int.toNat_of_nonneg P.hA.le]

lemma complete (z : ℤ × ℤ) :
    4*P.A*P.Q z = (2*P.A*z.1+P.B*z.2)^2 + P.D*z.2^2 := by
  unfold Q D
  ring

lemma pos {z : ℤ × ℤ} (h : z ≠ (0,0)) : 0 < P.Q z := by
  have hA := P.hA
  have hD : 0 < P.D := P.hD
  apply pos_of_mul_pos_right _ (show 0 ≤ 4 * P.A by positivity)
  rw [complete]
  by_cases h2 : z.2 = 0
  · have h1 : z.1 ≠ 0 := fun hz => h (Prod.ext hz h2)
    simp only [h2, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (mul_ne_zero (by positivity) h1)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD (sq_pos_of_ne_zero h2))

abbrev Residue := Fin P.M × Fin P.L
def point (i : P.Residue) : ℤ × ℤ := (i.1.val,i.2.val)
def lift (i : P.Residue) (u : ℤ × ℤ) : ℤ × ℤ :=
  ((i.1.val : ℤ) + P.M * (u.1-P.B*u.2), (i.2.val : ℤ) + P.L*u.2)

lemma weight (i : P.Residue) (u : ℤ × ℤ) :
    P.w (P.lift i u) = P.w (P.point i) := by
  rw [← P.per (P.point i) (u.1-P.B*u.2,2*P.A*u.2)]
  congr 1
  ext <;> simp [lift,point,nsmul_eq_mul,P.L_cast] <;> ring

private lemma residue {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ∃ (i : Fin m) (k : ℤ), (i.val:ℤ) + m*k = x := by
  have hp : (0:ℤ) < m := by omega
  have h := Int.emod_nonneg x hp.ne'
  have h' := Int.emod_lt_of_pos x hp
  refine ⟨⟨(x % m).toNat,by omega⟩,x/m,?_⟩
  simp only [Int.toNat_of_nonneg h, Int.emod_add_mul_ediv]

private lemma unique {m : ℕ} {i j : Fin m} {a b : ℤ}
    (h : (i.val:ℤ) + m*a = (j.val:ℤ) + m*b) : i = j ∧ a = b := by
  have hp : (0:ℤ) < m := by omega
  have h' := congrArg (· % (m:ℤ)) h
  simp only [Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ i.val) (by omega : (i.val:ℤ) < m),
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ j.val) (by omega : (j.val:ℤ) < m)] at h'
  obtain rfl : i = j := Fin.ext (by omega)
  exact ⟨rfl, mul_left_cancel₀ hp.ne' (add_left_cancel h)⟩

def decomp : P.Residue × (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  Equiv.ofBijective (fun z => P.lift z.1 z.2) (by
    constructor
    · rintro ⟨⟨i,j⟩,x,y⟩ ⟨⟨i',j'⟩,x',y'⟩ h
      change P.lift (i,j) (x,y) = P.lift (i',j') (x',y') at h
      unfold lift at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := unique h.2
      obtain ⟨rfl,hx⟩ := unique h.1
      rw [sub_left_inj.mp hx]
    · rintro ⟨x,y⟩
      obtain ⟨i,a,ha⟩ := residue P.hM x
      obtain ⟨j,b,hb⟩ := residue P.L_pos y
      refine ⟨((i,j),a+P.B*b,b),?_⟩
      simp only [lift, add_sub_cancel_right, ha, hb])

def u (i : P.Residue) : ℝ :=
  (2*(P.A:ℝ)*i.1.val + P.B*i.2.val)/(P.L:ℝ)
def v (i : P.Residue) : ℝ := (i.2.val:ℝ)/P.L

lemma diagonal (i : P.Residue) (z : ℤ × ℤ) :
    (P.Q (P.lift i z):ℝ) = P.A * (P.M:ℝ)^2 * ((z.1:ℝ)+P.u i)^2 +
      P.A * (P.M:ℝ)^2 * P.D * ((z.2:ℝ)+P.v i)^2 := by
  have hA : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hM : (0:ℝ) < P.M := by exact_mod_cast P.hM
  have hl : (P.L:ℝ) = 2 * P.A * P.M := by exact_mod_cast P.L_cast
  unfold Q lift u v D
  push_cast
  rw [hl]
  field_simp
  ring

end Binary
namespace Binary
variable (P : Binary)

noncomputable def cell (A : Spectrum) (i : P.Residue) : Cell where
  a := A.c * P.A * (P.M:ℝ)^2 / Real.pi
  b := A.c * P.A * (P.M:ℝ)^2 * P.D / Real.pi
  ha := by
    have hc := A.pos
    have ha := P.hA
    have hm := P.hM
    positivity
  hb := by
    have hc := A.pos
    have ha := P.hA
    have hm := P.hM
    have : 0 < P.D := P.hD
    positivity
  x := P.u i
  y := P.v i
  w := P.w (P.point i)

lemma frequency (A : Spectrum) (i : P.Residue) (z : ℤ × ℤ) :
    (P.cell A i).q (P.u i) (P.v i) z = A.c * P.Q (P.lift i z) := by
  rw [P.diagonal]
  simp only [cell, Cell.q]
  have hπ := Real.pi_ne_zero
  field_simp <;> ring

lemma heat (A : Spectrum) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : ℤ × ℤ => P.w z * (Real.exp (-(A.c * P.Q z) * t) : ℂ))
      (∑ i, (P.cell A i).primal t) := by
  let f (z : ℤ × ℤ) := P.w z * (Real.exp (-(A.c * P.Q z) * t) : ℂ)
  have h (i : P.Residue) :
      HasSum (fun z => f (P.lift i z)) ((P.cell A i).primal t) := by
    refine ((P.cell A i).primal_sum (P.u i) (P.v i) rfl rfl t ht).congr_fun ?_
    intro z
    unfold f
    rw [P.weight, P.frequency]
    rfl
  have hs : Summable (fun z : P.Residue × (ℤ × ℤ) => f (P.lift z.1 z.2)) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (h i).summable.norm, (hasSum_fintype _).summable⟩
  apply P.decomp.hasSum_iff.mp
  have hu := hs.hasSum.prod_fiberwise h
  rw [← hu.unique (hasSum_fintype _)]
  exact hs.hasSum

def dualQ (A : Spectrum) (z : ℤ × ℤ) : ℝ :=
  Real.pi * (z.1:ℝ)^2 / (A.c * P.A * (P.M:ℝ)^2 / Real.pi) +
  Real.pi * (z.2:ℝ)^2 / (A.c * P.A * (P.M:ℝ)^2 * P.D / Real.pi)

def weightSum (A : Spectrum) (z : ℤ × ℤ) : ℂ :=
  ∑ i, (P.cell A i).wt (P.u i) (P.v i) z

lemma dual_total (A : Spectrum) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z => P.weightSum A z * (Real.exp (-P.dualQ A z * t) : ℂ))
      (∑ i, (P.cell A i).dual t) := by
  have h := hasSum_sum (s := Finset.univ)
    (fun i _ => (P.cell A i).dual_sum (P.u i) (P.v i) rfl rfl t ht)
  refine h.congr_fun ?_
  intro z
  rw [weightSum, Finset.sum_mul]
  rfl



def shift (h : ℤ × ℤ) (i : P.Residue) :=
  (P.decomp.symm (P.point i + h)).1

lemma shift_rep (h : ℤ × ℤ) (i : P.Residue) :
    ∃ z, P.lift (P.shift h i) z = P.point i + h :=
  ⟨(P.decomp.symm (P.point i + h)).2, P.decomp.apply_symm_apply _⟩

lemma shift_neg (h : ℤ × ℤ) (i : P.Residue) :
    P.shift (-h) (P.shift h i) = i := by
  obtain ⟨z,hz⟩ := P.shift_rep h i
  have hw : P.point (P.shift h i) + -h = P.lift i (-z) := by
    have hx := congrArg Prod.fst hz
    have hy := congrArg Prod.snd hz
    simp only [lift, point, Prod.fst_add, Prod.snd_add] at hx hy
    ext <;> simp only [point,lift,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
    · linear_combination hx
    · linear_combination hy
  unfold shift at *
  rw [hw]
  exact congrArg Prod.fst (P.decomp.symm_apply_apply (i,-z))

def translate (h : ℤ × ℤ) : Equiv.Perm P.Residue :=
  ⟨P.shift h,P.shift (-h),P.shift_neg h,by
    intro i
    simpa only [neg_neg] using P.shift_neg (-h) i⟩

def coord (h z : ℤ × ℤ) : ℝ :=
  ((2*(P.A:ℝ)*h.1 + P.B*h.2) * z.1 + (h.2:ℝ) * z.2) / P.L

def e (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma e_eq (x : ℝ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [mul_left_inj' (by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)]
  norm_cast

lemma coord_add (x y z : ℤ × ℤ) :
    P.coord (x+y) z = P.coord x z + P.coord y z := by
  simp [coord]
  ring

lemma coord_lift (i : P.Residue) (u z : ℤ × ℤ) :
    P.coord (P.lift i u) z = P.coord (P.point i) z +
      (↑(u.1*z.1+u.2*z.2) : ℝ) := by
  have hA : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hM : (0:ℝ) < P.M := by exact_mod_cast P.hM
  have hl : (P.L:ℝ) = 2 * P.A * P.M := by exact_mod_cast P.L_cast
  unfold coord lift point
  push_cast
  rw [hl]
  field_simp
  ring

lemma phase_eq (i : P.Residue) (z : ℤ × ℤ) :
    Cell.phase (P.u i) z.1 * Cell.phase (P.v i) z.2 = e (P.coord (P.point i) z) := by
  rw [Cell.phase,Cell.phase,← Complex.exp_add,e]
  congr 1
  unfold coord point u v
  push_cast
  ring

lemma wt_eq (A : Spectrum) (i : P.Residue) (z : ℤ × ℤ) :
    (P.cell A i).wt (P.u i) (P.v i) z =
    P.w (P.point i) * e (P.coord (P.point i) z) /
      (Real.sqrt (A.c * P.A * (P.M:ℝ)^2 / Real.pi) *
        (Real.sqrt (A.c * P.A * (P.M:ℝ)^2 * P.D / Real.pi):ℂ)) := by
  rw [← P.phase_eq]
  simp only [Cell.wt,cell]
  ring

theorem resonance (A : Spectrum) (z : ℤ × ℤ) (hz : P.weightSum A z ≠ 0)
    (h : ℤ × ℤ) (hw : ∀ x, P.w (x+h) = P.w x) :
    ∃ n : ℤ, P.coord h z = n := by
  have hu : P.weightSum A z = e (P.coord h z) * P.weightSum A z := by
    unfold weightSum
    rw [Finset.mul_sum]
    refine Eq.trans (Equiv.sum_comp (P.translate h) (fun i => (P.cell A i).wt (P.u i) (P.v i) z)).symm ?_
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨u,hr⟩ := P.shift_rep h i
    have hw' : P.w (P.point (P.shift h i)) = P.w (P.point i) := by
      rw [← P.weight _ u, hr, hw]
    have he : e (P.coord (P.point (P.shift h i)) z) =
        e (P.coord (P.point i) z) * e (P.coord h z) := by
      have ht := P.coord_lift (P.shift h i) u z
      rw [hr, P.coord_add] at ht
      have he' := congrArg e ht
      rw [e_add,e_add,(e_eq _).mpr ⟨_,rfl⟩,mul_one] at he'
      exact he'.symm
    rw [wt_eq,wt_eq]
    change P.w (P.point (P.shift h i)) * e (P.coord (P.point (P.shift h i)) z) / _ = _
    rw [hw',he]
    ring
  exact (e_eq _).mp (mul_right_cancel₀ hz (hu.symm.trans (one_mul _).symm))

open Attack02.Base

def unitForm : Binary where
  A := P.A
  B := P.B
  C := P.C
  M := 1
  w _ := 1
  hA := P.hA
  hD := P.hD
  hM := one_pos
  per _ _ := rfl

def scale : Spectrum where
  c := 2 * Real.pi
  pos := by positivity

def source : Heat (ℤ × ℤ) where
  freq z := scale.c * P.Q z
  wt _ := 1
  pos z := by
    rcases eq_or_ne z (0,0) with rfl|hne
    · simp [Q]
    · exact mul_nonneg scale.pos.le (by exact_mod_cast (P.pos hne).le)
  conv t ht := by
    have hh := (P.unitForm.heat scale t ht).summable.norm
    simpa only [unitForm,Q,norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using hh

def target : Heat (ℤ × ℤ) where
  freq := P.unitForm.dualQ scale
  wt := P.unitForm.weightSum scale
  pos z := by
    have ha : (0 : ℝ) < P.A := by exact_mod_cast P.hA
    have hd : (0 : ℝ) < P.D := by exact_mod_cast (show 0 < P.D from P.hD)
    simp only [dualQ,show P.unitForm.A = P.A from rfl,show P.unitForm.D = P.D from rfl,
      show P.unitForm.M = 1 from rfl,Nat.cast_one]
    have hc := scale.pos
    positivity
  conv t ht := by
    have hh := (P.unitForm.dual_total scale t ht).summable.norm
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp] using hh

lemma eval_real (H : Heat (ℤ × ℤ)) (t : ℝ) :
    H.eval t = ∑' z, H.wt z * (Real.exp (-H.freq z*t) : ℂ) := by
  simp only [Heat.eval,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

lemma realReflection (t : ℝ) (ht : 0 < t) :
    (t : ℂ) * P.source.eval t = P.target.eval (t : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv,eval_real,eval_real]
  change (t : ℂ) * (∑' z, P.unitForm.w z *
      (Real.exp (-(scale.c * P.unitForm.Q z) * t) : ℂ)) =
    ∑' z, P.unitForm.weightSum scale z *
      (Real.exp (-P.unitForm.dualQ scale z * t⁻¹) : ℂ)
  rw [(P.unitForm.heat scale t ht).tsum_eq,
    (P.unitForm.dual_total scale _ (inv_pos.mpr ht)).tsum_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := (P.unitForm.cell scale i).transform _ (inv_pos.mpr ht)
  rw [one_div,inv_inv,Complex.ofReal_inv] at h
  rw [h,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_mul]

lemma dual_period (q : ℕ) (hq : P.D ∣ (q : ℤ)) (z : ℤ × ℤ)
    (h : P.target.wt z ≠ 0) :
    ∃ k : ℤ, P.target.freq z * q = 2 * Real.pi * k := by
  obtain ⟨n,hn⟩ := P.unitForm.resonance scale z h (0,1) (fun _ => rfl)
  have ha : (0 : ℝ) < P.A := by exact_mod_cast P.hA
  have hd : (0 : ℝ) < P.D := by exact_mod_cast (show 0 < P.D from P.hD)
  have hl : (P.unitForm.L : ℝ) = 2 * P.A := by
    exact_mod_cast (show (P.unitForm.L : ℤ) = 2 * P.A by rw [L_cast]; simp [unitForm])
  simp only [coord,hl,show P.unitForm.A = P.A from rfl,show P.unitForm.B = P.B from rfl,Int.cast_zero,Int.cast_one,mul_zero,zero_add,
    mul_one,one_mul] at hn
  have hv : (z.2:ℝ) = n*(2*(P.A:ℝ)) - P.B*z.1 := by
    have ht := (div_eq_iff (by positivity : 2*(P.A:ℝ) ≠ 0)).mp hn
    linarith
  obtain ⟨b,hb⟩ := hq
  refine ⟨b * (P.C*z.1^2 - P.B*z.1*n + P.A*n^2), ?_⟩
  have hq' : (q:ℝ) = P.D * (b:ℝ) := by exact_mod_cast hb
  have hπ := Real.pi_ne_zero
  change P.unitForm.dualQ scale z * q = _
  simp only [dualQ,show P.unitForm.A = P.A from rfl,show P.unitForm.D = P.D from rfl,
    show P.unitForm.M = 1 from rfl,Nat.cast_one,scale,hv,hq']
  push_cast
  field_simp
  unfold D
  push_cast
  ring

variable (q : ℕ) [NeZero q]

def phased : Binary where
  A := P.A
  B := P.B
  C := P.C
  M := q
  w z := ZMod.stdAddChar (-(P.Q z : ZMod q))
  hA := P.hA
  hD := P.hD
  hM := NeZero.pos q
  per x y := by
    have hq : (↑(P.Q (x + q • y)) : ZMod q) = (P.Q x : ZMod q) := by
      simp [Q,Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul]
    rw [hq]

def k := 2 * P.A.toNat
lemma hk : 0 < P.k := Nat.mul_pos (by decide) (by have := P.hA; omega)
lemma kCast : (P.k : ℝ) = 2 * P.A := by
  have h : (P.A.toNat : ℝ) = (P.A : ℝ) := by exact_mod_cast Int.toNat_of_nonneg P.hA.le
  simp [k,h]

def block : (Fin q × Fin q) × Fin P.k ≃ (P.phased q).Residue :=
  (Equiv.prodAssoc (Fin q) (Fin q) (Fin P.k)).trans
    ((Equiv.refl (Fin q)).prodCongr ((Equiv.prodComm (Fin q) (Fin P.k)).trans finProdFinEquiv))

def U (r : Fin q × Fin q) (j : Fin P.k) : UnitAddCircle :=
  (P.phased q).u (P.block q (r,j))

def V (r : Fin q × Fin q) (j : Fin P.k) : UnitAddCircle :=
  (P.phased q).v (P.block q (r,j))

def E (r : Fin q × Fin q) : ℂ :=
  ZMod.stdAddChar (-(P.Q (r.1.val,r.2.val) : ZMod q))

lemma phase_block (r : Fin q × Fin q) (j : Fin P.k) :
    (P.phased q).w ((P.phased q).point (P.block q (r,j))) = P.E q r := by
  change ZMod.stdAddChar (-(P.Q (r.1.val,((r.2.val + q*j.val : ℕ) : ℤ)) : ZMod q)) = _
  simp [E,Q]

lemma phase_eval (t : ℝ) (ht : 0 < t) :
    P.source.eval (1 / ((q : ℂ)^2 * t) + Complex.I/q) =
      ∑ r, ∑ j, P.E q r * ↑(evenKernel (P.U q r j) (P.k*(1/t)) *
        evenKernel (P.V q r j) ((P.k*(P.D : ℝ))*(1/t))) := by
  let s := 1 / ((q : ℝ)^2 * t)
  have hp := NeZero.pos q
  have hs : 0 < s := by unfold s; positivity
  have hh := ((P.phased q).heat scale s hs).tsum_eq
  have he (z : ℤ × ℤ) : P.source.wt z *
      Complex.exp (-↑(P.source.freq z) * (1/((q : ℂ)^2*t) + Complex.I/q)) =
      (P.phased q).w z * (Real.exp (-(scale.c * (P.phased q).Q z) * s) : ℂ) := by
    change 1 * Complex.exp (-↑(scale.c * (P.Q z : ℝ)) * _) =
      ZMod.stdAddChar (-(P.Q z : ZMod q)) * (Real.exp (-(scale.c * P.Q z) * s) : ℂ)
    rw [one_mul, ← Int.cast_neg, ZMod.stdAddChar_coe,Complex.ofReal_exp,← Complex.exp_add]
    unfold s
    push_cast
    congr 1
    unfold scale
    push_cast
    ring
  unfold Heat.eval
  simp_rw [he]
  rw [hh,← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (P.block q) _ _ ?_
  rintro ⟨r,j⟩
  have ha : (P.phased q).A = P.A := rfl
  have hd : (P.phased q).D = P.D := rfl
  have hm : (P.phased q).M = q := rfl
  have hb : ((P.phased q).cell scale (P.block q (r,j))).a * s = P.k*(1/t) := by
    simp only [cell,scale,ha,hm,s,kCast]
    have hπ := Real.pi_ne_zero
    field_simp
  have hc : ((P.phased q).cell scale (P.block q (r,j))).b * s = (P.k*(P.D:ℝ))*(1/t) := by
    simp only [cell,scale,ha,hm,hd,s,kCast]
    have hπ := Real.pi_ne_zero
    field_simp
  unfold Cell.primal
  rw [hb,hc,Complex.ofReal_mul,Complex.ofReal_mul]
  exact congrArg (fun (w : ℂ) => w * ((evenKernel (P.U q r j) (P.k*(1/t)) *
    evenKernel (P.V q r j) ((P.k*(P.D : ℝ))*(1/t))) : ℂ)) (P.phase_block q r j).symm

lemma scalar_Fin (hq : P.D ∣ (q : ℤ)) :
    (∑ r, P.E q r) = -Complex.I * q * Real.sqrt (P.D : ℝ) := by
  have h0 : P.source.freq (0,0) = 0 := by simp [source,Q]
  have hpos : ∀ z, z ≠ (0,0) → 0 < P.source.freq z := by
    intro z hz
    exact mul_pos scale.pos (Int.cast_pos.mpr (P.pos hz))
  have hD : (0 : ℝ) < P.D := by exact_mod_cast (show 0 < P.D from P.hD)
  simpa only [Complex.ofReal_natCast] using
    scalar P.source P.target (0,0) h0 rfl hpos P.realReflection (q:ℝ)
      (Nat.cast_pos.mpr (NeZero.pos q)) (P.dual_period q hq) P.k P.hk (P.D : ℝ)
      hD (P.U q) (P.V q) (P.E q) (by
        intro t ht
        simpa only [Complex.ofReal_natCast] using P.phase_eval q t ht)

def residueEquiv : Fin q ≃ ZMod q where
  toFun i := i.val
  invFun z := ⟨z.val,ZMod.val_lt z⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

theorem unweighted (A B C : ℤ) (hA : 0 < A) (hD : 0 < 4*A*C-B^2)
    (hq : 4*A*C-B^2 ∣ (q : ℤ)) :
    (∑ x : ZMod q × ZMod q,
      ZMod.stdAddChar (-(A*x.1^2+B*x.1*x.2+C*x.2^2 : ZMod q))) =
      -Complex.I * q * Real.sqrt ((4*A*C-B^2 : ℤ) : ℝ) := by
  let B₀ : Binary := ⟨A,B,C,1,fun _ => 1,hA,hD,one_pos,fun _ _ => rfl⟩
  refine Eq.trans ?_ (B₀.scalar_Fin q hq)
  symm
  refine Fintype.sum_equiv ((residueEquiv q).prodCongr (residueEquiv q)) _ _ ?_
  intro r
  simp [E,Q,B₀,residueEquiv]

end Binary
end
end Attack02.Unweighted

namespace IdealPoisson
open NumberField Ideal
open scoped Classical

theorem gauss : QuadraticGauss := by
  intro a b c ha hd f _ hdiv n u hn hu
  let Q := ThetaBinary.Q (a:ZMod f) b c
  let D := 4*a*c-b^2
  have h : (∑ x, ZMod.stdAddChar (-Q x)) =
      -Complex.I * f * (Real.sqrt (D:ℝ):ℂ) :=
    Attack02.Unweighted.Binary.unweighted f a b c ha hd hdiv
  have hs : (∑ x, ZMod.stdAddChar (-Q x))^2 = (↑(-D):ℂ) * (f:ℂ)^2 := by
    rw [h,mul_pow,mul_pow,neg_sq,Complex.I_sq,← Complex.ofReal_pow,
      Real.sq_sqrt (show (0:ℝ) ≤ D by exact_mod_cast hd.le)]
    push_cast
    ring
  have hh := Jacobi.transport (fun x => -Q x) (-D) (neg_dvd.mpr hdiv) hs n u hn hu
  simp only [mul_neg] at hh
  exact hh.trans h

variable {K : Type} [Field K] [NumberField K]

end IdealPoisson
end

namespace ThetaGrowth
open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology Filter

noncomputable def tail (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * f x

noncomputable def mass (f : ℝ → ℂ) : ℝ :=
  ∫ x in Ioi (1 : ℝ), x ^ (2 : ℝ) * ‖f x‖

def Moment (f : ℝ → ℂ) : Prop :=
  IntegrableOn (fun x : ℝ => x ^ (2 : ℝ) * ‖f x‖) (Ioi 1)

theorem moment_of_decay (f : ℝ → ℂ) (hf : ContinuousOn f (Ioi 1))
    (D b : ℝ) (hb : 0 < b) (hd : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ D * Real.exp (-(b*x))) :
    Moment f := by
  have hi : IntegrableOn (fun x : ℝ => x ^ ((3 : ℝ) - 1) * Real.exp (-(b*x))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3) hb]
      exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hb) _)
        (Real.Gamma_pos_of_pos (by norm_num))).ne')
  rw [show (3 : ℝ) - 1 = 2 by norm_num] at hi
  have hc : ContinuousOn (fun x : ℝ => x ^ (2 : ℝ) * ‖f x‖) (Ioi 1) :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))).mul hf.norm
  refine Integrable.mono' ((hi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul D)
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx' : 0 < x := zero_lt_one.trans hx
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ x ^ (2 : ℝ) * ‖f x‖), mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hd x hx) (by positivity)

theorem tail_le (f : ℝ → ℂ) (hf : Moment f) (s : ℂ) (hs : s.re ≤ 3) :
    ‖tail f s‖ ≤ mass f := by
  apply norm_integral_le_of_norm_le hf
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx' : 1 < x := hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), sub_re, one_re]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx'.le
    (by linarith : s.re - 1 ≤ 2)) (norm_nonneg _)

def strip : Set ℂ := re ⁻¹' Icc (-2 : ℝ) 3

theorem lower (z : ℂ) (hz : z ∈ strip) : 1 ≤ ‖z + 4‖ := by
  have h : -2 ≤ z.re := hz.1
  refine le_trans ?_ (re_le_norm (z + 4))
  simp only [add_re, re_ofNat]
  linarith

private noncomputable def test (W : ℂ → ℂ) (k : ℕ) (v : ℝ) (z : ℂ) :=
  W z / (z + 4) ^ k * exp (-(v : ℂ) * I * z)

private theorem test_norm (W : ℂ → ℂ) (k : ℕ) (v : ℝ) (z : ℂ) :
    ‖test W k v z‖ = ‖W z‖ / ‖z + 4‖ ^ k * Real.exp (v * z.im) := by
  unfold test
  rw [norm_mul, norm_div, norm_pow, norm_exp]
  simp [mul_re, mul_im]

def Edge (W : ℂ → ℂ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ z : ℂ, z.re = -2 ∨ z.re = 3 →
    ‖W z‖ ≤ C * ‖z + 4‖ ^ k * Real.exp (-(Real.pi / 2) * |z.im|)

private theorem pl (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (k : ℕ) (C M : ℝ) (hc : 0 ≤ C) (hm : ∀ z ∈ strip, ‖W z‖ ≤ M)
    (he : Edge W k C) (v : ℝ) (hv : |v| ≤ Real.pi / 2) (z : ℂ) (hz : z ∈ strip) :
    ‖test W k v z‖ ≤ C := by
  have hd : DiffContOnCl ℂ (test W k v) (re ⁻¹' Ioo (-2 : ℝ) 3) := by
    apply DifferentiableOn.diffContOnCl
    have sub : closure (re ⁻¹' Ioo (-2 : ℝ) 3) ⊆ strip :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
    intro w h
    have hn : w + 4 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (lower w (sub h)))
    unfold test
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · exact (hw w).div (by fun_prop) (pow_ne_zero _ hn)
    · fun_prop
  have hwt (w : ℂ) : v * w.im ≤ Real.pi / 2 * |w.im| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _))
  have hed (w : ℂ) (h : w.re = -2 ∨ w.re = 3) : ‖test W k v w‖ ≤ C := by
    have hs : w ∈ strip := by
      change -2 ≤ w.re ∧ w.re ≤ 3
      rcases h with h | h <;> constructor <;> linarith
    have hp : 0 < ‖w + 4‖ ^ k := pow_pos (zero_lt_one.trans_le (lower w hs)) _
    rw [test_norm]
    have hq : ‖W w‖ / ‖w + 4‖ ^ k ≤ C * Real.exp (-(Real.pi / 2) * |w.im|) := by
      rw [div_le_iff₀ hp, mul_right_comm]
      exact he w h
    refine (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (by linarith [hwt w]))
  refine PhragmenLindelof.vertical_strip hd ?_ (fun w h => hed w (Or.inl h))
    (fun w h => hed w (Or.inr h)) hz.1 hz.2
  refine ⟨Real.pi / 10, by linarith [Real.pi_pos], 5, Asymptotics.IsBigO.of_bound M ?_⟩
  rw [eventually_inf_principal]
  refine Eventually.of_forall fun w h => ?_
  have hs : w ∈ strip := Ioo_subset_Icc_self (show w.re ∈ Ioo (-2 : ℝ) 3 from h)
  rw [test_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul _ _ (Real.exp_pos _).le ((norm_nonneg _).trans (hm w hs))
  · exact (div_le_self (norm_nonneg _) (one_le_pow₀ (lower w hs))).trans (hm w hs)
  · apply Real.exp_le_exp.mpr
    linarith [hwt w, Real.add_one_le_exp (Real.pi / 10 * |w.im|)]

theorem strip_growth (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (k : ℕ) (C M : ℝ) (hc : 0 ≤ C) (hm : ∀ z ∈ strip, ‖W z‖ ≤ M)
    (he : Edge W k C) :
    ∀ u ∈ uIcc (3 : ℝ) (1-3), ∀ t : ℝ,
      ‖W (u + t * I)‖ ≤ C * 8 ^ k * (1 + |t| ^ k) * Real.exp (-(Real.pi / 2) * |t|) := by
  intro u hu t
  rw [uIcc_of_ge (by norm_num : (1 : ℝ)-3 ≤ 3)] at hu
  let z : ℂ := u + t * I
  have hr : z.re = u := by simp [z]
  have hi : z.im = t := by simp [z]
  have hz : z ∈ strip := by
    change -2 ≤ z.re ∧ z.re ≤ 3
    constructor <;> linarith [hu.1, hu.2]
  let v := if 0 ≤ t then Real.pi / 2 else -(Real.pi / 2)
  have hv : |v| ≤ Real.pi / 2 := by
    unfold v
    split <;> simp [abs_of_nonneg (show 0 ≤ Real.pi / 2 by positivity)]
  have ht : v * z.im = Real.pi / 2 * |t| := by
    rw [hi]
    unfold v
    split
    next h => rw [abs_of_nonneg h]
    next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg, neg_mul]
  have hh := pl W hw k C _ hc hm he v hv z hz
  rw [test_norm, ht, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv C,
    ← Real.exp_neg, ← neg_mul, div_le_iff₀ (pow_pos (zero_lt_one.trans_le (lower z hz)) k),
    mul_right_comm] at hh
  have hu' : |u| ≤ 3 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have hn : ‖z + 4‖ ≤ 8 * max 1 |t| := by
    have h : ‖z‖ ≤ |u| + |t| := by
      simpa [z, norm_mul] using norm_add_le (u : ℂ) ((t : ℂ) * I)
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    linarith [norm_add_le z 4, le_max_left (1 : ℝ) |t|, le_max_right (1 : ℝ) |t|]
  have hp : (max 1 |t|) ^ k ≤ 1 + |t| ^ k := by
    rcases le_total 1 |t| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (pow_le_pow_left₀ (norm_nonneg _) hn k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

end ThetaGrowth



namespace ThetaGrowth
open Complex
open scoped ComplexConjugate

private theorem sinh_lower (x : ℝ) (_hx : 0 < x) :
    x * Real.exp x ≤ (1 + 2*x) * Real.sinh x := by
  have h := Real.add_one_le_exp (2*x)
  have ht : (1+2*x) * Real.exp (-x) ≤ Real.exp x := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x),
      ← Real.exp_add, ← two_mul]
    linarith
  rw [Real.sinh_eq]
  linarith

theorem gamma_one_bound_pos (t : ℝ) (ht : 0 < t) :
    ‖Gamma (1 + (t : ℂ) * I)‖ ≤
      (1 + Real.pi*t) * Real.exp (-(Real.pi/2)*t) := by
  let z := (t : ℂ)*I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.ne') I_ne_zero
  have he : Gamma (1+z) * conj (Gamma (1+z)) =
      z * ((Real.pi : ℂ) / sin (Real.pi*z)) := by
    rw [← Gamma_conj, show conj (1+z) = 1-z by simp [z, sub_eq_add_neg],
      add_comm 1 z, Gamma_add_one z hz, mul_assoc, Gamma_mul_Gamma_one_sub]
  have h := congrArg norm he
  have hx := mul_pos Real.pi_pos ht
  have hsin : sin (Real.pi*z) = (Real.sinh (Real.pi*t) : ℂ) * I := by
    rw [ofReal_sinh, ofReal_mul, ← sin_mul_I, mul_assoc]
  rw [norm_mul, norm_conj, norm_mul, norm_div, hsin,
    show ‖z‖ = t by rw [show z = (t : ℂ)*I from rfl, norm_mul, norm_I, mul_one,
      Complex.norm_of_nonneg ht.le],
    norm_mul, norm_I, mul_one, Complex.norm_of_nonneg (Real.sinh_pos_iff.mpr hx).le,
    Complex.norm_of_nonneg Real.pi_pos.le] at h
  change ‖Gamma (1+z)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, h, ← mul_div_assoc, mul_comm t, mul_pow, ← Real.exp_nat_mul,
    show (↑(2 : ℕ) : ℝ) * (-(Real.pi/2)*t) = -(Real.pi*t) by push_cast; ring,
    Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.sinh_pos_iff.mpr hx) (Real.exp_pos _)).mpr
  exact (sinh_lower _ hx).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.pi*t)])
      (Real.sinh_pos_iff.mpr hx).le)

theorem gamma_one_bound (t : ℝ) :
    ‖Gamma (1 + (t : ℂ) * I)‖ ≤
      (1 + Real.pi*|t|) * Real.exp (-(Real.pi/2)*|t|) := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [abs_of_neg ht, ← norm_conj, ← Gamma_conj]
    simpa using gamma_one_bound_pos (-t) (neg_pos.mpr ht)
  · simp [ht, Gamma_one]
  · rw [abs_of_pos ht]
    exact gamma_one_bound_pos t ht

theorem gamma_three_bound (t : ℝ) :
    ‖Gamma (3 + (t : ℂ) * I)‖ ≤
      (2 + |t|) * (1 + |t|) * (1 + Real.pi*|t|) * Real.exp (-(Real.pi/2)*|t|) := by
  have h₂ : (2 : ℂ) + t * I ≠ 0 := by
    intro e
    have h := congrArg re e
    norm_num at h
  have h₁ : (1 : ℂ) + t * I ≠ 0 := by
    intro e
    have h := congrArg re e
    norm_num at h
  have h2 : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
    simpa [norm_mul] using norm_add_le (2 : ℂ) ((t : ℂ)*I)
  have h1 : ‖(1 : ℂ) + t * I‖ ≤ 1 + |t| := by
    simpa [norm_mul] using norm_add_le (1 : ℂ) ((t : ℂ)*I)
  rw [show (3 : ℂ) + t*I = 2 + t*I + 1 by ring, Gamma_add_one _ h₂,
    show (2 : ℂ) + t*I = 1 + t*I + 1 by ring, Gamma_add_one _ h₁,
    norm_mul, norm_mul, ← mul_assoc, mul_assoc ((2+|t|)*(1+|t|))]
  rw [show (1 : ℂ) + t*I + 1 = 2 + t*I by ring]
  exact mul_le_mul (mul_le_mul h2 h1 (norm_nonneg _) (by positivity))
    (gamma_one_bound t) (norm_nonneg _) (by positivity)

end ThetaGrowth



namespace ThetaGrowth
open Complex Set MeasureTheory

theorem interior (f : ℝ → ℂ) (hl : MellinConvergent f (-2)) (hr : MellinConvergent f 3) :
    ∃ M : ℝ, ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 → ‖mellin f s‖ ≤ M := by
  let K := fun (s : ℂ) (x : ℝ) => (x : ℂ) ^ (s-1) • f x
  have hi : IntegrableOn (fun x => ‖K (-2) x‖ + ‖K 3 x‖) (Ioi 0) :=
    (Integrable.norm hl).add (Integrable.norm hr)
  refine ⟨∫ x in Ioi (0 : ℝ), ‖K (-2) x‖ + ‖K 3 x‖, ?_⟩
  intro s hs ht
  apply norm_integral_le_of_norm_le hi
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have h (z : ℂ) : ‖K z x‖ = x ^ (z.re - 1) * ‖f x‖ := by
    unfold K
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos (show 0 < x from hx), sub_re, one_re]
  change ‖K s x‖ ≤ ‖K (-2) x‖ + ‖K 3 x‖
  rcases le_total x 1 with h₁ | h₁
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    rw [h, h]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx h₁
      (by simp only [neg_re, re_ofNat]; linarith)) (norm_nonneg _)
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [h, h]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h₁
      (by simp only [re_ofNat]; linarith)) (norm_nonneg _)

theorem strong_interior (P : WeakFEPair ℂ) (hp : IsStrongFEPair P) :
    ∃ M : ℝ, ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 → ‖mellin P.f s‖ ≤ M :=
  interior _ (hp.hasMellin (-2)).1 (hp.hasMellin 3).1

structure RightLine (W : ℂ → ℂ) where
  a : ℕ → ℂ
  p : ℕ → ℝ
  pos : ∀ n, 0 < p n
  abs : Summable (fun n => ‖a n‖ / p n ^ (3 : ℝ))
  value : ∀ t : ℝ, let s := (3 : ℂ) + t * I
                   HasSum (fun n => Gamma s * a n / (p n : ℂ) ^ s) (W s)

theorem right_line {W : ℂ → ℂ} (A : RightLine W) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, ‖W (3 + t * I)‖ ≤ ‖Gamma (3 + t * I)‖ * D := by
  refine ⟨∑' n, ‖A.a n‖ / A.p n ^ (3 : ℝ),
    tsum_nonneg (fun n => div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (A.pos n) _).le), ?_⟩
  intro t
  refine (A.value t).norm_le_of_bounded (A.abs.hasSum.mul_left _) ?_
  intro n
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos (A.pos n),
    show ((3 : ℂ) + t*I).re = 3 by simp, mul_div_assoc]

end ThetaGrowth

namespace ThetaGrowth
open Complex Set

private theorem gamma_poly (z : ℂ) (hz : z ∈ strip) (t : ℝ) (ht : |t| = |z.im|) :
    ‖Gamma (3 + t * I)‖ ≤
      (6 * (1+Real.pi)) * ‖z+4‖ ^ 3 * Real.exp (-(Real.pi/2)*|z.im|) := by
  refine (gamma_three_bound t).trans ?_
  rw [ht]
  have h := lower z hz
  have hi : |z.im| ≤ ‖z+4‖ := by simpa using abs_im_le_norm (z+4)
  have h1 : 2 + |z.im| ≤ 3 * ‖z+4‖ := by linarith
  have h2 : 1 + |z.im| ≤ 2 * ‖z+4‖ := by linarith
  have h3 : 1 + Real.pi * |z.im| ≤ (1+Real.pi) * ‖z+4‖ := by
    rw [add_mul, one_mul]
    exact add_le_add h (mul_le_mul_of_nonneg_left hi Real.pi_pos.le)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
    h3 (by positivity) (by positivity)).trans_eq ?_
  ring

theorem pair_bound (P : WeakFEPair ℂ) (hp : IsStrongFEPair P) (hk : P.k = 1)
    (A : RightLine (mellin P.f)) (B : RightLine (mellin P.g)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ uIcc (3 : ℝ) (1-3), ∀ t : ℝ,
      ‖mellin P.f (u + t * I)‖ ≤ C * (1 + |t| ^ (3 : ℕ)) * Real.exp (-(Real.pi / 2) * |t|) := by
  obtain ⟨D,hD,hdr⟩ := right_line A
  obtain ⟨E,hE,her⟩ := right_line B
  let R := D + ‖P.ε‖ * E
  have hr : 0 ≤ R := by unfold R; positivity
  let C := R * (6 * (1 + Real.pi))
  have hc : 0 ≤ C := by unfold C; positivity
  have he : Edge (mellin P.f) 3 C := by
    intro z hz
    have hs : z ∈ strip := by
      change -2 ≤ z.re ∧ z.re ≤ 3
      rcases hz with h | h <;> constructor <;> linarith
    have hpoly (t : ℝ) (ht : |t| = |z.im|) :
        R * ‖Gamma (3 + t * I)‖ ≤ C * ‖z+4‖ ^ 3 * Real.exp (-(Real.pi/2)*|z.im|) := by
      refine (mul_le_mul_of_nonneg_left (gamma_poly z hs t ht) hr).trans_eq ?_
      unfold C
      ring
    rcases hz with h | h
    · let t := -z.im
      have hfe := P.functional_equation ((3 : ℂ) + t * I)
      have heq : (P.k : ℂ) - ((3 : ℂ) + t * I) = z := by
        rw [hk]
        apply Complex.ext <;> simp [t,h] <;> norm_num
      rw [hp.Λ_eq, hp.symm_Λ_eq, smul_eq_mul, heq] at hfe
      rw [hfe, norm_mul]
      refine (mul_le_mul_of_nonneg_left (her t) (norm_nonneg _)).trans ?_
      rw [mul_left_comm, mul_comm ‖Gamma _‖]
      exact (mul_le_mul_of_nonneg_right (show ‖P.ε‖ * E ≤ R from le_add_of_nonneg_left hD)
        (norm_nonneg _)).trans (hpoly t (abs_neg _))
    · have heq : (3 : ℂ) + z.im * I = z := by
        apply Complex.ext <;> simp [h]
      have ht := hdr z.im
      conv_lhs at ht => rw [heq]
      refine ht.trans ?_
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (show D ≤ R from le_add_of_nonneg_right (by positivity))
        (norm_nonneg _)).trans (hpoly z.im rfl)
  obtain ⟨M,hM⟩ := strong_interior P hp
  have hd := hp.differentiable_Λ
  rw [hp.Λ_eq] at hd
  refine ⟨C*8^3, by positivity, ?_⟩
  intro u hu t
  exact strip_growth _ hd 3 C M hc (fun w hw => hM w hw.1 hw.2) he u hu t

end ThetaGrowth

namespace IdealPoisson
open Set Complex

noncomputable def Spectrum.toRightLine (A : Spectrum) : ThetaGrowth.RightLine A.W where
  a := A.a
  p := A.p
  pos n := A.pos.trans_le (A.lower n)
  abs := A.abs
  value := A.right

theorem Tiles.bound {A B : Spectrum} {ε : ℂ} (T : Tiles A B ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ uIcc (3 : ℝ) (1-3), ∀ t : ℝ,
      ‖A.W (u + t * I)‖ ≤ C * (1 + |t| ^ (3 : ℕ)) * Real.exp (-(Real.pi / 2) * |t|) :=
  ThetaGrowth.pair_bound T.pair ⟨rfl,rfl⟩ rfl A.toRightLine B.toRightLine

end IdealPoisson

namespace ThetaIntegration
open IdealPoisson MeasureTheory Set
open scoped Classical
noncomputable section

/-- A heat-kernel identity on the positive real axis. -/
structure HeatLaw (A B : Spectrum) (ε : ℂ) : Prop where
  nz : ε ≠ 0
  at_inv : ∀ t : ℝ, 0 < t → A.F (1/t) = (t : ℂ) * (ε * B.F t)

namespace HeatLaw
variable {A B : Spectrum} {ε : ℂ}

theorem of_tiles (T : Tiles A B ε) : HeatLaw A B ε := by
  refine ⟨T.nz,?_⟩
  intro t ht
  rw [T.dual t ht,T.primal _ (one_div_pos.mpr ht), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (T.cell i).transform t ht)

def pair (T : HeatLaw A B ε) : WeakFEPair ℂ where
  f := A.F
  g := B.F
  k := 1
  ε := ε
  f₀ := 0
  g₀ := 0
  hf_int := A.continuous.locallyIntegrableOn measurableSet_Ioi
  hg_int := B.continuous.locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := T.nz
  hf_top r := by simpa only [sub_zero] using A.rapid r
  hg_top r := by simpa only [sub_zero] using B.rapid r
  h_feq t ht := by
    rw [Real.rpow_one, smul_eq_mul, mul_comm ε, mul_assoc, T.at_inv t ht]

theorem entire (T : HeatLaw A B ε) : Differentiable ℂ A.W := by
  have h : IsStrongFEPair T.pair := ⟨rfl,rfl⟩
  have hd := h.differentiable_Λ
  rw [h.Λ_eq] at hd
  exact hd

theorem bound (T : HeatLaw A B ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ uIcc (3 : ℝ) (1-3), ∀ t : ℝ,
      ‖A.W (u + t * Complex.I)‖ ≤ C * (1 + |t| ^ (3 : ℕ)) * Real.exp (-(Real.pi / 2) * |t|) :=
  ThetaGrowth.pair_bound T.pair ⟨rfl,rfl⟩ rfl A.toRightLine B.toRightLine

theorem reflect (T : HeatLaw A B ε) (s : ℂ) : A.W (1-s) = ε * B.W s := by
  have h : IsStrongFEPair T.pair := ⟨rfl,rfl⟩
  have he := T.pair.functional_equation s
  rw [h.Λ_eq, h.symm_Λ_eq, smul_eq_mul] at he
  change mellin A.F ((↑(1:ℝ) : ℂ) - s) = ε * mellin B.F s at he
  rw [Complex.ofReal_one] at he
  exact he

end HeatLaw

variable {a : ℕ → ℂ} {N : ℕ} (h : Coefficients N a)

def profile (D : Seed) : Spectrum := IdealPoisson.twist a h.bound D.f D.hf D.χ

def Seed.root (x y : Seed) : ℂ :=
  letI : NeZero x.f := ⟨x.hf.ne'⟩
  letI : NeZero y.f := ⟨y.hf.ne'⟩
  gaussSum x.χ ZMod.stdAddChar * gaussSum y.χ⁻¹ ZMod.stdAddChar / (Complex.I * x.f)

def Seed.Paired (x y : Seed) : Prop :=
  y.f = x.f ∧ ∀ n : ℤ, IsUnit (n : ZMod x.f) →
    x.χ n * y.χ n = if (n : ZMod 3) = 1 then (1 : ℂ) else -1

structure HeatInput (M : ℕ) : Prop where
  level : N^2 ∣ M
  pos : 0 < M
  supp : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ N
  deep : ∀ x y : Seed, M ∣ x.f → x.Paired y →
    HeatLaw (profile h x) (profile h y) (x.root y)

variable {M : ℕ}

theorem HeatInput.full (H : HeatInput h M) {C : ℕ} (hc : 0 < C) (hm : M ∣ C)
    {X P : Type} [Fintype X] [Fintype P] (D : Table C N X P) (x : X) : M ∣ D.f x := by
  rw [← Nat.factorization_le_iff_dvd H.pos.ne' (D.fpos hc x).ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ M
    · rw [(D.deep x p hp (H.supp p hp hd)).2]
      exact (Nat.factorization_le_iff_dvd H.pos.ne' hc.ne').mpr hm p
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime M hp]
    exact Nat.zero_le _

open Matrix.SpecialLinearGroup
open scoped MatrixGroups
namespace Table
variable {X P : Type} [Fintype X] [Fintype P] {γ : SL(2, ℤ)}
    (D : Table (γ 1 0).natAbs N X P) (hc : γ 1 0 ≠ 0)

theorem heat (H : HeatInput h M) (hm : M ∣ (γ 1 0).natAbs) (x : X) :
    HeatLaw (profile h (D.label hc x)) (profile h (D.label hc (D.dual x))) (D.root hc x) :=
  H.deep _ _ (HeatInput.full h H (Int.natAbs_pos.mpr hc) hm D x) ⟨D.hfdual x,D.pair x⟩

def reflection (H : HeatInput h M) (hm : M ∣ (γ 1 0).natAbs) :
    D.Reflection hc a where
  W x := (profile h (D.label hc x)).W
  entire x := (heat h D hc H hm x).entire
  line x := IdealPoisson.primitiveLine a h.bound (D.f x)
    (D.fpos (Int.natAbs_pos.mpr hc) x) (D.ψ x)
  fe x t := (heat h D hc H hm x).reflect _

end Table
end
end ThetaIntegration

namespace Weight01
open scoped Classical

/-- If q=p*m with p dividing m, every multiplicative weight pulled
back from f dividing m has zero Gauss sum at a frequency prime to p.
The unit restriction is part of the sum, including for p=2. -/
theorem shallow (q p m f a : ℕ) [NeZero q] (hq : q = p*m) (hm : 0 < m)
    (hd : p ∣ m) (hf : f ∣ m) (ha : ¬p ∣ a)
    (χ : DirichletCharacter ℂ f) (ψ : AddChar (ZMod q) ℂ) (hp : ψ.IsPrimitive) :
    let π := ZMod.castHom (show f ∣ q by rw [hq]; exact dvd_mul_of_dvd_right hf p) (ZMod f)
    (∑ x : ZMod q, (if IsUnit x then χ (π x) else 0) * ψ (a*x)) = 0 := by
  intro π
  have hn : IsNilpotent (m : ZMod q) := by
    refine ⟨2, ?_⟩
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hq]
    exact Nat.mul_dvd_mul_right hd m
  have hu (x : ZMod q) : IsUnit (x + m) ↔ IsUnit x := by
    constructor
    · intro h
      simpa using hn.neg.isUnit_add_left_of_commute h (Commute.all _ _)
    · intro h
      exact hn.isUnit_add_left_of_commute h (Commute.all _ _)
  have hz : π (m : ZMod q) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hf
  have he : ψ ((a : ZMod q)*m) ≠ 1 := by
    intro h
    have hw := (hp.zmod_char_eq_one_iff q _).mp h
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hq, mul_comm p m, mul_comm a m] at hw
    exact ha (Nat.dvd_of_mul_dvd_mul_left hm hw)
  let F := fun x : ZMod q => (if IsUnit x then χ (π x) else 0) * ψ (a*x)
  have hs : ψ ((a : ZMod q)*m) * (∑ x, F x) = ∑ x, F x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (m : ZMod q)) _ _ ?_
    intro x
    change _ = F (x+m)
    unfold F
    simp only [hu, map_add, hz, add_zero, mul_add, AddChar.map_add_eq_mul]
    ring
  exact (mul_eq_zero.mp (show (ψ ((a : ZMod q)*m)-1) * (∑ x, F x) = 0 by
    rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr he)

end Weight01
namespace Attack02
open DirichletCharacter
open scoped Classical
noncomputable section

variable {C q : ℕ} [NeZero C] [NeZero q]

def deep (N q f : ℕ) := ∀ p : ℕ, p.Prime → p ∣ N → ¬ f ∣ q / p

def G (A : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ y : ZMod q, χ⁻¹ y * A y

theorem orthogonal (A : ZMod q → ℂ) (x : ZMod q) (hx : IsUnit x) :
    ∑ χ : DirichletCharacter ℂ q, G A χ * χ x = (q.totient : ℂ) * A x := by
  unfold G
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · have he (χ : DirichletCharacter ℂ q) : χ⁻¹ x * A x * χ x = A x := by
      rw [mul_right_comm, MulChar.inv_apply_eq_inv', inv_mul_cancel₀ (hx.map χ).ne_zero, one_mul]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  · intro y _ hy
    by_cases hu : IsUnit y
    · have he (χ : DirichletCharacter ℂ q) : χ⁻¹ y = χ y⁻¹ := by
        rw [MulChar.inv_apply_eq_inv']
        exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul, ZMod.inv_mul_of_unit y hu, map_one])).symm
      have swap (χ : DirichletCharacter ℂ q) : χ⁻¹ y * A y * χ x = χ y⁻¹ * χ x * A y := by
        rw [he, mul_right_comm]
      simp_rw [swap]
      rw [← Finset.sum_mul, sum_char_inv_mul_char_eq ℂ hu x, if_neg hy, zero_mul]
    · apply Finset.sum_eq_zero
      intro χ _
      rw [MulChar.map_nonunit _ hu, zero_mul, zero_mul]
  · simp


end
end Attack02

namespace Attack02
open DirichletCharacter
open scoped Classical
noncomputable section

variable {q f : ℕ} [NeZero q] [NeZero f]

theorem residue (F : ZMod q → ℂ) :
    (∑ y : ZMod q, F y) = ∑ j ∈ Finset.range q, F j := by
  refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_range.mpr (ZMod.val_lt y)
  · intro y _ z _ h
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun t : ℕ => (t : ZMod q)) h
  · intro j hj
    exact ⟨j,Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
  · intro y _
    rw [ZMod.natCast_zmod_val]

theorem blocks (d : ℕ) (F : ZMod f → ℂ) :
    (∑ j ∈ Finset.range (d*f), F j) = d * ∑ y : ZMod f, F y := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    rw [residue]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

theorem addScale (d : ℕ) (h : q = d*f) (n : ℕ) :
    ZMod.stdAddChar ((↑(d*n) : ZMod q)) = ZMod.stdAddChar (n : ZMod f) := by
  have hd : d ≠ 0 := fun he => NeZero.ne q (by rw [h, he, zero_mul])
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hf' : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  rw [show (↑(d*n) : ZMod q) = (((d*n : ℕ) : ℤ) : ZMod q) by simp,
    show (n : ZMod f) = ((n : ℤ) : ZMod f) by simp,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  rw [h]
  push_cast
  congr 1
  field_simp


def wave (χ : DirichletCharacter ℂ f) (n : ℕ) : ℂ :=
  gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod f))

theorem liftSum (χ : DirichletCharacter ℂ f) (d : ℕ) (h : q = d*f)
    (n : ℕ) :
    (∑ j ∈ Finset.range q, χ⁻¹ (j : ZMod f) * ZMod.stdAddChar (↑(n*j) : ZMod q)) =
      if d ∣ n then (d : ℂ) * wave χ (n/d) else 0 := by
  by_cases hn : d ∣ n
  · rw [if_pos hn]
    have he (j : ℕ) : ZMod.stdAddChar (↑(n*j) : ZMod q) =
        ZMod.stdAddChar ((↑(n/d) : ZMod f) * (j : ZMod f)) := by
      rw [← Nat.cast_mul, ← addScale d h, ← mul_assoc, Nat.mul_div_cancel' hn]
    simp_rw [he]
    rw [h]
    exact blocks d (fun y : ZMod f => χ⁻¹ y * ZMod.stdAddChar ((↑(n/d) : ZMod f)*y))
  · rw [if_neg hn]
    have hf : f ∣ q := by rw [h]; exact dvd_mul_left _ _
    let π := ZMod.castHom hf (ZMod f)
    let F := fun y : ZMod q => χ⁻¹ (π y) * ZMod.stdAddChar ((n : ZMod q)*y)
    have hh : (∑ y, F y) =
        ∑ j ∈ Finset.range q, χ⁻¹ (j : ZMod f) * ZMod.stdAddChar (↑(n*j) : ZMod q) := by
      rw [residue]
      simp only [F, map_natCast, Nat.cast_mul]
    rw [← hh]
    have he : ZMod.stdAddChar ((n : ZMod q)*(f : ZMod q)) ≠ 1 := by
      intro h1
      have hw := ((ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff q _).mp h1
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, h, mul_comm d f, mul_comm n f] at hw
      exact hn (Nat.dvd_of_mul_dvd_mul_left (NeZero.pos f) hw)
    have hs : ZMod.stdAddChar ((n : ZMod q)*(f : ZMod q)) * (∑ y, F y) = ∑ y, F y := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (f : ZMod q)) _ _ ?_
      intro y
      change _ = F (y+(f : ZMod q))
      unfold F
      rw [map_add, map_natCast, ZMod.natCast_self, add_zero, mul_add, AddChar.map_add_eq_mul]
      ring
    exact (mul_eq_zero.mp (show (ZMod.stdAddChar ((n : ZMod q)*(f : ZMod q))-1) * (∑ y, F y) = 0 by
      rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr he)

theorem levelValue (χ : DirichletCharacter ℂ f) (h : f ∣ q) (j : ℕ) :
    (changeLevel h χ)⁻¹ (j : ZMod q) =
    if j.Coprime q then χ⁻¹ (j : ZMod f) else 0 := by
  rw [← map_inv]
  simp only [← ZMod.isUnit_iff_coprime]
  split
  next hu =>
    have he : changeLevel h χ⁻¹ (j : ZMod q) =
        χ⁻¹ (ZMod.castHom h (ZMod f) (j : ZMod q)) := by
      generalize (j : ZMod q) = y at hu ⊢
      obtain ⟨u,rfl⟩ := hu
      rw [changeLevel_eq_cast_of_dvd, ZMod.castHom_apply]
    rw [he, map_natCast]
  next hu => exact MulChar.map_nonunit _ hu

theorem waveRange (χ : DirichletCharacter ℂ q) (n : ℕ) :
    wave χ n = ∑ j ∈ Finset.range q, χ⁻¹ (j : ZMod q) *
      ZMod.stdAddChar (↑(n*j) : ZMod q) := by
  unfold wave gaussSum
  rw [residue]
  simp only [AddChar.mulShift_apply, Nat.cast_mul]

end
end Attack02
namespace Attack02
open DirichletCharacter
open scoped Classical
noncomputable section
variable {q f : ℕ} [NeZero q] [NeZero f]

theorem primeDifference (χ : DirichletCharacter ℂ f) (p e : ℕ) (hp : p.Prime)
    (h : q = p^(e+1)*f) (hf : f ∣ q) (n : ℕ) :
    wave (changeLevel hf χ) n =
      (if p^(e+1) ∣ n then (↑(p^(e+1)) : ℂ) * wave χ (n/p^(e+1)) else 0) -
      χ⁻¹ (p : ZMod f) * (if p^e ∣ n then (↑(p^e) : ℂ) * wave χ (n/p^e) else 0) := by
  let b := p^e*f
  have hb : 0 < b := Nat.mul_pos (pow_pos hp.pos _) (NeZero.pos f)
  letI : NeZero b := ⟨hb.ne'⟩
  have hq : q = p*b := by rw [h, pow_succ', mul_assoc]
  let F := fun j : ℕ => χ⁻¹ (j : ZMod f) * ZMod.stdAddChar (↑(n*j) : ZMod q)
  have hon (j : ℕ) : (changeLevel hf χ)⁻¹ (j : ZMod q) * ZMod.stdAddChar (↑(n*j) : ZMod q) =
      F j - (if p ∣ j then F j else 0) := by
    rw [levelValue]
    have hc : j.Coprime q ↔ (¬p ∣ j) ∧ j.Coprime f := by
      rw [h, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos e),
        show j.Coprime p ↔ p.Coprime j from Nat.coprime_comm, hp.coprime_iff_not_dvd]
    by_cases hj : p ∣ j
    · rw [if_neg (fun h' => (hc.mp h').1 hj), if_pos hj, sub_self, zero_mul]
    · rw [if_neg hj, sub_zero]
      by_cases h' : j.Coprime f
      · rw [if_pos (hc.mpr ⟨hj,h'⟩)]
      · have hz := MulChar.map_nonunit χ⁻¹ (mt (ZMod.isUnit_iff_coprime j f).mp h')
        rw [if_neg (fun hh => h' (hc.mp hh).2)]
        unfold F
        rw [hz]
  have hmul : (∑ j ∈ Finset.range q with p ∣ j, F j) =
      χ⁻¹ (p : ZMod f) * (∑ j ∈ Finset.range b,
        χ⁻¹ (j : ZMod f) * ZMod.stdAddChar (↑(n*j) : ZMod b)) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
    · intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,dvd_mul_right p _⟩
      rw [hq]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hp.pos
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hp.pos hij
    · intro j hj
      obtain ⟨hlt,k,rfl⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range,hq] at hlt
      exact ⟨k,Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hlt),rfl⟩
    · intro j _
      unfold F
      rw [show n*(p*j) = p*(n*j) by ring, addScale p hq, Nat.cast_mul p j,
        map_mul, mul_assoc]
  rw [waveRange]
  simp_rw [hon]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hmul, liftSum χ (q := b) (p^e) rfl n]
  exact congrArg (fun z => z - χ⁻¹ (p : ZMod f) * (if p^e ∣ n then (↑(p^e) : ℂ) * wave χ (n/p^e) else 0)) (liftSum χ (p^(e+1)) h n)

theorem unitWave (χ : DirichletCharacter ℂ f) (p : ℕ) (hp : p.Coprime f) (n : ℕ) :
    wave χ (p*n) = χ (p : ZMod f) * wave χ n := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime p f).mpr hp
  unfold wave
  rw [Nat.cast_mul, mul_comm (p : ZMod f), ← AddChar.mulShift_mulShift, ← hu,
    gaussSum_mulShift_eq, inv_inv]

theorem powerWave (χ : DirichletCharacter ℂ f) (p : ℕ) (hp : p.Coprime f) (n e : ℕ) :
    (if p^e ∣ n then (↑(p^e) : ℂ) * wave χ (n/p^e) else 0) =
    (p : ℂ)^e * (if p^e ∣ n then 1 else 0) * (χ (p : ZMod f))⁻¹^e * wave χ n := by
  by_cases h : p^e ∣ n
  · have hw : wave χ n = χ (p : ZMod f)^e * wave χ (n/p^e) := by
      simpa only [Nat.mul_div_cancel' h, Nat.cast_pow, map_pow] using
        unitWave χ (p^e) (hp.pow_left e) (n/p^e)
    have hz := (((ZMod.isUnit_iff_coprime p f).mpr hp).map χ).ne_zero
    rw [if_pos h, if_pos h, mul_one, Nat.cast_pow, hw, inv_pow]
    field_simp
  · rw [if_neg h, if_neg h, mul_zero, zero_mul, zero_mul]

def mask (p e : ℕ) (X : ℂ) (n : ℕ) : ℂ :=
  ((p : ℂ) * (if p^(e+1) ∣ n then 1 else 0) - (if p^e ∣ n then 1 else 0)) /
    (((p : ℂ)-1)*X^(e+1))

theorem primeStep (χ : DirichletCharacter ℂ f) (p e : ℕ) (hp : p.Prime)
    (hpf : p.Coprime f) (h : q = p^(e+1)*f) (hf : f ∣ q) (n : ℕ) :
    wave (changeLevel hf χ) n / (q.totient : ℂ) =
      mask p e (χ (p : ZMod f)) n * (wave χ n / (f.totient : ℂ)) := by
  have ht : q.totient = p^e * (p-1) * f.totient := by
    rw [h, Nat.totient_mul (hpf.pow_left _), Nat.totient_prime_pow_succ hp]
  have hφ : (f.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos f)).ne'
  have h1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  have h2 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hx := (((ZMod.isUnit_iff_coprime p f).mpr hpf).map χ).ne_zero
  rw [primeDifference χ p e hp h hf n, powerWave χ p hpf n (e+1),
    powerWave χ p hpf n e, MulChar.inv_apply_eq_inv', ht]
  unfold mask
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  simp only [pow_succ, inv_pow]
  field_simp


end
end Attack02
namespace Attack02
open DirichletCharacter
open scoped Classical
noncomputable section
variable {q f : ℕ} [NeZero q] [NeZero f]

theorem dilate (χ : DirichletCharacter ℂ f) (m : ℕ)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ f)
    (h : q = m*f) (hf : f ∣ q) (n : ℕ) :
    wave (changeLevel hf χ) n / (q.totient : ℂ) =
      if m ∣ n then wave χ (n/m) / (f.totient : ℂ) else 0 := by
  have hdiv (p : ℕ) (hp : p.Prime) : p ∣ q ↔ p ∣ f := by
    refine ⟨fun hpq => ?_, fun hp' => hp'.trans hf⟩
    rw [h] at hpq
    exact (hp.dvd_mul.mp hpq).elim (hs p hp) id
  have hfac : q.primeFactors = f.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, NeZero.ne q, NeZero.ne f, ne_eq, not_false_eq_true, and_true]
    exact and_congr_right (hdiv p)
  have ht : q.totient = m * f.totient := by
    have htq := Nat.totient_mul_prod_primeFactors q
    rw [hfac,h,mul_assoc,← Nat.totient_mul_prod_primeFactors,← mul_assoc] at htq
    rw [h]
    exact Nat.eq_of_mul_eq_mul_right (m := ∏ i ∈ f.primeFactors, i) (Finset.prod_pos fun i hi =>
      (Nat.mem_primeFactors.mp hi).1.pos) htq
  have he (j : ℕ) : (changeLevel hf χ)⁻¹ (j : ZMod q) = χ⁻¹ (j : ZMod f) := by
    rw [levelValue]
    split
    · rfl
    next hc =>
      symm
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]
      intro hj
      exact hc (Nat.coprime_of_dvd fun p hp hpj hpq =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpj ((hdiv p hp).mp hpq) hj)
  rw [waveRange]
  simp_rw [he]
  rw [liftSum χ m h n, ht, Nat.cast_mul]
  have hm : m ≠ 0 := fun hh => NeZero.ne q (by rw [h, hh, zero_mul])
  split
  · exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm)
  · exact zero_div _

theorem manySteps {P : Type} (s : Finset P) (p e : P → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (χ : DirichletCharacter ℂ f) (m : ℕ)
    (hs : ∀ t : ℕ, t.Prime → t ∣ m → t ∣ f)
    (hfree : ∀ i ∈ s, ¬ p i ∣ f)
    (h : q = f*m * ∏ i ∈ s, p i ^ (e i + 1)) (hf : f ∣ q) (n : ℕ) :
    wave (changeLevel hf χ) n / (q.totient : ℂ) =
      if m ∣ n then (∏ i ∈ s, mask (p i) (e i) (χ (p i)) (n/m)) *
        (wave χ (n/m) / (f.totient : ℂ)) else 0 := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    simp only [Finset.prod_empty,mul_one] at h
    simp only [Finset.prod_empty,one_mul]
    exact dilate χ m hs (h.trans (mul_comm _ _)) hf n
  | @insert i s hi ih =>
    let b := f*m * ∏ j ∈ s, p j ^ (e j + 1)
    have hq : q = p i ^ (e i+1) * b := by
      rw [h, Finset.prod_insert hi, mul_left_comm]
    have hb : b ∣ q := by rw [hq]; exact dvd_mul_left _ _
    letI : NeZero b := ⟨fun h0 => NeZero.ne q (by rw [hq, h0, mul_zero])⟩
    have hfb : f ∣ b := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hif := hfree i (Finset.mem_insert_self _ _)
    have him := (hp i).coprime_iff_not_dvd.mpr (fun hh => hif (hs _ (hp i) hh))
    have hcop : (p i).Coprime b := by
      apply Nat.coprime_mul_iff_right.mpr
      refine ⟨((hp i).coprime_iff_not_dvd.mpr hif).mul_right him,?_⟩
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact ((Nat.coprime_primes (hp i) (hp j)).mpr (fun he => hi (hinj he ▸ hj))).pow_right _
    have hv : changeLevel hfb χ (p i) = χ (p i) := by
      have hh := levelValue χ hfb (p i)
      rw [if_pos hcop, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv'] at hh
      simpa only [inv_inv] using congrArg (fun z : ℂ => z⁻¹) hh
    have hm (k : ℕ) : mask (p i) (e i) (χ (p i)) (m*k) =
        mask (p i) (e i) (χ (p i)) k := by
      simp only [mask,(him.pow_left (e i+1)).dvd_mul_left,(him.pow_left (e i)).dvd_mul_left]
    rw [show changeLevel hf χ = changeLevel hb (changeLevel hfb χ) from
      changeLevel_trans χ hfb hb, primeStep _ _ _ (hp i) hcop hq hb, hv,
      ih (q := b) (fun j hj => hfree j (Finset.mem_insert_of_mem hj)) rfl hfb,
      Finset.prod_insert hi]
    split
    next hn =>
      rw [mul_assoc]
      simpa only [Nat.mul_div_cancel' hn] using
        congrArg (fun z => z * ((∏ j ∈ s, mask (p j) (e j) (χ (p j)) (n/m)) *
          (wave χ (n/m) / (f.totient : ℂ)))) (hm (n/m))
    next => exact mul_zero _

end
end Attack02
namespace Attack02
open DirichletCharacter
open scoped Classical
noncomputable section
variable {C f : ℕ} [NeZero C] [NeZero f]

theorem sameLabel {g : ℕ} (h : f ∣ C) (k : g ∣ C)
    (χ : DirichletCharacter ℂ f) (ψ : DirichletCharacter ℂ g)
    (hc : χ.IsPrimitive) (hd : ψ.IsPrimitive)
    (he : changeLevel h χ = changeLevel k ψ) :
    f = g ∧ ∀ n : ℕ, χ n = ψ n := by
  have hfg := congrArg conductor he
  rw [conductor_changeLevel,conductor_changeLevel,show χ.conductor = f from hc,
    show ψ.conductor = g from hd] at hfg
  subst g
  have hχ : χ = ψ := changeLevel_injective h he
  subst ψ
  exact ⟨rfl,fun _ => rfl⟩

theorem vanish (N : ℕ) (hd : N^2 ∣ C) (n : ℕ)
    (hn : ∀ p : ℕ, p.Prime → p ∣ N → ¬p ∣ n)
    (χ : DirichletCharacter ℂ C) (h : ¬deep N C χ.conductor) :
    wave χ n = 0 := by
  unfold deep at h
  push Not at h
  obtain ⟨p,hp,hpN,hf⟩ := h
  have hpp : p^2 ∣ C := dvd_trans (by rw [pow_two,pow_two]; exact Nat.mul_dvd_mul hpN hpN) hd
  have hpC : p ∣ C := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hpp
  let m := C / p
  have hC : C = p*m := (Nat.mul_div_cancel' hpC).symm
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos C) hpC) hp.pos
  have hpm : p ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [← hC, ← pow_two]
    exact hpp
  have hmC : m ∣ C := Nat.div_dvd_of_dvd hpC
  have hfac : (χ⁻¹).FactorsThrough m :=
    ((χ⁻¹).mem_conductorSet_iff_conductor_dvd hmC).mpr (by rw [conductor_inv]; exact hf)
  obtain ⟨hmC',ψ,he⟩ := hfac
  have hs := Weight01.shallow C p m m n hC hm hpm (dvd_refl _) (hn _ hp hpN)
    ψ ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar C)
  dsimp only at hs
  refine Eq.trans ?_ hs
  unfold wave gaussSum
  apply Finset.sum_congr rfl
  intro y _
  rw [AddChar.mulShift_apply]
  by_cases hy : IsUnit y
  · rw [if_pos hy, he]
    obtain ⟨u,rfl⟩ := hy
    rw [changeLevel_eq_cast_of_dvd, ZMod.castHom_apply]
  · rw [if_neg hy, MulChar.map_nonunit _ hy]

theorem fullFourier {X : Type} [Fintype X] (D : X → DirichletCharacter ℂ C)
    (hi : Function.Injective D) (N : ℕ) (hd : N^2 ∣ C)
    (hc : ∀ χ : DirichletCharacter ℂ C, deep N C χ.conductor → ∃ x, D x = χ)
    (a : ℕ → ℂ) (bad : ∀ p : ℕ, p.Prime → p ∣ N → ∀ n, p ∣ n → a n = 0)
    (n : ℕ) (z : ℤ) (hz : IsUnit (z : ZMod C)) :
    a n * Function.Periodic.qParam 1 ((z : ℂ) / C) ^ n =
    ∑ x, D x z * (a n * (wave (D x) n / (C.totient : ℂ))) := by
  have hφ : (C.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos C)).ne'
  have he : Function.Periodic.qParam 1 ((z : ℂ) / C) ^ n =
      ZMod.stdAddChar ((n : ZMod C) * (z : ZMod C)) := by
    rw [show (n : ZMod C) * (z : ZMod C) = (((n : ℤ) * z : ℤ) : ZMod C) by simp, ZMod.stdAddChar_coe]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  let F := fun χ : DirichletCharacter ℂ C => χ z * (a n * (wave χ n / (C.totient : ℂ)))
  have ht : (∑ χ, F χ) = a n * ZMod.stdAddChar ((n : ZMod C)*(z : ZMod C)) := by
    have Ho := orthogonal (fun y : ZMod C => ZMod.stdAddChar ((n : ZMod C)*y)) _ hz
    calc
      _ = a n * ((∑ χ : DirichletCharacter ℂ C, wave χ n * χ z) / (C.totient : ℂ)) := by
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        unfold F
        ring
      _ = _ := by
        change (∑ χ : DirichletCharacter ℂ C, wave χ n * χ z) =
          (C.totient : ℂ) * ZMod.stdAddChar ((n : ZMod C)*(z : ZMod C)) at Ho
        rw [Ho,mul_div_cancel_left₀ _ hφ]
  rw [he,← ht]
  symm
  change (∑ x, F (D x)) = ∑ χ, F χ
  rw [← Finset.sum_image hi.injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro χ _ hχ
  have h : ¬deep N C χ.conductor := by
    intro hh
    obtain ⟨x,rfl⟩ := hc χ hh
    exact hχ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  by_cases han : a n = 0
  · simp [F,han]
  · have hn : ∀ p : ℕ, p.Prime → p ∣ N → ¬p ∣ n := fun p hp hpN hpn =>
      han (bad p hp hpN n hpn)
    simp [F,vanish N hd n hn χ h]

end
end Attack02

namespace Attack02
open DirichletCharacter Next13 Weight01 Sprint14 Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups
noncomputable section

variable {X P : Type} [Fintype X] [Fintype P] {a : ℕ → ℂ}
    {γ : SL(2, ℤ)} {T : Packet X P (datumSign γ)} (B : Labels a γ T)

def Complete : Prop :=
  ∀ χ : DirichletCharacter ℂ (γ 1 0).natAbs, deep B.deleted (γ 1 0).natAbs χ.conductor →
    ∃ x, changeLevel (B.hf x) (B.ψ x) = χ

def Supported : Prop :=
  ∀ x p, Nat.Prime p → p ∣ B.m x → p ∣ B.f x

def GaussValues : Prop :=
  ∀ x, ∀ [NeZero (B.f x)], T.τbar x = gaussSum (B.ψ x)⁻¹ ZMod.stdAddChar

theorem entry (hs : Supported B) (hτ : GaussValues B)
    (hmul : ∀ i j : ℕ, i.Coprime j → a (i*j) = a i * a j)
    (x : X) (n : ℕ) [NeZero (γ 1 0).natAbs] :
    a n * (wave (changeLevel (B.hf x) (B.ψ x)) n / ((γ 1 0).natAbs.totient : ℂ)) =
      T.τbar x * T.b x * rawTerm B x n := by
  letI : NeZero (B.f x) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne (γ 1 0).natAbs) (B.hf x)⟩
  have hv := manySteps (T.S x) T.p B.e T.hp B.hinj (B.ψ x) (B.m x) (hs x)
    (fun i hi => ((B.hsupp x i).mp hi).2) (B.ratio x).symm (B.hf x) n
  have hp : ((B.ψ x)⁻¹).IsPrimitive := by
    unfold IsPrimitive
    rw [conductor_inv]
    exact B.primitive x
  have hw (j : ℕ) : wave (B.ψ x) j = B.ψ x j * T.τbar x := by
    unfold wave
    rw [gaussSum_mulShift_of_isPrimitive _ hp, inv_inv, hτ x]
  rw [hv]
  unfold rawTerm
  by_cases hn : B.m x ∣ n
  · rw [if_pos hn, if_pos hn, hw, B.hwt]
    simp only [B.hv, mask, stratum]
    by_cases hu : (n / B.m x).Coprime (B.f x)
    · have hco : (B.m x).Coprime (n/B.m x) := Nat.coprime_of_dvd fun p hp' hpm hpn =>
        Nat.not_coprime_of_dvd_of_dvd hp'.one_lt hpn (hs x _ hp' hpm) hu
      have ha := hmul _ _ hco
      rw [Nat.mul_div_cancel' hn] at ha
      rw [ha]
      ring
    · have hz := MulChar.map_nonunit (B.ψ x) (mt (ZMod.isUnit_iff_coprime _ _).mp hu)
      simp only [hz,zero_mul,zero_div,mul_zero]
  · rw [if_neg hn, if_neg hn, mul_zero, mul_zero]

theorem raw (hc : Complete B) (hs : Supported B) (hτ : GaussValues B)
    (hd : B.deleted^2 ∣ (γ 1 0).natAbs)
    (hmul : ∀ i j : ℕ, i.Coprime j → a (i*j) = a i * a j)
    (z : ℤ) (hz : IsUnit (z : ZMod (γ 1 0).natAbs)) (r : ℚ)
    (hr : (r : ℂ) = (z : ℂ) / (γ 1 0).natAbs)
    (L : X → ℂ) (hl : ∀ x, L x = B.ψ x z) : RawAt B r L := by
  letI : NeZero (γ 1 0).natAbs := ⟨Int.natAbs_ne_zero.mpr B.hc⟩
  let D := fun x => changeLevel (B.hf x) (B.ψ x)
  have hi : Function.Injective D := by
    intro x y he
    letI : NeZero (B.f x) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne (γ 1 0).natAbs) (B.hf x)⟩
    obtain ⟨hxy,hh⟩ := sameLabel (B.hf x) (B.hf y) (B.ψ x) (B.ψ y)
      (B.primitive x) (B.primitive y) he
    exact B.distinct x y hxy hh
  intro n
  unfold phase
  rw [hr,fullFourier D hi B.deleted hd hc a B.bad _ z hz]
  apply Finset.sum_congr rfl
  intro x _
  have hx : D x z = B.ψ x z := by
    have hv : D x z = B.ψ x (ZMod.castHom (B.hf x) (ZMod (B.f x)) (z : ZMod (γ 1 0).natAbs)) := by
      generalize (z : ZMod (γ 1 0).natAbs) = y at hz ⊢
      obtain ⟨u,rfl⟩ := hz
      unfold D
      rw [changeLevel_eq_cast_of_dvd,ZMod.castHom_apply]
    rw [hv,map_intCast]
  rw [hx,hl]
  unfold D
  rw [entry B hs hτ hmul]
  ring

theorem rawBoth (hc : Complete B) (hs : Supported B) (hτ : GaussValues B)
    (hd : B.deleted^2 ∣ (γ 1 0).natAbs)
    (hmul : ∀ i j : ℕ, i.Coprime j → a (i*j) = a i * a j) :
    RawAt B (numerator γ) T.L ∧ RawAt B (denominatorPoint γ) T.R := by
  let C := (γ 1 0).natAbs
  have hz : (γ 1 0 : ZMod C) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((γ 1 0).natAbs : ℤ) ∣ γ 1 0
    rw [Int.natCast_natAbs]
    exact abs_dvd_self _
  have det : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hdet := congrArg (fun z : ℤ => (z : ZMod C)) det
  simp only [Int.cast_sub,Int.cast_mul,hz,mul_zero,sub_zero,Int.cast_one] at hdet
  have hu : IsUnit (γ 0 0 : ZMod C) := isUnit_of_dvd_one ⟨_,hdet.symm⟩
  have hv : IsUnit (γ 1 1 : ZMod C) := isUnit_of_dvd_one ⟨_,hdet.symm.trans (mul_comm _ _)⟩
  unfold C at hu hv
  have hC : ((γ 1 0).natAbs : ℂ) = (|γ 1 0| : ℤ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  constructor
  · refine raw B hc hs hτ hd hmul ((if γ 1 0 < 0 then -1 else 1 : ℤ) * γ 0 0) ?_
      _ ?_ _ (by intro x; rw [B.hL, Int.cast_mul])
    · split <;> simp [hu]
    · rw [hC]
      unfold numerator
      split
      next h => simp [abs_of_neg h]
      next h => simp [abs_of_nonneg (le_of_not_gt h)]
  · refine raw B hc hs hτ hd hmul ((if γ 1 0 < 0 then 1 else -1 : ℤ) * γ 1 1) ?_
      _ ?_ _ (by intro x; rw [B.hR, Int.cast_mul])
    · split <;> simp [hv]
    · rw [hC]
      unfold denominatorPoint
      split
      next h => simp [abs_of_neg h,div_neg_eq_neg_div,neg_div]
      next h => simp [abs_of_nonneg (le_of_not_gt h)]

end
end Attack02

namespace Attack02.Table
open DirichletCharacter
open scoped Classical
noncomputable section

variable {C N : ℕ}

def Deep (N C f : ℕ) := ∀ p : ℕ, p.Prime → p ∣ N → ¬f ∣ C/p
abbrev X (C N : ℕ) := {χ : DirichletCharacter ℂ C // Deep N C χ.conductor}
abbrev P (C : ℕ) := ↥C.primeFactors

def sign3 : DirichletCharacter ℂ 3 where
  toFun a := if a = 0 then 0 else if a = 1 then 1 else -1
  map_nonunit' a ha := if_pos (not_not.mp (fun h => ha (isUnit_iff_ne_zero.mpr h)))
  map_one' := by simp
  map_mul' := by
    intro a b
    have cases3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
    have h : (-1 : ZMod 3) ≠ 1 := by decide
    rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl <;> simp [h]

variable [NeZero C]

theorem depth (hd : N^2 ∣ C) (x : X C N) (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) :
    p^2 ∣ x.val.conductor ∧ x.val.conductor.factorization p = C.factorization p := by
  have hp2 : p^2 ∣ C := dvd_trans (by rw [pow_two,pow_two]; exact Nat.mul_dvd_mul hpN hpN) hd
  have hpC := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
  have hf := x.val.conductor_dvd_level
  have hn : ¬p ∣ C/x.val.conductor := by
    rw [Nat.dvd_div_iff_mul_dvd hf, mul_comm, ← Nat.dvd_div_iff_mul_dvd hpC]
    exact x.property p hp hpN
  have hfin : C / x.val.conductor ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero _)
  have he : x.val.conductor.factorization p = C.factorization p := by
    have h := Nat.factorization_mul x.val.conductor_ne_zero hfin
    rw [Nat.mul_div_cancel' hf] at h
    rw [h, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  refine ⟨?_,he⟩
  rw [hp.pow_dvd_iff_le_factorization x.val.conductor_ne_zero,he,
    ← hp.pow_dvd_iff_le_factorization (NeZero.ne C)]
  exact hp2

theorem three (hd : N^2 ∣ C) (ht : 3 ∣ N) : 3 ∣ C :=
  ht.trans ((dvd_pow_self N (by decide : 2 ≠ 0)).trans hd)

def δ (hd : N^2 ∣ C) (ht : 3 ∣ N) := changeLevel (three hd ht) sign3

theorem twistDeep (hd : N^2 ∣ C) (ht : 3 ∣ N) (x : X C N) :
    Deep N C (x.val⁻¹ * δ hd ht).conductor := by
  intro p hp hpN hbad
  have h3p : 3 ∣ C/p := by
    rw [Nat.dvd_div_iff_mul_dvd (hpN.trans ((dvd_pow_self N (by decide : 2 ≠ 0)).trans hd))]
    exact dvd_trans (by rw [pow_two]; exact Nat.mul_dvd_mul hpN ht) hd
  have hδ : (δ hd ht).conductor ∣ 3 := by
    unfold δ
    rw [conductor_changeLevel]
    exact sign3.conductor_dvd_level
  apply x.property p hp hpN
  have he : (x.val⁻¹ * δ hd ht)⁻¹ * δ hd ht = x.val := by
    rw [mul_inv_rev,inv_inv,mul_comm (δ hd ht)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have h := conductor_mul_dvd_lcm_conductor (x.val⁻¹ * δ hd ht)⁻¹ (δ hd ht)
  rw [he,conductor_inv] at h
  exact h.trans (Nat.lcm_dvd hbad (hδ.trans h3p))

def twist (hd : N^2 ∣ C) (ht : 3 ∣ N) (x : X C N) : X C N :=
  ⟨x.val⁻¹ * δ hd ht, twistDeep hd ht x⟩

theorem twice (hd : N^2 ∣ C) (ht : 3 ∣ N) : Function.Involutive (twist hd ht) := by
  intro x
  apply Subtype.ext
  change (x.val⁻¹ * δ hd ht)⁻¹ * δ hd ht = x.val
  rw [mul_inv_rev,inv_inv,mul_comm (δ hd ht)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

theorem threeCond (hd : N^2 ∣ C) (ht : 3 ∣ N) (x : X C N) : 3 ∣ x.val.conductor :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (depth hd x 3 Nat.prime_three ht).1

theorem condDiv (hd : N^2 ∣ C) (ht : 3 ∣ N) (x : X C N) :
    (twist hd ht x).val.conductor ∣ x.val.conductor := by
  have hδ : (δ hd ht).conductor ∣ 3 := by
    unfold δ
    rw [conductor_changeLevel]
    exact sign3.conductor_dvd_level
  apply (conductor_mul_dvd_lcm_conductor x.val⁻¹ (δ hd ht)).trans
  rw [conductor_inv]
  exact Nat.lcm_dvd (dvd_refl _) (hδ.trans (threeCond hd ht x))

theorem condEq (hd : N^2 ∣ C) (ht : 3 ∣ N) (x : X C N) :
    (twist hd ht x).val.conductor = x.val.conductor := by
  apply Nat.dvd_antisymm (condDiv hd ht x)
  have h := condDiv hd ht (twist hd ht x)
  rw [twice hd ht x] at h
  exact h

theorem descendPair {f g : ℕ} (hf : f ∣ C) (hg : g ∣ C)
    (χ : DirichletCharacter ℂ f) (ψ : DirichletCharacter ℂ g) (hfg : g = f)
    (ht : 3 ∣ f) (he : changeLevel hf χ * changeLevel hg ψ =
       changeLevel (ht.trans hf) sign3)
    (n : ℤ) (hn : IsUnit (n : ZMod f)) :
    χ n * ψ n = if (n : ZMod 3) = 1 then (1 : ℂ) else -1 := by
  subst g
  have h : χ * ψ = changeLevel ht sign3 := by
    apply changeLevel_injective hf
    rw [map_mul,he,changeLevel_trans]
  have hu : IsUnit (n : ZMod 3) := by
    simpa only [map_intCast] using hn.map (ZMod.castHom ht (ZMod 3))
  have hw : changeLevel ht sign3 (n : ZMod f) = sign3 (n : ZMod 3) := by
    have hw' : changeLevel ht sign3 (n : ZMod f) =
        sign3 (ZMod.castHom ht (ZMod 3) (n : ZMod f)) := by
      generalize (n : ZMod f) = z at hn ⊢
      obtain ⟨u,rfl⟩ := hn
      rw [changeLevel_eq_cast_of_dvd, ZMod.castHom_apply]
    rw [hw',map_intCast]
  rw [← MulChar.mul_apply,h,hw]
  change (if (n : ZMod 3) = 0 then (0 : ℂ) else if (n : ZMod 3) = 1 then 1 else -1) = _
  rw [if_neg hu.ne_zero]

theorem pair (hd : N^2 ∣ C) (ht : 3 ∣ N) (x : X C N) (n : ℤ)
    (hn : IsUnit (n : ZMod x.val.conductor)) :
    x.val.primitiveCharacter n * (twist hd ht x).val.primitiveCharacter n =
      if (n : ZMod 3) = 1 then (1 : ℂ) else -1 := by
  refine descendPair x.val.conductor_dvd_level (twist hd ht x).val.conductor_dvd_level
    x.val.primitiveCharacter (twist hd ht x).val.primitiveCharacter (condEq hd ht x) (threeCond hd ht x) ?_ n hn
  rw [changeLevel_primitiveCharacter, changeLevel_primitiveCharacter]
  change x.val * (x.val⁻¹ * δ hd ht) = δ hd ht
  rw [← mul_assoc,mul_inv_cancel,one_mul]

def S (x : X C N) : Finset (P C) := Finset.univ.filter fun i => ¬i.val ∣ x.val.conductor
def e (i : P C) := C.factorization i.val - 1
def Q (x : X C N) := ∏ i ∈ S x, i.val ^ (e i+1)
def m (x : X C N) := (C / x.val.conductor) / Q x

theorem hp (i : P C) : i.val.Prime := (Nat.mem_primeFactors.mp i.property).1
theorem divides (i : P C) : i.val ∣ C := (Nat.mem_primeFactors.mp i.property).2.1

theorem he (i : P C) : C.factorization i.val = e i + 1 :=
  (Nat.sub_add_cancel ((hp i).factorization_pos_of_dvd (NeZero.ne C) (divides i))).symm

theorem prodDiv (x : X C N) (s : Finset (P C)) (h : s ⊆ S x) :
    (∏ i ∈ s, i.val ^ (e i+1)) ∣ C / x.val.conductor := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi := (Finset.mem_filter.mp (h (Finset.mem_insert_self i s))).2
    have hc : i.val.Coprime (∏ j ∈ s, j.val ^ (e j+1)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      apply Nat.Coprime.pow_right
      apply (Nat.coprime_primes (hp i) (hp j)).mpr
      intro hij
      exact hi ((Subtype.ext hij : i = j).symm ▸ hj)
    rw [Finset.prod_insert hi]
    refine (hc.pow_left _).mul_dvd_of_dvd_of_dvd ?_ (ih (Finset.Subset.trans (Finset.subset_insert _ _) h))
    have hd : i.val^(e i+1) ∣ C := by
      rw [(hp i).pow_dvd_iff_le_factorization (NeZero.ne C),he]
    rw [Nat.dvd_div_iff_mul_dvd x.val.conductor_dvd_level]
    exact (((hp i).coprime_iff_not_dvd.mpr hfi).symm.pow_right _).mul_dvd_of_dvd_of_dvd
      x.val.conductor_dvd_level hd

theorem ratio (x : X C N) : x.val.conductor * m x * Q x = C := by
  have hd : Q x ∣ C / x.val.conductor := prodDiv x (S x) (Finset.Subset.refl _)
  unfold m
  rw [mul_assoc,Nat.div_mul_cancel hd,Nat.mul_div_cancel' x.val.conductor_dvd_level]

theorem positive (x : X C N) : 0 < m x := by
  apply Nat.pos_of_ne_zero
  intro h
  have hh := ratio x
  rw [h,mul_zero,zero_mul] at hh
  exact NeZero.ne C hh.symm

theorem support (x : X C N) (q : ℕ) (hq : q.Prime) (hm : q ∣ m x) : q ∣ x.val.conductor := by
  by_contra hf
  have h1 := dvd_mul_of_dvd_right hm x.val.conductor
  have hqC : q ∣ C := (dvd_mul_of_dvd_left h1 (Q x)).trans (dvd_of_eq (ratio x))
  let i : P C := ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqC,NeZero.ne C⟩⟩
  have hi : i ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
  have h2 : q ^ (C.factorization q) ∣ Q x := by
    change i.val ^ (C.factorization i.val) ∣ Q x
    rw [he]
    exact Finset.dvd_prod_of_mem (fun j : P C => j.val ^ (e j+1)) hi
  have hh : q ^ (C.factorization q + 1) ∣ C := by
    rw [pow_succ']
    exact (Nat.mul_dvd_mul h1 h2).trans (dvd_of_eq (ratio x))
  rw [hq.pow_dvd_iff_le_factorization (NeZero.ne C)] at hh
  omega

theorem levelSame {f g : ℕ} (hf : f ∣ C) (hg : g ∣ C) (χ : DirichletCharacter ℂ f)
    (ψ : DirichletCharacter ℂ g) (he : f = g) (h : ∀ n : ℕ, χ n = ψ n) :
    changeLevel hf χ = changeLevel hg ψ := by
  subst g
  letI : NeZero f := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne C) hf⟩
  have hχ : χ = ψ := by
    apply DFunLike.ext
    intro y
    simpa only [ZMod.natCast_zmod_val] using h y.val
  subst ψ
  rfl

def table (hd : N^2 ∣ C) (ht : 3 ∣ N) : ThetaIntegration.Table C N (X C N) (P C) where
  f x := x.val.conductor
  hf x := x.val.conductor_dvd_level
  ψ x := x.val.primitiveCharacter
  primitive x := x.val.primitiveCharacter_isPrimitive
  distinct x y he h := by
    apply Subtype.ext
    have eq := levelSame x.val.conductor_dvd_level y.val.conductor_dvd_level
      x.val.primitiveCharacter y.val.primitiveCharacter he h
    rwa [changeLevel_primitiveCharacter,changeLevel_primitiveCharacter] at eq
  deep := depth hd
  complete χ h := ⟨⟨χ,h⟩,χ.changeLevel_primitiveCharacter⟩
  p i := i.val
  hp := hp
  hinj := Subtype.val_injective
  S := S
  hsupp x i := by simp [S,divides i]
  e := e
  he _ i _ := he i
  m := m
  hm := positive
  support := support
  ratio := ratio
  dual := ⟨twist hd ht,twist hd ht,twice hd ht,twice hd ht⟩
  hfdual := condEq hd ht
  pair := pair hd ht

end
end Attack02.Table

namespace ThetaIntegration
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField


end ThetaIntegration
namespace Next13
open Complex Sprint14 Matrix.SpecialLinearGroup Set Filter Asymptotics Function.Periodic
open scoped Classical MatrixGroups ModularForm Manifold
noncomputable section

def Box (F : ℂ → ℂ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ u ∈ uIcc (3 : ℝ) (1-3), ∀ t : ℝ, ‖F (u + t * I)‖ ≤ C

namespace Box
variable {F G : ℂ → ℂ}

theorem const (c : ℂ) : Box (fun _ => c) :=
  ⟨‖c‖,norm_nonneg _,fun _ _ _ => le_rfl⟩

theorem mul (h : Box F) (g : Box G) : Box (fun z => F z * G z) := by
  obtain ⟨C,hC,hF⟩ := h
  obtain ⟨D,hD,hG⟩ := g
  refine ⟨C*D,by positivity,fun u hu t => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hF u hu t) (hG u hu t) (norm_nonneg _) hC

theorem add (h : Box F) (g : Box G) : Box (fun z => F z + G z) := by
  obtain ⟨C,hC,hF⟩ := h
  obtain ⟨D,hD,hG⟩ := g
  exact ⟨C+D,by positivity,fun u hu t =>
    (norm_add_le _ _).trans (add_le_add (hF u hu t) (hG u hu t))⟩

theorem sub (h : Box F) (g : Box G) : Box (fun z => F z - G z) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using h.add ((const (-1)).mul g)

theorem prod {ι : Type} (s : Finset ι) (V : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, Box (V i)) : Box (fun z => ∏ i ∈ s, V i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

theorem power (x : ℝ) (hx : 1 ≤ x) : Box (fun z => (x:ℂ)^(-z)) ∧ Box (fun z => (x:ℂ)^z) := by
  have h : 0 < x := by linarith
  constructor <;> refine ⟨x^(3:ℝ),by positivity,fun u hu t => ?_⟩ <;>
    rw [norm_cpow_eq_rpow_re_of_pos h] <;>
    apply Real.rpow_le_rpow_of_exponent_le hx <;>
    rw [uIcc_of_ge (by norm_num : (1 : ℝ)-3 ≤ 3)] at hu <;>
    simp only [neg_re,add_re,mul_re,ofReal_re,ofReal_im,I_re,mul_zero,zero_mul,
      sub_zero,add_zero] <;> linarith [hu.1,hu.2]
end Box

variable {X P : Type} [Fintype X] [Fintype P] {γ : SL(2, ℤ)}
    (T : Packet X P (datumSign γ))

lemma factor_box (x : X) (i : P) (hi : i ∈ T.S x) :
    Box (fun s => correction (T.p i) (T.D i) (T.a i) (T.prev i) (T.t i) (T.u x i s)) := by
  have h := Box.power (T.p i) (by exact_mod_cast (T.hp i).pos)
  simp only [ofReal_natCast] at h
  have hu : Box (T.u x i) := (Box.const _).mul h.1
  have hv : Box (fun s => (T.u x i s)⁻¹) := by
    simp only [Packet.u,cpow_neg,mul_inv,inv_inv]
    exact (Box.const _).mul h.2
  simp only [correction,div_eq_mul_inv,mul_inv,pow_two]
  exact ((Box.const _).sub ((Box.const _).mul hu)).sub
    (((Box.const _).mul (((Box.const 1).sub ((Box.const _).mul hu)).add
      ((Box.const _).mul (hu.mul hu)))).mul ((Box.const _).mul hv))

def short (L : X → ℂ) (s : ℂ) :=
  (↑|(γ 1 0 : ℝ)| : ℂ)^(-s) * T.sum L s

def Strip : Prop := ∀ x, ∃ C : ℝ, 0 ≤ C ∧
  ∀ u ∈ uIcc (3 : ℝ) (1-3), ∀ t : ℝ,
    ‖T.W x (u + t * I)‖ ≤ C * (1 + |t| ^ (3:ℕ)) * Real.exp (-(Real.pi/2)*|t|)

theorem short_cont {a : ℕ → ℂ} (L : X → ℂ) (r : ℚ) (hc : γ 1 0 ≠ 0)
    (hs : Strip T) (hl : ∀ t : ℝ, let s := (3:ℂ) + t * I
      HasSum (fun n => (↑|(γ 1 0:ℝ)|:ℂ)^s *
        (Gamma s * phase a r n / (frequency n:ℂ)^s)) (T.sum L s)) :
    Continuation a r (short T L) := by
  let c := |(γ 1 0:ℝ)|
  have h0 : 1 ≤ c := by
    have h : (1:ℕ) ≤ (γ 1 0).natAbs := Int.natAbs_pos.mpr hc
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    simpa only [Nat.cast_one,Nat.cast_natAbs,Int.cast_abs,c] using h'
  have hc0 : (c:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  refine ⟨(differentiable_id.neg.const_cpow (Or.inl hc0)).mul (T.regular L),?_,?_⟩
  · intro t s
    have hn := cpow_ne_zero_iff.mpr (Or.inl hc0 : (c:ℂ) ≠ 0 ∨ s = 0)
    unfold short
    rw [cpow_neg]
    refine ((hl t).mul_left ((c:ℂ)^s)⁻¹).congr_fun ?_
    intro n
    exact (inv_mul_cancel_left₀ hn _).symm
  let F := fun x : X => fun s : ℂ =>
    (c:ℂ)^(-s) * (L x * T.τbar x * T.b x * ∏ i ∈ T.S x,
      correction (T.p i) (T.D i) (T.a i) (T.prev i) (T.t i) (T.u x i s))
  have hb (x : X) : Box (F x) :=
    (Box.power c h0).1.mul ((Box.const _).mul (Box.prod (T.S x)
      (fun i s => correction (T.p i) (T.D i) (T.a i) (T.prev i) (T.t i) (T.u x i s))
      (fun i hi => factor_box T x i hi)))
  choose M hM hm using hb
  choose C hC hbound using hs
  refine ⟨∑ x, M x * C x,3, Finset.sum_nonneg (fun i _ => mul_nonneg (hM i) (hC i)),?_⟩
  intro u hu t
  unfold short Packet.sum
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_assoc, norm_mul]
  refine (mul_le_mul (hm x u hu t) (hbound x u hu t) (norm_nonneg _) (hM x)).trans_eq ?_
  ring

theorem short_FE (hc : γ 1 0 ≠ 0) :
    ∀ t : ℝ, let s := ((3:ℝ):ℂ) + t * I
      short T T.L (1-s) = (sign γ * I / ((γ 1 0:ℝ):ℂ)) *
        ((↑((γ 1 0:ℝ)^2):ℂ)^s * short T T.R s) := by
  let c := (γ 1 0 : ℝ)
  have hc' : c ≠ 0 := Int.cast_ne_zero.mpr hc
  have hC : (↑|c| : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hc')
  have hs : sign γ ^ 2 = 1 := by unfold sign; split <;> norm_num
  have hd : datumSign γ ^ 2 = 1 := by
    unfold datumSign
    rw [div_pow, mul_pow, hs, one_mul, ← ofReal_pow, ← ofReal_pow, sq_abs]
    exact div_self (by rw [ofReal_pow]; exact pow_ne_zero _ (ofReal_ne_zero.mpr hc'))
  intro t s
  apply unscale c hc' s _ _ (sign γ)
  have hx (L : X → ℂ) (z : ℂ) : (↑|c|:ℂ)^z * short T L z = T.sum L z := by
    unfold short
    rw [cpow_neg,mul_inv_cancel_left₀ (cpow_ne_zero_iff.mpr (Or.inl hC))]
  rw [hx,hx,show s = (3:ℂ)+t*I by simp [s]]
  exact T.reflected_sum hd t

end
end Next13
namespace ThetaIntegration
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField



open Next13 Filter Asymptotics Function.Periodic
open scoped Manifold
set_option maxHeartbeats 2000000 in
theorem HeatInput.line {M N : ℕ} {a : ℕ → ℂ} (h : Coefficients N a)
    (H : HeatInput h M) :
    ∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
      (wave a ∣[(1 : ℤ)] (mapGL ℝ γ)) z =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * wave a z := by
  have hquad (n : ℕ) : ‖a n‖ ≤ (n : ℝ)^2 := by
    apply (h.bound n).trans
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have ho : a =O[atTop] fun n : ℕ => (n : ℝ) := by
    apply Asymptotics.isBigO_of_le' (c := 1)
    intro n
    simpa using h.bound n
  obtain ⟨hd,_,hq⟩ := Sprint13.analytic a h.zero hquad
  intro γ hγ
  apply Next13.slash a h.zero h.one ho hd hq γ
  intro hc
  have hc0 := Int.natAbs_pos.mpr hc
  letI : NeZero (γ 1 0).natAbs := ⟨hc0.ne'⟩
  have hm : M ∣ (γ 1 0).natAbs := by
    have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    exact Int.ofNat_dvd.mp (by rw [Int.natCast_natAbs]; exact (dvd_abs _ _).mpr h₀)
  have hd := H.level.trans hm
  have h3 := h.h3.trans ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hd)
  let D := Attack02.Table.table hd h.h3
  let V := Table.reflection h D hc H hm
  let T := D.packet hc h3 V
  let B := D.labels (hc := hc) (coef := h) (h3 := h3) (V := V)
  have hg : Attack02.GaussValues B := by
    intro x _
    rfl

  obtain ⟨hl,hr⟩ := Attack02.rawBoth B D.complete D.support hg hd h.mul
  have hv := Weight01.rightValues B (Weight01.raw_to_fourier B _ _ hl)
    (Weight01.raw_to_fourier B _ _ hr)
  have hs : Strip T := fun x => (Table.heat h D hc H hm x).bound
  exact ⟨short T T.L, short T T.R, short_cont T T.L (numerator γ) hc hs (fun t => (hv t).1),
    short_cont T T.R (denominatorPoint γ) hc hs (fun t => (hv t).2), short_FE T hc⟩

end ThetaIntegration





namespace ThetaIntegration
open IdealPoisson DirichletCharacter
open scoped Classical
noncomputable section
variable {N L : ℕ} {a : ℕ → ℂ} (h : Coefficients N a)

def Tiled (L : ℕ) : Prop :=
  ∀ (f : ℕ) [NeZero f] (hf : 0 < f), L ∣ f →
    ∀ (ψ δ : DirichletCharacter ℂ f), ψ.IsPrimitive → (ψ*δ).IsPrimitive →
      (∀ p : ℕ, p.Prime → ¬ p ∣ (2*f) → δ p = if p % 3 = 1 then (1:ℂ) else -1) →
      Nonempty (Tiles (twist a h.bound f hf ψ) (twist a h.bound f hf (ψ*δ)⁻¹)
        (Binary.root f ψ δ))

theorem of_gaussian (H : Tiled h L) (x y : Seed) (hl : L ∣ x.f) (hy : x.Paired y) :
    HeatLaw (profile h x) (profile h y) (x.root y) := by
  obtain ⟨f,hf,χ,hχ⟩ := x
  obtain ⟨g,hg,ψ,hψ⟩ := y
  obtain ⟨e,he⟩ := hy
  change g = f at e
  subst g
  letI : NeZero f := ⟨hf.ne'⟩
  change ∀ n : ℤ, IsUnit (n : ZMod f) →
    χ n * ψ n = if (n : ZMod 3) = 1 then (1 : ℂ) else -1 at he
  let δ := (χ * ψ)⁻¹
  have hd : χ * δ = ψ⁻¹ := by
    unfold δ
    rw [mul_comm χ ψ,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  have hd' : (χ * δ).IsPrimitive := by
    rw [hd,DirichletCharacter.IsPrimitive,conductor_inv]
    exact hψ
  have hsign (p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ 2*f) :
      δ p = if p % 3 = 1 then (1:ℂ) else -1 := by
    have hu : IsUnit (p : ZMod f) := (ZMod.isUnit_iff_coprime ..).mpr
      (hp.coprime_iff_not_dvd.mpr fun hd => hn (dvd_mul_of_dvd_right hd _))
    have hem := he p (by simpa using hu)
    simp only [Int.cast_natCast] at hem
    have heq : (p : ZMod 3) = 1 ↔ p % 3 = 1 := by
      rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,ZMod.val_one]
    unfold δ
    rw [MulChar.inv_apply_eq_inv',MulChar.mul_apply,hem]
    simp only [heq]
    split <;> simp
  obtain ⟨t⟩ := H f hf hl χ δ hχ hd' hsign
  have ht := HeatLaw.of_tiles t
  have hr : Binary.root f χ δ =
      gaussSum χ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar / (Complex.I * f) := by
    unfold Binary.root
    rw [hd]
    have hn : (f:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,Complex.inv_I]
    ring
  rw [hr,hd,inv_inv] at ht
  exact ht

theorem input_of_shells (hl : N^2 ∣ L) (hp : 0 < L)
    (hs : ∀ p : ℕ, p.Prime → p ∣ L → p ∣ N)
    (hg : Tiled h L) : HeatInput h L :=
  ⟨hl,hp,hs,of_gaussian h hg⟩

end
end ThetaIntegration

namespace ThetaIntegration
open MeasureTheory UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField
private theorem no_real (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hu : ∀ e f : K →+* ℝ, e = f) : ∀ e : K →+* ℝ, False := by
  intro e
  haveI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hK }
  have hs : Subsingleton (K ≃ₐ[ℚ] K) := by
    constructor
    intro σ τ
    apply AlgEquiv.ext
    intro x
    apply e.injective
    exact DFunLike.congr_fun (hu (e.comp σ.toRingHom) (e.comp τ.toRingHom)) x
  have h : Nat.card (K ≃ₐ[ℚ] K) ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hs
  rw [IsGalois.card_aut_eq_finrank, hK] at h
  omega

def ImaginaryTiles : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    (∀ e : K →+* ℝ, False) → ∀ N : ℕ, 1 < N → 3 ∣ N →
    ∀ ψ : Ideal (𝓞 K) →* ℂ, (∀ J, ψ J = 0 ↔ ¬ (absNorm J).Coprime N) →
    (∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = 1) →
    IdealPoisson.PrimeLaw ψ N →
    let a := fun n : ℕ => ∑ᶠ I ∈ {I : Ideal (𝓞 K) | absNorm I = n}, ψ I
    ∀ h : Coefficients N a, ∃ m : ℕ, Tiled h (N^m)

def ImaginaryChild : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  (∀ e f : K →+* ℝ, e = f) →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) ∧
      (∃ q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ ∃ A B : Ideal (𝓞 K),
        absNorm A = q ∧ absNorm B = q ∧ ψ A ≠ ψ B) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
    let a := fun n : ℕ => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I
    let F := fun z : ℍ => ∑' n : ℕ, a n * qParam 1 z ^ n
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
        (F ∣[(1 : ℤ)] (mapGL ℝ γ)) z =
          (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * F z


theorem imaginary_child (imag : ImaginaryTiles) : ImaginaryChild := by
    intro K _ _ hK hu N ψ h
    have nr := no_real K hK hu
    obtain ⟨hN,h3,hz,ho,⟨ν,hν,hr⟩,hw,hc⟩ := h
    have hsign (x : 𝓞 K) (hx : x ≠ 0) (h₁ : (N : 𝓞 K) ∣ x - 1) : ψ (span {x}) = 1 := by
      rw [hr x hx h₁,if_neg]
      exact fun ⟨e,_⟩ => nr e
    have hcoef := coefficients K hK N ψ hN h3 hz ho hc

    obtain ⟨m,hm⟩ := imag K hK nr N hN h3 ψ hz hsign hc hcoef
    let M := N^(m+2)
    have H : HeatInput hcoef M := by
      refine input_of_shells hcoef (pow_dvd_pow _ (by omega)) (by unfold M; positivity)
        (fun p hp dvd => hp.dvd_of_dvd_pow dvd) ?_
      intro f _ hf hd
      exact hm f hf ((pow_dvd_pow N (by omega : m ≤ m+2)).trans hd)
    have hM := H.pos
    have hM3 := h3.trans ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans H.level)
    exact ⟨M,hM,hM3,HeatInput.line hcoef H⟩


end ThetaIntegration
theorem ThetaIntegration.tiles : ThetaIntegration.ImaginaryTiles := by
  intro K _ _ hK nr N hN _ ψ hz hr hlaw a h
  exact IdealPoisson.from_ideals hK N hN ψ hlaw IdealPoisson.gauss
    (ImagAttack.weighted_shells hK nr N hN ψ hz hr) h.bound

theorem ThetaIntegration.imag_done : ThetaIntegration.ImaginaryChild :=
  ThetaIntegration.imaginary_child ThetaIntegration.tiles

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact ThetaIntegration.imag_done
