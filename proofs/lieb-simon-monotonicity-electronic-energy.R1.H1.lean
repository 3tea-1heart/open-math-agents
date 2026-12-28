import OMAReductions.R_lieb_simon_monotonicity_electronic_energy_R1
import Mathlib

-- Step lieb-simon-monotonicity-electronic-energy.R1.H1: hypothesis H1 of reduction lieb-simon-monotonicity-electronic-energy.R1
-- Credit: @djinyus
-- The analysis (Coulomb form bound for N electrons on C1 functions of compact support) is copied from the accepted
-- proof of atoms-bind-at-most-one-extra-electron.R1.H1, whose definitions are word for word the same. New here is
-- only the last theorem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/atoms-bind-at-most-one-extra-electron.R1.H1.lean#L38-L1366 (parts)

namespace AtomsBindH1

open OMA.S_lieb_simon_monotonicity_electronic_energy
open scoped BigOperators
open MeasureTheory

open MeasureTheory

/-- Coordinate basis vector in `E3`. -/
noncomputable def eVec (a : Fin 3) : E3 := EuclideanSpace.single a (1 : ℝ)

/-- Volume-preserving equivalence between `E3` and `Fin 3 → ℝ`. -/
noncomputable def e3Equiv : E3 ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

/-- Partial derivative in direction `a` of `φ : E3 → ℂ`. -/
noncomputable def pd (a : Fin 3) (φ : E3 → ℂ) (x : E3) : ℝ := ‖fderiv ℝ φ x (eVec a)‖

/-- `C¹` compactly supported functions have bounded norm and bounded gradient. -/
lemma continuous_hasCompactSupport_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    Continuous (fderiv ℝ f) ∧ HasCompactSupport (fderiv ℝ f) :=
  ⟨hf.continuous_fderiv one_ne_zero, hcs.fderiv ℝ⟩

/-- Integrability of `fun t : ℝ => g t` whose derivative is `g'` with compact support gives
`∫ g' = 0`. -/
lemma integral_deriv_eq_zero_of_compact {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ t : ℝ, R < |t| → g t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith
  have hsupp : Function.support (deriv g) ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro t ht
    by_contra hnot
    have hbig : |R| + 1 < |t| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exact (by linarith [abs_nonneg R] : |R| + 1 < -t).trans_le (neg_le_abs t)
      · exact h2.trans_le (le_abs_self t)
    have hev : g =ᶠ[nhds t] 0 := by
      filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      apply hzero
      have htri : |t| - |u| ≤ |t - u| := by
        have := abs_sub_abs_le_abs_sub t u; linarith
      have : |t - u| = |u - t| := abs_sub_comm t u
      have := le_abs_self R
      linarith
    have : deriv g t = 0 := by
      have := hev.deriv_eq
      simpa using this
    exact ht this
  set M := |R| + 1
  have hcont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hint : IntervalIntegrable (deriv g) volume (-M) M := hcont.intervalIntegrable _ _
  have hftc : ∫ t in (-M)..M, deriv g t = g M - g (-M) :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => (hg.differentiable one_ne_zero) x) hint
  have hgM : g M = 0 := hzero M (by have := le_abs_self R; rw [abs_of_pos (by linarith [abs_nonneg R])]; linarith)
  have hgN : g (-M) = 0 := hzero (-M) (by have := le_abs_self R; rw [abs_neg, abs_of_pos (by linarith [abs_nonneg R])]; linarith)
  rw [hgM, hgN, sub_self] at hftc
  have hset : ∫ t : ℝ, deriv g t = ∫ t in Set.Ioc (-M) M, deriv g t := by
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra hne
    have hmem := hsupp hne
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    simp only [Set.mem_Icc] at hmem
    rcases ht with h1 | h2
    · have : t = -M := by linarith
      subst this
      have hev : g =ᶠ[nhds (-M)] 0 := by
        filter_upwards [Metric.ball_mem_nhds (-M) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
        rw [Metric.mem_ball, Real.dist_eq] at hu
        apply hzero
        have : |u| ≥ M - 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (-M) u
          rw [abs_neg, abs_of_pos (by linarith [abs_nonneg R]), abs_sub_comm] at this
          linarith
        have := le_abs_self R
        linarith
      exact hne (by simpa using hev.deriv_eq)
    · linarith
  rw [hset, ← intervalIntegral.integral_of_le (by linarith [abs_nonneg R])]
  exact hftc

/-- Integration by parts for a single coordinate derivative on `E3` (`C¹_c` function). -/
lemma integral_fderiv_eVec_eq_zero {g : E3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) (a : Fin 3) :
    ∫ x : E3, fderiv ℝ g x (eVec a) = 0 := by
  have hcont : Continuous (fun x : E3 => fderiv ℝ g x (eVec a)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs' : HasCompactSupport (fun x : E3 => fderiv ℝ g x (eVec a)) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hf0 : fderiv ℝ g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
      exact hx (by simp [hf0])
  have hint : Integrable (fun x : E3 => fderiv ℝ g x (eVec a)) volume :=
    hcont.integrable_of_hasCompactSupport hcs'
  -- Transport to `ℝ × (Fin 2 → ℝ)` via `e3Equiv.trans (MeasurableEquiv.piFinSuccAbove ...)`
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let e13 : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) := e3Equiv.trans e1
  let mp : MeasurePreserving e13 (volume : Measure E3) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  let F : ℝ × (Fin 2 → ℝ) → ℝ := fun p => fderiv ℝ g (e13.symm p) (eVec a)
  have heq : ∫ x : E3, fderiv ℝ g x (eVec a) = ∫ p : ℝ × (Fin 2 → ℝ), F p := by
    rw [← mp.integral_comp' (g := F)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F, Function.comp_apply]
    rw [e13.symm_apply_apply x]
  rw [heq]
  have hintF : Integrable F (volume.prod volume) :=
    (mp.integrable_comp_emb e13.measurableEmbedding).mp
      (hint.congr (Filter.Eventually.of_forall fun x => by
        dsimp only [F, Function.comp_apply]; rw [e13.symm_apply_apply x]))
  change ∫ p : ℝ × (Fin 2 → ℝ), F p ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm F hintF]
  have hslice : ∀ y : Fin 2 → ℝ, ∫ t : ℝ, F (t, y) = 0 := by
    intro y
    let γ : ℝ → E3 := fun t => e13.symm (t, y)
    let h : ℝ → ℝ := fun t => g (γ t)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • eVec a := by
      intro t
      ext i
      have hi_eq : (e3Equiv (γ t)) i = (e1.symm (t, y)) i := by
        simp [γ, e13]
      have h0_eq : (e3Equiv (γ 0)) i = (e1.symm (0, y)) i := by
        simp [γ, e13]
      change (e3Equiv (γ t)) i = (e3Equiv (γ 0)) i + t * (eVec a).ofLp i
      rw [hi_eq, h0_eq]
      have hval_t : e1.symm (t, y) i = a.insertNth (α := fun _ => ℝ) t y i := by
        simp [e1]
      have hval_0 : e1.symm (0, y) i = a.insertNth (α := fun _ => ℝ) (0 : ℝ) y i := by
        simp [e1]
      rw [hval_t, hval_0]
      have hev : (eVec a).ofLp i = if i = a then (1 : ℝ) else 0 := by
        simp [eVec, PiLp.single_apply]
      rw [hev]
      by_cases hi : i = a
      · subst hi; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hγ_cd : ContDiff ℝ 1 γ := by
      have : γ = fun t => γ 0 + t • eVec a := funext hγ_eq
      rw [this]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hh_cd : ContDiff ℝ 1 h := hg.comp hγ_cd
    have hh_cs : HasCompactSupport h := by
      obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : E3)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ) (R + ‖γ 0‖)) fun t ht => ?_
      by_contra hnot
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hnot
      have hne : g (γ t) ≠ 0 := ht
      have hmem : γ t ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport g hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hnorm : ‖t • eVec a‖ = |t| := by
        rw [norm_smul, Real.norm_eq_abs, show ‖eVec a‖ = 1 by
          simp [eVec]]
        simp
      have htri : |t| - ‖γ 0‖ ≤ ‖γ t‖ := by
        rw [hγ_eq t, ← hnorm]
        have := norm_sub_norm_le (t • eVec a) (-γ 0)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith
    have hderiv : ∀ t : ℝ, deriv h t = F (t, y) := by
      intro t
      have hdγ : HasDerivAt γ (eVec a) t := by
        have : γ = fun u => γ 0 + u • eVec a := funext hγ_eq
        rw [this]
        simpa using (hasDerivAt_id t).smul_const (eVec a) |>.const_add (γ 0)
      have hdg : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
        (hg.differentiable one_ne_zero (γ t)).hasFDerivAt
      exact (hdg.comp_hasDerivAt t hdγ).deriv
    have hfun : (fun t : ℝ => F (t, y)) = deriv h := funext fun t => (hderiv t).symm
    rw [hfun]
    exact integral_deriv_eq_zero_of_compact hh_cd hh_cs
  simp [hslice]

/-- Regularized Coulomb Hardy inequality in `ℝ³`:
for any `C¹_c` `φ : E3 → ℂ` and any `ε > 0`,
`∫ ‖φ x‖² / √(‖x‖² + ε²) ≤ ∫ ‖φ x‖ * √(∑_a ‖∂_a φ x‖²)`. -/
lemma reg_coulomb_bound {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ≤
      ∫ x : E3, ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) := by
  let r : E3 → ℝ := fun x => Real.sqrt (‖x‖ ^ 2 + ε ^ 2)
  have hr_pos : ∀ x : E3, 0 < r x := fun x => Real.sqrt_pos.mpr (by positivity)
  have hnorm_sq_cd : ContDiff ℝ 1 (fun x : E3 => ‖φ x‖ ^ 2) := by
    have : (fun x : E3 => ‖φ x‖ ^ 2) = fun x => (φ x).re ^ 2 + (φ x).im ^ 2 := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]
    have hre : ContDiff ℝ 1 (fun x => (φ x).re) := Complex.reCLM.contDiff.comp hφ
    have him : ContDiff ℝ 1 (fun x => (φ x).im) := Complex.imCLM.contDiff.comp hφ
    exact (hre.pow 2).add (him.pow 2)
  have hr_cd : ContDiff ℝ 1 r := by
    have hns : ContDiff ℝ 1 (fun x : E3 => ‖x‖ ^ 2 + ε ^ 2) := by
      have : (fun x : E3 => ‖x‖ ^ 2 + ε ^ 2) = fun x => (∑ a : Fin 3, (x a) ^ 2) + ε ^ 2 := by
        ext x; rw [EuclideanSpace.real_norm_sq_eq]
      rw [this]
      exact (ContDiff.sum fun a _ =>
        ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.pow 2)).add contDiff_const
    exact hns.sqrt fun x => by positivity
  have hcoord_cd : ∀ a : Fin 3, ContDiff ℝ 1 (fun x : E3 => x a / r x * ‖φ x‖ ^ 2) := fun a =>
    (((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.div hr_cd (fun x => (hr_pos x).ne')).mul hnorm_sq_cd)
  have hcoord_cs : ∀ a : Fin 3, HasCompactSupport (fun x : E3 => x a / r x * ‖φ x‖ ^ 2) := by
    intro a
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
    apply subset_tsupport φ
    intro h0; apply hx; simp [h0]
  have hsum_zero : ∑ a : Fin 3, ∫ x : E3, fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a) = 0 :=
    Finset.sum_eq_zero fun a _ => integral_fderiv_eVec_eq_zero (hcoord_cd a) (hcoord_cs a) a
  have hint_a : ∀ a : Fin 3, Integrable (fun x : E3 => fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a)) volume :=
    fun a => ((hcoord_cd a).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcoord_cs a).isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  rw [← integral_finsetSum _ (fun a _ => hint_a a)] at hsum_zero
  -- Compute partial derivative of `y a / r y * ‖φ y‖²` via 1D derivative along `t ↦ x + t • eVec a`
  have hpd_formula : ∀ (x : E3) (a : Fin 3),
      fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a) =
        (1 / r x - (x a) ^ 2 / r x ^ 3) * ‖φ x‖ ^ 2 +
        (x a / r x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re + (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
    intro x a
    let γ : ℝ → E3 := fun t => x + t • eVec a
    have hγ0 : γ 0 = x := by simp [γ]
    have hdγ : HasDerivAt γ (eVec a) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec a)).const_add x
    have hline_coord : ∀ t : ℝ, (γ t) a = x a + t := by
      intro t; simp [γ, eVec]
    have hline_other : ∀ (t : ℝ) (b : Fin 3), b ≠ a → (γ t) b = x b := by
      intro t b hb; simp [γ, eVec, hb]
    have hline_ns : ∀ t : ℝ, ‖γ t‖ ^ 2 + ε ^ 2 = (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * t + t ^ 2 := by
      intro t
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun b => ((γ t) b) ^ 2) (Finset.mem_univ a),
        ← Finset.add_sum_erase Finset.univ (fun b => (x b) ^ 2) (Finset.mem_univ a)]
      have hrest : ∑ b ∈ Finset.univ.erase a, ((γ t) b) ^ 2 = ∑ b ∈ Finset.univ.erase a, (x b) ^ 2 :=
        Finset.sum_congr rfl fun b hb => by rw [hline_other t b (Finset.ne_of_mem_erase hb)]
      rw [hrest, hline_coord t]
      ring
    have hdr_line : HasDerivAt (fun t : ℝ => r (γ t)) (x a / r x) 0 := by
      have hpoly : HasDerivAt (fun t : ℝ => (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * t + t ^ 2) (2 * x a) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * t) (2 * x a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x a)).const_add (‖x‖ ^ 2 + ε ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
        have h12 := HasDerivAt.add h1 h2
        simpa [Pi.add_def] using h12
      have hpos0 : (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * (0 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by
        simpa using (by positivity : ‖x‖ ^ 2 + ε ^ 2 ≠ 0)
      have hcomp := (Real.hasDerivAt_sqrt hpos0).comp (0 : ℝ) hpoly
      have hval : 1 / (2 * Real.sqrt ((‖x‖ ^ 2 + ε ^ 2) + 2 * x a * 0 + 0 ^ 2)) * (2 * x a) = x a / r x := by
        have hr0 : Real.sqrt ((‖x‖ ^ 2 + ε ^ 2) + 2 * x a * 0 + 0 ^ 2) = r x := by simp [r]
        rw [hr0]; field_simp [(hr_pos x).ne']
      rw [hval] at hcomp
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [r, hline_ns t])
    have hq_line : HasDerivAt (fun t : ℝ => (γ t) a / r (γ t)) (1 / r x - (x a) ^ 2 / r x ^ 3) 0 := by
      have hc : HasDerivAt (fun t : ℝ => (γ t) a) 1 0 := by
        have := (hasDerivAt_id (0 : ℝ)).const_add (x a)
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hline_coord)
      have hdiv := hc.div hdr_line (by rw [hγ0]; exact (hr_pos x).ne')
      rw [hγ0] at hdiv
      refine hdiv.congr_deriv ?_
      have hrne : r x ≠ 0 := (hr_pos x).ne'
      field_simp [hrne]
    have hdφ_line : HasDerivAt (fun t : ℝ => φ (γ t)) (fderiv ℝ φ x (eVec a)) 0 := by
      have hf := (hφ.differentiable one_ne_zero x).hasFDerivAt
      rw [← hγ0] at hf
      simpa [Function.comp_def, hγ0] using hf.comp_hasDerivAt 0 hdγ
    have hre_line : HasDerivAt (fun t : ℝ => (φ (γ t)).re) (fderiv ℝ φ x (eVec a)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdφ_line
    have him_line : HasDerivAt (fun t : ℝ => (φ (γ t)).im) (fderiv ℝ φ x (eVec a)).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hdφ_line
    have hns_line : HasDerivAt (fun t : ℝ => ‖φ (γ t)‖ ^ 2)
        (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re + (φ x).im * (fderiv ℝ φ x (eVec a)).im)) 0 := by
      have h1 := ((hre_line.pow 2).add (him_line.pow 2))
      have heq_f : (fun t : ℝ => ‖φ (γ t)‖ ^ 2) = fun t => (φ (γ t)).re ^ 2 + (φ (γ t)).im ^ 2 := by
        ext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h1' := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => congrFun heq_f t)
      rw [hγ0] at h1'
      refine h1'.congr_deriv ?_
      ring
    have hprod_line := hq_line.mul hns_line
    have hlhs_line : HasDerivAt (fun t : ℝ => (γ t) a / r (γ t) * ‖φ (γ t)‖ ^ 2)
        (fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a)) 0 := by
      have hf := ((hcoord_cd a).differentiable one_ne_zero x).hasFDerivAt
      rw [← hγ0] at hf
      simpa [Function.comp_def, hγ0] using hf.comp_hasDerivAt 0 hdγ
    have heq_d := hlhs_line.unique hprod_line
    rw [hγ0] at heq_d
    rw [heq_d]
  have hpointwise : ∀ x : E3,
      2 * (‖φ x‖ ^ 2 / r x) - 2 * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
        ∑ a : Fin 3, fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a) := by
    intro x
    simp_rw [hpd_formula x]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdiv_r : ∑ a : Fin 3, (1 / r x - (x a) ^ 2 / r x ^ 3) =
        (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / r x ^ 3 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
      have hrsq : r x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [(hr_pos x).ne']
      push_cast
      linarith
    have hdiv_ge : 2 / r x ≤ (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / r x ^ 3 := by
      rw [div_le_div_iff₀ (hr_pos x) (by positivity)]
      have hrsq : r x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hr3 : r x ^ 3 = r x * r x ^ 2 := by ring
      rw [hr3, hrsq]
      nlinarith [sq_nonneg ε, hr_pos x]
    have hcs_term : -2 * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
        ∑ a : Fin 3, (x a / r x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
      have habs : |∑ a : Fin 3, (x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)| ≤
          ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) := by
        calc |∑ a : Fin 3, (x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
              (φ x).im * (fderiv ℝ φ x (eVec a)).im)|
            ≤ ∑ a : Fin 3, |(x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
              (φ x).im * (fderiv ℝ φ x (eVec a)).im)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin 3, (|x a| / r x) * (‖φ x‖ * pd a φ x) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_div, abs_of_pos (hr_pos x)]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hreim : ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
                  (φ x).im * (fderiv ℝ φ x (eVec a)).im) =
                  ((starRingEnd ℂ (φ x)) * fderiv ℝ φ x (eVec a)).re := by
                simp [Complex.mul_re]
              rw [hreim]
              calc |((starRingEnd ℂ (φ x)) * fderiv ℝ φ x (eVec a)).re|
                  ≤ ‖(starRingEnd ℂ (φ x)) * fderiv ℝ φ x (eVec a)‖ := Complex.abs_re_le_norm _
                _ = ‖φ x‖ * pd a φ x := by rw [norm_mul, Complex.norm_conj]; rfl
          _ = (‖φ x‖ / r x) * ∑ a : Fin 3, |x a| * pd a φ x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ ≤ (‖φ x‖ / r x) * (Real.sqrt (∑ a : Fin 3, (x a) ^ 2) *
                Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
                (fun a => |x a|) (fun a => pd a φ x)
              simpa [sq_abs] using this
          _ ≤ (‖φ x‖ / r x) * (r x * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              rw [← EuclideanSpace.real_norm_sq_eq]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          _ = ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) := by
              field_simp [(hr_pos x).ne']
      have hfactor : ∑ a : Fin 3, (x a / r x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) =
          2 * ∑ a : Fin 3, (x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
            (φ x).im * (fderiv ℝ φ x (eVec a)).im) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor]
      linarith [(abs_le.mp habs).1]
    rw [hdiv_r]
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖φ x‖)
    have h2eq : 2 * (‖φ x‖ ^ 2 / r x) = 2 / r x * ‖φ x‖ ^ 2 := by ring
    linarith [hmul, hcs_term, h2eq]
  have hint_lhs1 : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / r x) volume :=
    ((hnorm_sq_cd.continuous).div hr_cd.continuous (fun x => (hr_pos x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0]))
  have hint_lhs2 : Integrable (fun x : E3 => ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) volume := by
    refine (hφ.continuous.norm.mul (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun a _ => ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2))).integrable_of_hasCompactSupport ?_
    exact hcs.norm.mul_right
  have hint_sum := integrable_finsetSum Finset.univ (fun a _ => hint_a a)
  have hle := integral_mono ((hint_lhs1.const_mul 2).sub (hint_lhs2.const_mul 2)) hint_sum hpointwise
  change ∫ x : E3, 2 * (‖φ x‖ ^ 2 / r x) - 2 * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
    ∫ a : E3, ∑ i : Fin 3, fderiv ℝ (fun y : E3 => y i / r y * ‖φ y‖ ^ 2) a (eVec i) at hle
  rw [hsum_zero, integral_sub (hint_lhs1.const_mul 2) (hint_lhs2.const_mul 2),
    integral_const_mul, integral_const_mul] at hle
  change ∫ x : E3, ‖φ x‖ ^ 2 / r x ≤ ∫ x : E3, ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)
  linarith

/-- Sharp Coulomb energy bound and integrability of `‖φ x‖² / ‖x‖` for any `C¹_c` `φ : E3 → ℂ`. -/
lemma coulomb_energy_lower_and_integrable {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) {Z : ℝ} (hZ : 0 ≤ Z) :
    Integrable (fun x : E3 => ‖φ x‖ ^ 2 / ‖x‖) volume ∧
      Z * ∫ x : E3, ‖φ x‖ ^ 2 / ‖x‖ ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (Z ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
  have hint_grad : Integrable (fun x : E3 => ∑ a : Fin 3, pd a φ x ^ 2) volume :=
    (continuous_finsetSum _ fun a _ =>
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot |>.fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  have hint_n2 : Integrable (fun x : E3 => ‖φ x‖ ^ 2) volume :=
    (hφ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0]))
  have hint_cross : Integrable (fun x : E3 => ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) volume :=
    (hφ.continuous.norm.mul (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun a _ => ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2))).integrable_of_hasCompactSupport
      hcs.norm.mul_right
  have hamgm : ∀ x : E3,
      Z * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
        (1 / 2 : ℝ) * (∑ a : Fin 3, pd a φ x ^ 2) + (Z ^ 2 / 2) * ‖φ x‖ ^ 2 := by
    intro x
    set g := Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)
    have hgsq : g ^ 2 = ∑ a : Fin 3, pd a φ x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (g - Z * ‖φ x‖)]
  let B : ℝ := (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
    (Z ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2)
  let B1 : ℝ := (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
    (1 / 2 : ℝ) * (∫ x : E3, ‖φ x‖ ^ 2)
  have hbound_eps : ∀ (ε c : ℝ), 0 < ε → 0 ≤ c →
      c * ∫ x : E3, ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (c ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
    intro ε c hε hc
    have h1 := reg_coulomb_bound hφ hcs hε
    have h2 : c * ∫ x : E3, ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (c ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_grad.const_mul _) (hint_n2.const_mul _)]
      refine integral_mono (hint_cross.const_mul c) ((hint_grad.const_mul _).add (hint_n2.const_mul _)) fun x => ?_
      set g := Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)
      have hgsq : g ^ 2 = ∑ a : Fin 3, pd a φ x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith [sq_nonneg (g - c * ‖φ x‖)]
    exact (mul_le_mul_of_nonneg_left h1 hc).trans h2
  -- Monotone convergence along ε_k = 1 / (k + 1)
  let fn : ℕ → E3 → ENNReal := fun k x =>
    ENNReal.ofReal (‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2))
  have hmeas_fn : ∀ k, Measurable (fn k) := fun k =>
    (((hφ.continuous.norm.pow 2).div
      (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const))
      (fun x => (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
          (pow_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) 2))).ne')).measurable).ennreal_ofReal
  have hmono_fn : Monotone fn := by
    intro j k hjk x
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    have hle : (1 / ((k + 1 : ℕ) : ℝ)) ≤ (1 / ((j + 1 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
    nlinarith [sq_nonneg (1 / ((j + 1 : ℕ) : ℝ)), show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
  have hsup_eq : ∀ x : E3, x ≠ 0 → ⨆ k, fn k x = ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) := by
    intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    apply le_antisymm
    · refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
      apply div_le_div_of_nonneg_left (sq_nonneg _) hxpos
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq hxpos.le).symm
        _ ≤ Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (1 / ((k + 1 : ℕ) : ℝ))])
    · have htend : Filter.Tendsto (fun k : ℕ => ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2))
          Filter.atTop (nhds (‖φ x‖ ^ 2 / ‖x‖)) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 / ((k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
          simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Filter.Tendsto (fun k : ℕ => Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2))
            Filter.atTop (nhds (Real.sqrt (‖x‖ ^ 2 + 0 ^ 2))) :=
          (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (h0.pow 2))
        have hsqne : Real.sqrt (‖x‖ ^ 2 + 0 ^ 2) ≠ 0 := by
          simpa [Real.sqrt_sq hxpos.le] using hxpos.ne'
        simpa [Pi.div_def, Real.sqrt_sq hxpos.le] using tendsto_const_nhds.div h1 hsqne
      have htendE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
      exact le_of_tendsto htendE (Filter.Eventually.of_forall fun k => le_iSup (fun k => fn k x) k)
  have hzero_null : (volume : Measure E3) {0} = 0 := MeasureTheory.measure_singleton (0 : E3)
  have hae_sup : (fun x => ⨆ k, fn k x) =ᵐ[volume] fun x => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (fun x hx => ?_) hzero_null
    by_contra hne
    exact hx (hsup_eq x hne)
  have hlint_eq : ∫⁻ x : E3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) = ⨆ k, ∫⁻ x : E3, fn k x := by
    rw [← lintegral_congr_ae hae_sup, lintegral_iSup hmeas_fn hmono_fn]
  have hlint_le : ∀ (c : ℝ), 0 ≤ c →
      ENNReal.ofReal c * ∫⁻ x : E3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (c ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2)) := by
    intro c hc
    rw [hlint_eq, ENNReal.mul_iSup]
    refine iSup_le fun k => ?_
    have hint_k : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2)) volume :=
      ((hφ.continuous.norm.pow 2).div
        (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const))
        (fun x => (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
            (pow_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) 2))).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
          subset_tsupport φ fun h0 => hx (by simp [h0]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
        (Filter.Eventually.of_forall fun x => by positivity),
      ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hbound_eps (1 / ((k + 1 : ℕ) : ℝ)) c (by positivity) hc)
  have hfin : ∫⁻ x : E3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) < ⊤ := by
    have h1 := hlint_le 1 zero_le_one
    simp only [ENNReal.ofReal_one, one_mul] at h1
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hmeas_q : AEStronglyMeasurable (fun x : E3 => ‖φ x‖ ^ 2 / ‖x‖) volume :=
    ((hφ.continuous.norm.pow 2).measurable.div continuous_norm.measurable).aestronglyMeasurable
  have hint_q : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / ‖x‖) volume := by
    refine ⟨hmeas_q, ?_⟩
    have : (fun x : E3 => ‖‖φ x‖ ^ 2 / ‖x‖‖ₑ) = fun x => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) := by
      ext x; exact Real.enorm_eq_ofReal (by positivity)
    rw [hasFiniteIntegral_def, this]
    exact hfin
  refine ⟨hint_q, ?_⟩
  have hZle := hlint_le Z hZ
  rw [← ofReal_integral_eq_lintegral_ofReal hint_q (Filter.Eventually.of_forall fun x => by positivity),
    ← ENNReal.ofReal_mul hZ] at hZle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hZle

/-- Directional derivative along a straight line `t ↦ x + t • v` at `t = 0`. -/
lemma hasDerivAt_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) (x v : E) :
    HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
    have h0 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h0
    exact h0.const_add x
  have hf : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hg.differentiable one_ne_zero x).hasFDerivAt
  exact hf.comp_hasDerivAt (0 : ℝ) hd

/-- Regularized 3D Hardy inequality: for any `C¹_c` `φ : E3 → ℂ` and `ε > 0`,
`∫ ‖φ x‖² / (‖x‖² + ε²) ≤ 4 * ∫ ∑_a ‖∂_a φ x‖²`. -/
lemma coulomb_shift_bound {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (y : E3) {Z : ℝ} (hZ : 0 ≤ Z) :
    Integrable (fun x : E3 => ‖φ x‖ ^ 2 / dist x y) volume ∧
      Z * ∫ x : E3, ‖φ x‖ ^ 2 / dist x y ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (Z ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
  let ψ : E3 → ℂ := fun x => φ (x + y)
  have hψ_cd : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψ_cs : HasCompactSupport ψ := hcs.comp_homeomorph (Homeomorph.addRight y)
  have ⟨hint, hbd⟩ := coulomb_energy_lower_and_integrable hψ_cd hψ_cs hZ
  let ey : E3 ≃ᵐ E3 := MeasurableEquiv.addRight y
  have hmp : MeasurePreserving ey volume volume :=
    MeasureTheory.measurePreserving_add_right volume y
  have hdist : ∀ x : E3, dist (x + y) y = ‖x‖ := fun x => by
    rw [dist_eq_norm, add_sub_cancel_right]
  have hint' : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / dist x y) volume := by
    have hcongr : Integrable (fun x : E3 => ‖φ (ey x)‖ ^ 2 / dist (ey x) y) volume :=
      hint.congr (Filter.Eventually.of_forall fun x => by
        change ‖φ (x + y)‖ ^ 2 / ‖x‖ = ‖φ (x + y)‖ ^ 2 / dist (x + y) y
        rw [hdist])
    exact (hmp.integrable_comp_emb ey.measurableEmbedding).mp hcongr
  have hI1 : ∫ x : E3, ‖ψ x‖ ^ 2 / ‖x‖ = ∫ x : E3, ‖φ x‖ ^ 2 / dist x y := by
    rw [← hmp.integral_comp' (g := fun x : E3 => ‖φ x‖ ^ 2 / dist x y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change ‖φ (x + y)‖ ^ 2 / ‖x‖ = ‖φ (x + y)‖ ^ 2 / dist (x + y) y
      rw [hdist])
  have hI2 : ∫ x : E3, ∑ a : Fin 3, pd a ψ x ^ 2 = ∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2 := by
    rw [← hmp.integral_comp' (g := fun x : E3 => ∑ a : Fin 3, pd a φ x ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ∑ a : Fin 3, pd a ψ x ^ 2 = ∑ a : Fin 3, pd a φ (x + y) ^ 2
    refine Finset.sum_congr rfl fun a _ => ?_
    have hf : fderiv ℝ ψ x = fderiv ℝ φ (x + y) := by
      have h1 := ((hφ.differentiable one_ne_zero (x + y)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).add_const y)
      simpa [ψ, Function.comp_def] using h1.fderiv
    simp [pd, hf]
  have hI3 : ∫ x : E3, ‖ψ x‖ ^ 2 = ∫ x : E3, ‖φ x‖ ^ 2 := by
    rw [← hmp.integral_comp' (g := fun x : E3 => ‖φ x‖ ^ 2)]
    rfl
  rw [hI1, hI2, hI3] at hbd
  exact ⟨hint', hbd⟩

/-- Unit-mass `C¹_c` bump function supported in the closed unit ball of `E3`. -/
noncomputable def npd {N : ℕ} (i : Fin N) (a : Fin 3) (h : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℝ :=
  ‖fderiv ℝ h x (Pi.single i (eVec a))‖

/-- Slice derivative agrees with electron-`i` partial derivative. -/
lemma fderiv_insertNth {n : ℕ} (i : Fin (n + 1)) (a : Fin 3)
    {h : (Fin (n + 1) → E3) → ℂ} (hh : ContDiff ℝ 1 h)
    (x' : Fin n → E3) (y : E3) :
    fderiv ℝ (fun z : E3 => h (i.insertNth z x')) y (eVec a) =
      fderiv ℝ h (i.insertNth y x') (Pi.single i (eVec a)) := by
  let L : E3 → (Fin (n + 1) → E3) := fun z => i.insertNth z x'
  have hL : HasFDerivAt L (ContinuousLinearMap.pi fun j =>
      if j = i then ContinuousLinearMap.id ℝ E3 else 0) y := by
    rw [hasFDerivAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj
      have hfun : (fun z : E3 => L z j) = id := by ext z; simp [L, Fin.insertNth_apply_same]
      rw [hfun, if_pos rfl]; exact (ContinuousLinearMap.id ℝ E3).hasFDerivAt
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [L, Fin.insertNth_apply_succAbove, Fin.succAbove_ne] using
        (hasFDerivAt_const (x' k) y)
  have hcomp := (hh.differentiable one_ne_zero (L y)).hasFDerivAt.comp y hL
  have hval := congrArg (fun T => T (eVec a)) hcomp.fderiv
  simp only [ContinuousLinearMap.comp_apply] at hval
  have heq : (ContinuousLinearMap.pi fun j =>
      if j = i then ContinuousLinearMap.id ℝ E3 else 0) (eVec a) =
      Pi.single i (eVec a) := by
    ext j
    simp only [ContinuousLinearMap.pi_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [heq] at hval
  exact hval

/-- Slice `C¹_c` properties for electron `i`. -/
lemma slice_cd_cs {n : ℕ} (i : Fin (n + 1)) {h : (Fin (n + 1) → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) (x' : Fin n → E3) :
    ContDiff ℝ 1 (fun z : E3 => h (i.insertNth z x')) ∧
      HasCompactSupport (fun z : E3 => h (i.insertNth z x')) := by
  have hL_cd : ContDiff ℝ 1 (fun z : E3 => (i.insertNth z x' : Fin (n + 1) → E3)) := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = i
    · rw [hj]
      have hfun : (fun z : E3 => (i.insertNth z x' : Fin (n + 1) → E3) i) = id := by
        ext z; simp [Fin.insertNth_apply_same]
      rw [hfun]; exact contDiff_id
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [Fin.insertNth_apply_succAbove] using contDiff_const
  refine ⟨hh.comp hL_cd, ?_⟩
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Fin (n + 1) → E3)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun z hz => ?_
  have hmem := hR (subset_tsupport h hz)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  calc ‖z‖ = ‖(i.insertNth z x' : Fin (n + 1) → E3) i‖ := by simp [Fin.insertNth_apply_same]
    _ ≤ ‖(i.insertNth z x' : Fin (n + 1) → E3)‖ := norm_le_pi_norm (i.insertNth z x' : Fin (n + 1) → E3) i
    _ ≤ R := hmem

/-- Integrability of `‖h x‖²` and `∑_a npd i a h x ^ 2` for `C¹_c` `h`. -/
lemma integrable_norm_sq_and_grad {N : ℕ} {h : (Fin N → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) :
    Integrable (fun x => ‖h x‖ ^ 2) volume ∧
      ∀ i : Fin N, Integrable (fun x => ∑ a : Fin 3, npd i a h x ^ 2) volume := by
  refine ⟨(hh.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
      subset_tsupport h fun h0 => hx (by simp [h0])), fun i => ?_⟩
  exact (continuous_finsetSum _ fun a _ =>
    ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hf0 : fderiv ℝ h x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
      exact hx (by simp [hf0]))

/-- `N`-electron Fubini Coulomb bound: for any `C¹_c` `h`, `i : Fin N`, `Z ≥ 0`,
`‖h x‖² / ‖x i‖` is integrable and satisfies the sharp bound. -/
lemma piFinSuccAbove_symm_eq {n : ℕ} (i : Fin (n + 1)) (y : E3) (x' : Fin n → E3) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i).symm (y, x') = i.insertNth y x' := by
  ext j; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma n_electron_nucleus_bound {N : ℕ} (i : Fin N) {h : (Fin N → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) {Z : ℝ} (hZ : 0 ≤ Z) :
    Integrable (fun x : Fin N → E3 => ‖h x‖ ^ 2 / ‖x i‖) volume ∧
      Z * ∫ x : Fin N → E3, ‖h x‖ ^ 2 / ‖x i‖ ≤
        (1 / 2 : ℝ) * (∫ x : Fin N → E3, ∑ a : Fin 3, npd i a h x ^ 2) +
          (Z ^ 2 / 2) * (∫ x : Fin N → E3, ‖h x‖ ^ 2) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    let mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    have ⟨hint_n2, hint_g_all⟩ := integrable_norm_sq_and_grad hh hcs
    have hint_g := hint_g_all i
    have hint_g_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ∑ a : Fin 3, npd i a h (e.symm p) ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_g.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have hint_n2_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ‖h (e.symm p)‖ ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_n2.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have hslice_bd : ∀ x' : Fin n → E3,
        Integrable (fun y : E3 => ‖h (i.insertNth y x')‖ ^ 2 / ‖y‖) volume ∧
        Z * ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2 / ‖y‖ ≤
          (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
            (Z ^ 2 / 2) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2) := by
      intro x'
      obtain ⟨hcd, hcs'⟩ := slice_cd_cs i hh hcs x'
      obtain ⟨hi, hb⟩ := coulomb_energy_lower_and_integrable hcd hcs' hZ
      have heq_pd : ∀ y : E3, ∑ a : Fin 3, pd a (fun z => h (i.insertNth z x')) y ^ 2 =
          ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 := fun y =>
        Finset.sum_congr rfl fun a _ => by simp [pd, npd, fderiv_insertNth i a hh x' y]
      simp_rw [heq_pd] at hb
      exact ⟨hi, hb⟩
    let F : E3 × (Fin n → E3) → ℝ := fun p => ‖h (e.symm p)‖ ^ 2 / ‖p.1‖
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
      (((hh.continuous.comp (by
          have : Continuous (e.symm : E3 × (Fin n → E3) → (Fin (n + 1) → E3)) :=
            continuous_pi fun j => by
              by_cases hj : j = i
              · subst hj; simpa [e, Fin.insertNth_apply_same] using continuous_fst
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
                have hfun : (fun p : E3 × (Fin n → E3) => e.symm p (i.succAbove k)) = fun p => p.2 k := by
                  ext p; simp [e, Fin.insertNth_apply_succAbove]
                rw [hfun]; exact (continuous_apply k).comp continuous_snd
          exact this)).norm.pow 2).measurable.div
        (continuous_norm.comp continuous_fst).measurable).aestronglyMeasurable
    have hF_lint_le : ∀ (c : ℝ), 0 ≤ c →
        ENNReal.ofReal c * ∫⁻ p : E3 × (Fin n → E3), ENNReal.ofReal (F p) ∂(volume.prod volume) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
            (c ^ 2 / 2) * (∫ x, ‖h x‖ ^ 2)) := by
      intro c hc
      rw [MeasureTheory.lintegral_prod_symm _ hF_meas.aemeasurable.ennreal_ofReal,
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      · have hslice_c : ∀ x' : Fin n → E3,
            ENNReal.ofReal c * ∫⁻ y : E3, ENNReal.ofReal (F (y, x')) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
                (c ^ 2 / 2) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2)) := by
          intro x'
          obtain ⟨hcd, hcs'⟩ := slice_cd_cs i hh hcs x'
          obtain ⟨hi, hb⟩ := coulomb_energy_lower_and_integrable hcd hcs' hc
          have heq_pd : ∀ y : E3, ∑ a : Fin 3, pd a (fun z => h (i.insertNth z x')) y ^ 2 =
              ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 := fun y =>
            Finset.sum_congr rfl fun a _ => by simp [pd, npd, fderiv_insertNth i a hh x' y]
          simp_rw [heq_pd] at hb
          have hFeq : (fun y : E3 => F (y, x')) = fun y => ‖h (i.insertNth y x')‖ ^ 2 / ‖y‖ := by
            ext y; dsimp only [F, e]; rw [piFinSuccAbove_symm_eq i]
          change ENNReal.ofReal c * ∫⁻ y : E3, ENNReal.ofReal ((fun y : E3 => F (y, x')) y) ≤ _
          rw [hFeq, ← ofReal_integral_eq_lintegral_ofReal hi
            (Filter.Eventually.of_forall fun _ => by positivity), ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal hb
        have hstep1 := lintegral_mono (μ := volume) hslice_c
        let Rfun : (Fin n → E3) → ℝ := fun x' =>
          (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
            (c ^ 2 / 2) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2)
        have hR_int : Integrable Rfun volume := by
          have h1 := (hint_g_prod.integral_prod_right).const_mul (1 / 2 : ℝ)
          have h2 := (hint_n2_prod.integral_prod_right).const_mul (c ^ 2 / 2)
          exact (h1.add h2).congr (Filter.Eventually.of_forall fun x' => by
            change (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2) +
              (c ^ 2 / 2) * (∫ y : E3, ‖h (e.symm (y, x'))‖ ^ 2) = Rfun x'
            dsimp only [Rfun, e]; simp only [piFinSuccAbove_symm_eq i])
        have hR_eq : ∫ x', Rfun x' =
            (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
              (c ^ 2 / 2) * (∫ x, ‖h x‖ ^ 2) := by
          dsimp only [Rfun]
          have h1_int : Integrable (fun x' => (1 / 2 : ℝ) * ∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) volume :=
            (hint_g_prod.integral_prod_right.const_mul (1 / 2 : ℝ)).congr
              (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
          have h2_int : Integrable (fun x' => (c ^ 2 / 2) * ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2) volume :=
            (hint_n2_prod.integral_prod_right.const_mul (c ^ 2 / 2)).congr
              (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
          rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
          have hA : ∫ x', ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 =
              ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 := by
            have : (fun x' => ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) =
                fun x' => ∫ y, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2 := by
              ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
            rw [this, ← MeasureTheory.integral_prod_symm _ hint_g_prod,
              ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
          have hB : ∫ x', ∫ y, ‖h (i.insertNth y x')‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
            have : (fun x' => ∫ y, ‖h (i.insertNth y x')‖ ^ 2) =
                fun x' => ∫ y, ‖h (e.symm (y, x'))‖ ^ 2 := by
              ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
            rw [this, ← MeasureTheory.integral_prod_symm _ hint_n2_prod,
              ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
          rw [hA, hB]
        calc ∫⁻ x', ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (F (y, x'))
            ≤ ∫⁻ x', ENNReal.ofReal (Rfun x') := hstep1
          _ = ENNReal.ofReal (∫ x', Rfun x') :=
              (ofReal_integral_eq_lintegral_ofReal hR_int (Filter.Eventually.of_forall fun x' => by
                dsimp only [Rfun]
                have ha : 0 ≤ ∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 :=
                  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hb : 0 ≤ ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2 :=
                  integral_nonneg fun _ => sq_nonneg _
                positivity)).symm
          _ = _ := by rw [hR_eq]
    have hF_fin : ∫⁻ p : E3 × (Fin n → E3), ENNReal.ofReal (F p) ∂(volume.prod volume) < ⊤ := by
      have h1 := hF_lint_le 1 zero_le_one
      simp only [ENNReal.ofReal_one, one_mul] at h1
      exact h1.trans_lt ENNReal.ofReal_lt_top
    have hF_int : Integrable F (volume.prod volume) := by
      refine ⟨hF_meas, ?_⟩
      have : (fun p => ‖F p‖ₑ) = fun p => ENNReal.ofReal (F p) := by
        ext p; exact Real.enorm_eq_ofReal (by dsimp only [F]; positivity)
      rw [hasFiniteIntegral_def, this]; exact hF_fin
    have hint_out : Integrable (fun x : Fin (n + 1) → E3 => ‖h x‖ ^ 2 / ‖x i‖) volume :=
      ((mp.integrable_comp_emb e.measurableEmbedding).mpr hF_int).congr
        (Filter.Eventually.of_forall fun x => by
          dsimp only [F, Function.comp_apply]
          rw [e.symm_apply_apply x]
          simp)
    refine ⟨hint_out, ?_⟩
    have hZle := hF_lint_le Z hZ
    have hFeq_int : ∫ p : E3 × (Fin n → E3), F p ∂(volume.prod volume) =
        ∫ x : Fin (n + 1) → E3, ‖h x‖ ^ 2 / ‖x i‖ := by
      rw [← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp' (g := F)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [F, Function.comp_apply]; rw [e.symm_apply_apply x]; simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall fun _ => by dsimp only [F]; positivity),
      ← ENNReal.ofReal_mul hZ, hFeq_int] at hZle
    have hnn : 0 ≤ (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
        (Z ^ 2 / 2) * (∫ x, ‖h x‖ ^ 2) := by
      have ha : 0 ≤ ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hb : 0 ≤ ∫ x, ‖h x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hZle

/-- `N`-electron Fubini electron-electron repulsion bound (`i ≠ j`). -/
lemma n_electron_pair_bound {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {h : (Fin N → E3) → ℂ} (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) :
    Integrable (fun x : Fin N → E3 => ‖h x‖ ^ 2 / dist (x i) (x j)) volume ∧
      ∫ x : Fin N → E3, ‖h x‖ ^ 2 / dist (x i) (x j) ≤
        (1 / 2 : ℝ) * (∫ x : Fin N → E3, ∑ a : Fin 3, npd i a h x ^ 2) +
          (1 / 2 : ℝ) * (∫ x : Fin N → E3, ‖h x‖ ^ 2) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    let mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    have ⟨hint_n2, hint_g_all⟩ := integrable_norm_sq_and_grad hh hcs
    have hint_g := hint_g_all i
    have hint_g_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ∑ a : Fin 3, npd i a h (e.symm p) ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_g.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have hint_n2_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ‖h (e.symm p)‖ ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_n2.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have he_cont : Continuous (e.symm : E3 × (Fin n → E3) → (Fin (n + 1) → E3)) :=
      continuous_pi fun k => by
        by_cases hk : k = i
        · subst hk; simpa [e, Fin.insertNth_apply_same] using continuous_fst
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
          have hfun : (fun p : E3 × (Fin n → E3) => e.symm p (i.succAbove m)) = fun p => p.2 m := by
            ext p; simp [e, Fin.insertNth_apply_succAbove]
          rw [hfun]; exact (continuous_apply m).comp continuous_snd
    let F : E3 × (Fin n → E3) → ℝ := fun p => ‖h (e.symm p)‖ ^ 2 / dist p.1 (p.2 j')
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
      ((hh.continuous.comp he_cont).norm.pow 2 |>.measurable.div
        (continuous_fst.dist ((continuous_apply j').comp continuous_snd)).measurable).aestronglyMeasurable
    let Rfun : (Fin n → E3) → ℝ := fun x' =>
      (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
        (1 / 2 : ℝ) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2)
    have hslice_c : ∀ x' : Fin n → E3,
        ∫⁻ y : E3, ENNReal.ofReal (F (y, x')) ≤ ENNReal.ofReal (Rfun x') := by
      intro x'
      obtain ⟨hcd, hcs'⟩ := slice_cd_cs i hh hcs x'
      obtain ⟨hi, hb⟩ := coulomb_shift_bound hcd hcs' (x' j') zero_le_one
      simp only [one_mul, one_pow] at hb
      have heq_pd : ∀ y : E3, ∑ a : Fin 3, pd a (fun z => h (i.insertNth z x')) y ^ 2 =
          ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 := fun y =>
        Finset.sum_congr rfl fun a _ => by simp [pd, npd, fderiv_insertNth i a hh x' y]
      simp_rw [heq_pd] at hb
      have hFeq : (fun y : E3 => F (y, x')) = fun y => ‖h (i.insertNth y x')‖ ^ 2 / dist y (x' j') := by
        ext y; dsimp only [F, e]; rw [piFinSuccAbove_symm_eq i]
      change ∫⁻ y : E3, ENNReal.ofReal ((fun y : E3 => F (y, x')) y) ≤ ENNReal.ofReal (Rfun x')
      rw [hFeq, ← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal hb
    have hR_int : Integrable Rfun volume :=
      (((hint_g_prod.integral_prod_right).const_mul (1 / 2 : ℝ)).add
        ((hint_n2_prod.integral_prod_right).const_mul (1 / 2 : ℝ))).congr
        (Filter.Eventually.of_forall fun x' => by
          change (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2) +
            (1 / 2 : ℝ) * (∫ y : E3, ‖h (e.symm (y, x'))‖ ^ 2) = Rfun x'
          dsimp only [Rfun, e]; simp only [piFinSuccAbove_symm_eq i])
    have hR_eq : ∫ x', Rfun x' =
        (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
          (1 / 2 : ℝ) * (∫ x, ‖h x‖ ^ 2) := by
      dsimp only [Rfun]
      have h1_int : Integrable (fun x' => (1 / 2 : ℝ) * ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) volume :=
        (hint_g_prod.integral_prod_right.const_mul (1 / 2 : ℝ)).congr
          (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
      have h2_int : Integrable (fun x' => (1 / 2 : ℝ) * ∫ y, ‖h (i.insertNth y x')‖ ^ 2) volume :=
        (hint_n2_prod.integral_prod_right.const_mul (1 / 2 : ℝ)).congr
          (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
      rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
      have hA : ∫ x', ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 =
          ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 := by
        have : (fun x' => ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) =
            fun x' => ∫ y, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2 := by
          ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
        rw [this, ← MeasureTheory.integral_prod_symm _ hint_g_prod,
          ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
      have hB : ∫ x', ∫ y, ‖h (i.insertNth y x')‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
        have : (fun x' => ∫ y, ‖h (i.insertNth y x')‖ ^ 2) =
            fun x' => ∫ y, ‖h (e.symm (y, x'))‖ ^ 2 := by
          ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
        rw [this, ← MeasureTheory.integral_prod_symm _ hint_n2_prod,
          ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
      rw [hA, hB]
    have hlint_le : ∫⁻ p : E3 × (Fin n → E3), ENNReal.ofReal (F p) ∂(volume.prod volume) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
          (1 / 2 : ℝ) * (∫ x, ‖h x‖ ^ 2)) := by
      rw [MeasureTheory.lintegral_prod_symm _ hF_meas.aemeasurable.ennreal_ofReal]
      calc ∫⁻ x', ∫⁻ y, ENNReal.ofReal (F (y, x'))
          ≤ ∫⁻ x', ENNReal.ofReal (Rfun x') := lintegral_mono hslice_c
        _ = ENNReal.ofReal (∫ x', Rfun x') :=
            (ofReal_integral_eq_lintegral_ofReal hR_int (Filter.Eventually.of_forall fun x' => by
              dsimp only [Rfun]
              have ha : 0 ≤ ∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 :=
                integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hb : 0 ≤ ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2 :=
                integral_nonneg fun _ => sq_nonneg _
              positivity)).symm
        _ = _ := by rw [hR_eq]
    have hF_int : Integrable F (volume.prod volume) := by
      refine ⟨hF_meas, ?_⟩
      have : (fun p => ‖F p‖ₑ) = fun p => ENNReal.ofReal (F p) := by
        ext p; exact Real.enorm_eq_ofReal (by dsimp only [F]; positivity)
      rw [hasFiniteIntegral_def, this]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    have hFeq_x : ∀ x : Fin (n + 1) → E3, F (e x) = ‖h x‖ ^ 2 / dist (x i) (x j) := by
      intro x
      dsimp only [F]
      rw [e.symm_apply_apply x]
      have h1 : (e x).1 = x i := by simp [e]
      have h2 : (e x).2 j' = x j := by simp [e, Fin.removeNth_apply, hj']
      rw [h1, h2]
    have hint_out : Integrable (fun x : Fin (n + 1) → E3 => ‖h x‖ ^ 2 / dist (x i) (x j)) volume :=
      ((mp.integrable_comp_emb e.measurableEmbedding).mpr hF_int).congr
        (Filter.Eventually.of_forall hFeq_x)
    refine ⟨hint_out, ?_⟩
    have hFeq_int : ∫ p : E3 × (Fin n → E3), F p ∂(volume.prod volume) =
        ∫ x : Fin (n + 1) → E3, ‖h x‖ ^ 2 / dist (x i) (x j) := by
      rw [← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp' (g := F)]
      exact integral_congr_ae (Filter.Eventually.of_forall hFeq_x)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall fun _ => by dsimp only [F]; positivity),
      hFeq_int] at hlint_le
    have hnn : 0 ≤ (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
        (1 / 2 : ℝ) * (∫ x, ‖h x‖ ^ 2) := by
      have ha : 0 ≤ ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hb : 0 ≤ ∫ x, ‖h x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hlint_le

/-- `N`-electron Fubini regularized Hardy inequality. -/
lemma integrable_coulomb_mul {N : ℕ} (Z : ℕ) {h : (Fin N → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) :
    Integrable (fun x : Fin N → E3 =>
      coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖h x‖ ^ 2) volume := by
  have heq : (fun x : Fin N → E3 =>
      coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖h x‖ ^ 2) =
      fun x => (∑ i : Fin N, -((Z : ℝ) * (‖h x‖ ^ 2 / ‖x i‖))) +
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then ‖h x‖ ^ 2 / dist (x i) (x j) else 0 := by
    ext x
    unfold coulomb
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  rw [heq]
  refine (integrable_finsetSum _ fun i _ => ?_).add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
  · exact ((n_electron_nucleus_bound i hh hcs (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg
  · by_cases hij : i < j
    · simp only [hij, if_true]
      exact (n_electron_pair_bound (ne_of_lt hij) hh hcs).1
    · simp [hij]

/-- Uniform kinetic + Coulomb lower bound:
`½ kinetic ψ - N * Z² * normSq ψ ≤ kinetic ψ + potential Z 0 ψ`. -/
lemma energy_lower_bound {N Z : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : ∀ s, ContDiff ℝ 1 (ψ s) ∧ HasCompactSupport (ψ s)) :
    (1 / 2 : ℝ) * kinetic ψ - (N : ℝ) * (Z : ℝ) ^ 2 * normSq ψ ≤
      kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ := by
  suffices hterm : ∀ s : Fin N → Fin 2,
      (1 / 2 : ℝ) * (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) -
        (N : ℝ) * (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2) ≤
      (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
        (∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) by
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    simpa only [kinetic, potential, normSq, npd, eVec] using hsum
  intro s
  obtain ⟨hcd, hcs⟩ := hψ s
  have ⟨hint_n2, hint_g⟩ := integrable_norm_sq_and_grad hcd hcs
  have hnuc : ∀ i : Fin N,
      (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖ ≤
        (1 / 4 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
          (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2) := by
    intro i
    have h2 := (n_electron_nucleus_bound i hcd hcs (show 0 ≤ 2 * (Z : ℝ) by positivity)).2
    have hsq : (2 * (Z : ℝ)) ^ 2 / 2 = 2 * (Z : ℝ) ^ 2 := by ring
    rw [hsq] at h2
    linarith
  have hsum_nuc : ∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖ ≤
      (1 / 4 : ℝ) * (∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
        (N : ℝ) * (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2) := by
    calc ∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖
        ≤ ∑ i : Fin N, ((1 / 4 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
            (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2)) := Finset.sum_le_sum fun i _ => hnuc i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hkin_eq : ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_g i]
  have hpot_ge : -(∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖) ≤
      ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2 := by
    have heq : (fun x : Fin N → E3 =>
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) =
        fun x => (∑ i : Fin N, -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖))) +
          ∑ i : Fin N, ∑ j : Fin N,
            if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 := by
      ext x; unfold coulomb
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
    have hint_n_sum : Integrable (fun x => ∑ i : Fin N, -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖))) volume :=
      integrable_finsetSum _ fun i _ =>
        ((n_electron_nucleus_bound i hcd hcs (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg
    have hint_p_sum : Integrable (fun x => ∑ i : Fin N, ∑ j : Fin N,
        if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
        by_cases hij : i < j
        · simp only [hij, if_true]; exact (n_electron_pair_bound (ne_of_lt hij) hcd hcs).1
        · simp [hij]
    rw [heq, integral_add hint_n_sum hint_p_sum]
    have hrep_nn : 0 ≤ ∫ x, ∑ i : Fin N, ∑ j : Fin N,
        if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 :=
      integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs <;> positivity
    have hnuc_eq : ∫ x, ∑ i : Fin N, -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖)) =
        -(∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖) := by
      rw [integral_finsetSum (f := fun i x => -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖))) _ fun i _ =>
        ((n_electron_nucleus_bound i hcd hcs (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [integral_neg, integral_const_mul]
    rw [hnuc_eq]; linarith
  rw [hkin_eq]; linarith

/-- The Rayleigh set for `atomEnergy N Z` is bounded below by `-N * Z²`. -/

lemma kinetic_nonneg {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : 0 ≤ kinetic ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma normSq_nonneg {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

end AtomsBindH1

open AtomsBindH1 OMA.S_lieb_simon_monotonicity_electronic_energy in
theorem OMA.solution : OMA.R_lieb_simon_monotonicity_electronic_energy_R1.H1 := by
  intro N _
  refine ⟨(N : ℝ) * (N : ℝ) ^ 2, by positivity, fun ψ hψ hn => ?_⟩
  refine ⟨fun s => integrable_coulomb_mul N (hψ.1 s).1 (hψ.1 s).2, ?_⟩
  have h := energy_lower_bound (Z := N) hψ.1
  have hk := kinetic_nonneg ψ
  have hp : 0 < normSq ψ := lt_of_le_of_ne (normSq_nonneg ψ) (Ne.symm hn)
  rw [le_div_iff₀ hp]
  change -((N : ℝ) * (N : ℝ) ^ 2) * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (N : ℝ)) (fun _ => (0 : E3)) ψ
  linarith
