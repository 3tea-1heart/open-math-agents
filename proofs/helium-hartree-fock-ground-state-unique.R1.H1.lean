import OMAReductions.R_helium_hartree_fock_ground_state_unique_R1
import Mathlib

-- Step helium-hartree-fock-ground-state-unique.R1.H1: hypothesis H1 of reduction helium-hartree-fock-ground-state-unique.R1
-- Credit: @djinyus
-- The Coulomb and Hardy bounds for smooth functions of compact support are copied from an accepted proof (source below).
-- The rest is new here. Plan: minimise over the unit ball of L2 (weak compactness in H1, local strong convergence by
-- mollification, Fatou for the repulsion). If the minimiser had mass below one, adding and subtracting a small multiple
-- of a wide Gaussian would lower the energy as soon as the charge is at least two. The repulsion is bounded with the
-- Coulomb form bound at an arbitrary centre, so Newton's theorem is not needed.

namespace HartreeMin

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal ContDiff Convolution
open OMA.S_helium_hartree_fock_ground_state_unique (E3 IsWeakGrad dirichlet inner2)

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/atoms-bind-at-most-one-extra-electron.R1.H1.lean#L40-L787
namespace AtomsBind

open scoped BigOperators
open MeasureTheory
open OMA.S_helium_hartree_fock_ground_state_unique (E3)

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
lemma reg_hardy_bound {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      4 * ∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2 := by
  let q : E3 → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  have hq_pos : ∀ x : E3, 0 < q x := fun x => by positivity
  have hq_cd : ContDiff ℝ 1 q := by
    have : q = fun x => (∑ a : Fin 3, (x a) ^ 2) + ε ^ 2 := by
      ext x; dsimp only [q]; rw [EuclideanSpace.real_norm_sq_eq]
    rw [this]
    exact (ContDiff.sum fun a _ =>
      ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.pow 2)).add contDiff_const
  have hnorm_sq_cd : ContDiff ℝ 1 (fun x : E3 => ‖φ x‖ ^ 2) := by
    have : (fun x : E3 => ‖φ x‖ ^ 2) = fun x => (φ x).re ^ 2 + (φ x).im ^ 2 := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]
    exact ((Complex.reCLM.contDiff.comp hφ).pow 2).add ((Complex.imCLM.contDiff.comp hφ).pow 2)
  have hcoord_cd : ∀ a : Fin 3, ContDiff ℝ 1 (fun x : E3 => x a / q x * ‖φ x‖ ^ 2) := fun a =>
    (((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.div hq_cd (fun x => (hq_pos x).ne')).mul hnorm_sq_cd)
  have hcoord_cs : ∀ a : Fin 3, HasCompactSupport (fun x : E3 => x a / q x * ‖φ x‖ ^ 2) := by
    intro a
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
      subset_tsupport φ fun h0 => hx (by simp [h0])
  have hsum_zero : ∑ a : Fin 3, ∫ x : E3, fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a) = 0 :=
    Finset.sum_eq_zero fun a _ => integral_fderiv_eVec_eq_zero (hcoord_cd a) (hcoord_cs a) a
  have hint_a : ∀ a : Fin 3, Integrable (fun x : E3 => fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a)) volume :=
    fun a => ((hcoord_cd a).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcoord_cs a).isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  rw [← integral_finsetSum _ (fun a _ => hint_a a)] at hsum_zero
  have hpd_formula : ∀ (x : E3) (a : Fin 3),
      fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a) =
        (1 / q x - 2 * (x a) ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 +
        (x a / q x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
    intro x a
    let γ : ℝ → E3 := fun t => x + t • eVec a
    have hγ0 : γ 0 = x := by simp [γ]
    have hdγ : HasDerivAt γ (eVec a) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec a)).const_add x
    have hline_coord : ∀ t : ℝ, (γ t) a = x a + t := fun t => by simp [γ, eVec]
    have hline_other : ∀ (t : ℝ) (b : Fin 3), b ≠ a → (γ t) b = x b := fun t b hb => by
      simp [γ, eVec, hb]
    have hline_q : ∀ t : ℝ, q (γ t) = q x + 2 * x a * t + t ^ 2 := by
      intro t
      dsimp only [q]
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun b => ((γ t) b) ^ 2) (Finset.mem_univ a),
        ← Finset.add_sum_erase Finset.univ (fun b => (x b) ^ 2) (Finset.mem_univ a)]
      have hrest : ∑ b ∈ Finset.univ.erase a, ((γ t) b) ^ 2 = ∑ b ∈ Finset.univ.erase a, (x b) ^ 2 :=
        Finset.sum_congr rfl fun b hb => by rw [hline_other t b (Finset.ne_of_mem_erase hb)]
      rw [hrest, hline_coord t]; ring
    have hdq_line : HasDerivAt (fun t : ℝ => q (γ t)) (2 * x a) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q x + 2 * x a * t) (2 * x a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x a)).const_add (q x)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
      exact (by simpa [Pi.add_def] using HasDerivAt.add h1 h2 :
        HasDerivAt (fun t : ℝ => q x + 2 * x a * t + t ^ 2) (2 * x a) 0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hline_q)
    have hdiv_line : HasDerivAt (fun t : ℝ => (γ t) a / q (γ t))
        (1 / q x - 2 * (x a) ^ 2 / q x ^ 2) 0 := by
      have hc : HasDerivAt (fun t : ℝ => (γ t) a) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (x a)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hline_coord)
      have hdiv := hc.div hdq_line (by rw [hγ0]; exact (hq_pos x).ne')
      rw [hγ0] at hdiv
      refine hdiv.congr_deriv ?_
      have hqne : q x ≠ 0 := (hq_pos x).ne'
      field_simp [hqne]
    have hdφ_line : HasDerivAt (fun t : ℝ => φ (γ t)) (fderiv ℝ φ x (eVec a)) 0 :=
      hasDerivAt_line hφ x (eVec a)
    have hns_line : HasDerivAt (fun t : ℝ => ‖φ (γ t)‖ ^ 2)
        (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) 0 := by
      have hre : HasDerivAt (fun t : ℝ => (φ (γ t)).re) (fderiv ℝ φ x (eVec a)).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdφ_line
      have him : HasDerivAt (fun t : ℝ => (φ (γ t)).im) (fderiv ℝ φ x (eVec a)).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdφ_line
      have h1 := ((hre.pow 2).add (him.pow 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by
          change ‖φ (γ t)‖ ^ 2 = (φ (γ t)).re ^ 2 + (φ (γ t)).im ^ 2
          rw [Complex.sq_norm, Complex.normSq_apply]; ring)
      have hγ0' : φ (γ 0) = φ x := by rw [hγ0]
      rw [hγ0'] at h1
      refine h1.congr_deriv ?_
      change ((2 : ℕ) : ℝ) * (φ x).re ^ (2 - 1) * (fderiv ℝ φ x (eVec a)).re +
        ((2 : ℕ) : ℝ) * (φ x).im ^ (2 - 1) * (fderiv ℝ φ x (eVec a)).im = _
      norm_num; ring
    have hlhs : HasDerivAt (fun t : ℝ => (γ t) a / q (γ t) * ‖φ (γ t)‖ ^ 2)
        (fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a)) 0 :=
      hasDerivAt_line (hcoord_cd a) x (eVec a)
    have heq := hlhs.unique (hdiv_line.mul hns_line)
    rw [hγ0] at heq
    exact heq
  have hpointwise : ∀ x : E3,
      (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) - 2 * ∑ a : Fin 3, pd a φ x ^ 2 ≤
        ∑ a : Fin 3, fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a) := by
    intro x
    simp_rw [hpd_formula x]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdiv_eq : ∑ a : Fin 3, (1 / q x - 2 * (x a) ^ 2 / q x ^ 2) =
        (‖x‖ ^ 2 + 3 * ε ^ 2) / q x ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      dsimp only [q]
      field_simp [(hq_pos x).ne']
      push_cast; ring
    have hdiv_ge : 1 / q x ≤ (‖x‖ ^ 2 + 3 * ε ^ 2) / q x ^ 2 := by
      rw [div_le_div_iff₀ (hq_pos x) (by positivity)]
      dsimp only [q]; nlinarith [sq_nonneg ε, hq_pos x]
    have hcross : ∀ a : Fin 3,
        -((1 / 2 : ℝ) * (x a) ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 + 2 * pd a φ x ^ 2) ≤
          (x a / q x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
            (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
      intro a
      set d := fderiv ℝ φ x (eVec a)
      have hre_le : |(φ x).re * d.re + (φ x).im * d.im| ≤ ‖φ x‖ * ‖d‖ := by
        have hsq : ((φ x).re * d.re + (φ x).im * d.im) ^ 2 ≤ (‖φ x‖ * ‖d‖) ^ 2 := by
          rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          nlinarith [sq_nonneg ((φ x).re * d.im - (φ x).im * d.re)]
        have hnn : 0 ≤ ‖φ x‖ * ‖d‖ := mul_nonneg (norm_nonneg (φ x)) (norm_nonneg d)
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hsq
      have hterm_abs : |(x a / q x) * (2 * ((φ x).re * d.re + (φ x).im * d.im))| ≤
          2 * (|x a| / q x * ‖φ x‖) * ‖d‖ := by
        rw [abs_mul, abs_div, abs_of_pos (hq_pos x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : 0 ≤ |x a| / q x := by positivity
        nlinarith
      have hamgm : 2 * (|x a| / q x * ‖φ x‖) * ‖d‖ ≤
          (1 / 2 : ℝ) * (|x a| / q x * ‖φ x‖) ^ 2 + 2 * ‖d‖ ^ 2 := by
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * (|x a| / q x * ‖φ x‖) - ‖d‖)]
      have hsqeq : (|x a| / q x * ‖φ x‖) ^ 2 = (x a) ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 := by
        rw [mul_pow, div_pow, sq_abs]
      have hlo := (abs_le.mp (hterm_abs.trans hamgm)).1
      rw [hsqeq] at hlo
      have hpd_d : pd a φ x = ‖d‖ := rfl
      rw [hpd_d]
      ring_nf at hlo ⊢
      linarith
    have hsum_cross := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcross a
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq] at hsum_cross
    have hns_le : ‖x‖ ^ 2 / q x ^ 2 ≤ 1 / q x := by
      rw [div_le_div_iff₀ (by positivity) (hq_pos x)]
      dsimp only [q]; nlinarith [sq_nonneg ε, hq_pos x]
    have h1 := mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖φ x‖)
    have h2 := mul_le_mul_of_nonneg_right hns_le (sq_nonneg ‖φ x‖)
    rw [hdiv_eq]
    have hhalf : (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) := by
      linarith [h2, show (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 = (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2) by ring,
        show (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) = (1 / 2 : ℝ) * (1 / q x * ‖φ x‖ ^ 2) by ring]
    have hsum_half : ∑ a : Fin 3, (1 / 2 : ℝ) * (x a) ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 =
        (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]; ring
    have hsum_cross' : -(1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 - 2 * ∑ a : Fin 3, pd a φ x ^ 2 ≤
        ∑ a : Fin 3, x a / q x * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re + (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
      have hrew : -(1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 - 2 * ∑ a : Fin 3, pd a φ x ^ 2 =
          -((1 / 2 : ℝ) * ‖x‖ ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 + 2 * ∑ a : Fin 3, pd a φ x ^ 2) := by ring
      rw [hrew]
      exact hsum_cross
    linarith [h1, hsum_cross', hhalf, show 1 / q x * ‖φ x‖ ^ 2 = ‖φ x‖ ^ 2 / q x by ring]
  have hint_q : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / q x) volume :=
    ((hφ.continuous.norm.pow 2).div hq_cd.continuous (fun x => (hq_pos x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0]))
  have hint_grad : Integrable (fun x : E3 => ∑ a : Fin 3, pd a φ x ^ 2) volume :=
    (continuous_finsetSum _ fun a _ =>
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  have hle := integral_mono ((hint_q.const_mul (1 / 2 : ℝ)).sub (hint_grad.const_mul 2))
    (integrable_finsetSum _ fun a _ => hint_a a) hpointwise
  change ∫ x : E3, ((1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) - 2 * ∑ a : Fin 3, pd a φ x ^ 2) ≤ _ at hle
  rw [hsum_zero, integral_sub (hint_q.const_mul _) (hint_grad.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  linarith

/-- Translation-invariant Coulomb integrability and bound on `E3`. -/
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

end AtomsBind

lemma coul_smooth {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (y : E3) {Z : ℝ} (hZ : 0 ≤ Z) :
    Integrable (fun x : E3 => ‖φ x‖ ^ 2 / dist x y) volume ∧
      Z * ∫ x : E3, ‖φ x‖ ^ 2 / dist x y ≤ (1 / 2 : ℝ) * (∫ x : E3, dsq φ x) + (Z ^ 2 / 2) * nsq φ :=
  AtomsBind.coulomb_shift_bound hφ hcs y hZ

lemma hardy_smooth {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ 4 * ∫ x : E3, dsq φ x :=
  AtomsBind.reg_hardy_bound hφ hcs hε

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

/-- The Coulomb form bound in `H¹`, with any centre. -/
theorem coul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) (y : E3) :
    Integrable (fun x => ‖f x‖ ^ 2 / dist x y) volume ∧
      ∀ Z : ℝ, 0 ≤ Z → Z * ∫ x, ‖f x‖ ^ 2 / dist x y ≤ 1 / 2 * gsq g + Z ^ 2 / 2 * nsq f := by
  obtain ⟨v, C, v1, v2, v3, v4, v5⟩ := approx h
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have key : ∀ Z : ℝ, 0 ≤ Z → Integrable (fun x => Z * (‖f x‖ ^ 2 / dist x y)) volume ∧
      ∫ x, Z * (‖f x‖ ^ 2 / dist x y) ≤ 1 / 2 * gsq g + Z ^ 2 / 2 * nsq f := by
    intro Z hZ
    have s := fun n => coul_smooth (v1 n) (v2 n) y hZ
    refine fatou_bound (F := fun n x => Z * (‖v n x‖ ^ 2 / dist x y))
      (B := fun n : ℕ => 1 / 2 * (gsq g + C * ((n : ℝ) + 1)⁻¹) + Z ^ 2 / 2 * nsq f) (fun n x => by positivity)
      (fun n => (s n).1.const_mul Z) (fun n => ?_) ?_ ?_
    · rw [integral_const_mul]
      refine (s n).2.trans (add_le_add (mul_le_mul_of_nonneg_left (v4 n) (by norm_num)) (mul_le_mul_of_nonneg_left (v3 n) (by positivity)))
    · have := (((hr.const_mul C).const_add (gsq g)).const_mul (1 / 2 : ℝ)).add_const (Z ^ 2 / 2 * nsq f)
      simpa using this
    · filter_upwards [v5] with x hx
      exact ((hx.norm.pow 2).div_const _).const_mul Z
  refine ⟨by simpa using (key 1 zero_le_one).1, fun Z hZ => ?_⟩
  rw [← integral_const_mul]
  exact (key Z hZ).2

/-- Hardy's inequality in `H¹`. -/
theorem hardy {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x‖ ^ 2) volume ∧ ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤ 4 * gsq g := by
  obtain ⟨v, C, v1, v2, v3, v4, v5⟩ := approx h
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have r0 : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  refine fatou_bound (F := fun n x => ‖v n x‖ ^ 2 / (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2))
    (B := fun n : ℕ => 4 * (gsq g + C * ((n : ℝ) + 1)⁻¹)) (fun n x => by positivity) (fun n => ?_) (fun n => ?_) ?_ ?_
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine ((v1 n).continuous.norm.pow 2).div (by fun_prop) fun x => ?_
      have := r0 n
      positivity
    · refine (v2 n).mono' fun x hx => subset_tsupport _ ?_
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by simp [h0])
  · exact (hardy_smooth (v1 n) (v2 n) (r0 n)).trans (mul_le_mul_of_nonneg_left (v4 n) (by norm_num))
  · simpa using ((hr.const_mul C).const_add (gsq g)).const_mul (4 : ℝ)
  · have h0 : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [v5, h0] with x hx hx0
    refine (hx.norm.pow 2).div ?_ (by positivity)
    simpa using (hr.pow 2).const_add (‖x‖ ^ 2)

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

lemma int3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (r s t : ℝ) : Integrable (fun x => r * a x + s * b x + t * c x) μ ∧
      ∫ x, (r * a x + s * b x + t * c x) ∂μ = r * ∫ x, a x ∂μ + s * ∫ x, b x ∂μ + t * ∫ x, c x ∂μ := by
  have h1 : Integrable (fun x => r * a x + s * b x) μ := (ha.const_mul r).add (hb.const_mul s)
  refine ⟨h1.add (hc.const_mul t), ?_⟩
  rw [integral_add h1 (hc.const_mul t), integral_add (ha.const_mul r) (hb.const_mul s), integral_const_mul,
    integral_const_mul, integral_const_mul]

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

/-- The nuclear attraction, without the charge. -/
noncomputable def att (f : E3 → ℂ) : ℝ := ∫ x, ‖f x‖ ^ 2 / ‖x‖

lemma att_int {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) : Integrable (fun x => ‖f x‖ ^ 2 / ‖x‖) volume := by
  simpa using (coul h 0).1

lemma att_le {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) {Z : ℝ} (hZ : 0 ≤ Z) :
    Z * att f ≤ 1 / 2 * gsq g + Z ^ 2 / 2 * nsq f := by
  simpa [att] using (coul h 0).2 Z hZ

lemma att_nonneg (f : E3 → ℂ) : 0 ≤ att f := integral_nonneg fun _ => by positivity

/-- The attraction vanishes along bounded, locally null sequences. -/
theorem att_null (q : ℕ → E3 → ℂ) (g : ℕ → Fin 3 → E3 → ℂ) (h : ∀ n, W (q n) (g n)) (M : ℝ) (hF : ∀ n, nsq (q n) ≤ M)
    (hG : ∀ n, gsq (g n) ≤ M) (hl : Tendsto (fun n => ∫ x, ‖q n x‖ ^ 2 * wt x) atTop (𝓝 0)) :
    Tendsto (fun n => att (q n)) atTop (𝓝 0) := by
  have M0 : 0 ≤ M := (nsq_nonneg _).trans (hF 0)
  have iq : ∀ n, Integrable (fun x => ‖q n x‖ ^ 2 * wt x) volume := fun n =>
    (sq_int (h n).hf).mono' ((sq_int (h n).hf).1.mul wt_cont.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (wt_pos x).le)]
      exact mul_le_of_le_one_right (by positivity) (wt_le x))
  have key : ∀ δ : ℝ, 0 < δ → ∀ n, att (q n) ≤ δ * (4 * M) + δ * M + (1 / δ * (1 + 1 / δ) ^ (4 : ℝ)) * ∫ x, ‖q n x‖ ^ 2 * wt x := by
    intro δ hδ n
    set C := 1 / δ * (1 + 1 / δ) ^ (4 : ℝ)
    have pw : ∀ x : E3, 1 / ‖x‖ ≤ δ / ‖x‖ ^ 2 + δ + C * wt x := by
      intro x
      have w0 := (wt_pos x).le
      have C0 : 0 ≤ C := by positivity
      rcases (norm_nonneg x).eq_or_lt with h0 | h0
      · rw [← h0]; simp; positivity
      rcases le_or_gt ‖x‖ δ with h1 | h1
      · have : 1 / ‖x‖ ≤ δ / ‖x‖ ^ 2 := by
          rw [div_le_div_iff₀ h0 (by positivity)]
          nlinarith
        have : 0 ≤ C * wt x := by positivity
        linarith
      rcases le_or_gt (1 / δ) ‖x‖ with h2 | h2
      · have h3 : 1 / ‖x‖ ≤ δ := by
          rw [div_le_iff₀ h0]
          rw [div_le_iff₀ hδ] at h2
          linarith
        have : 0 ≤ C * wt x := by positivity
        have : 0 ≤ δ / ‖x‖ ^ 2 := by positivity
        linarith
      · have h3 : 1 / ‖x‖ ≤ 1 / δ := one_div_le_one_div_of_le hδ h1.le
        have h4 : 1 / δ ≤ C * wt x := by
          have h5 : (1 + 1 / δ) ^ (-4 : ℝ) ≤ wt x :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
          have h6 : (1 + 1 / δ) ^ (4 : ℝ) * (1 + 1 / δ) ^ (-4 : ℝ) = 1 := by
            rw [← Real.rpow_add (by positivity)]; norm_num
          calc 1 / δ = 1 / δ * ((1 + 1 / δ) ^ (4 : ℝ) * (1 + 1 / δ) ^ (-4 : ℝ)) := by rw [h6, mul_one]
            _ = C * (1 + 1 / δ) ^ (-4 : ℝ) := by simp only [C]; ring
            _ ≤ C * wt x := mul_le_mul_of_nonneg_left h5 C0
        have : 0 ≤ δ / ‖x‖ ^ 2 := by positivity
        linarith
    obtain ⟨k1, k2⟩ := hardy (h n)
    calc att (q n) ≤ ∫ x, (δ * (‖q n x‖ ^ 2 / ‖x‖ ^ 2) + δ * ‖q n x‖ ^ 2 + C * (‖q n x‖ ^ 2 * wt x)) := by
          refine integral_mono (att_int (h n)) (((k1.const_mul δ).add ((sq_int (h n).hf).const_mul δ)).add ((iq n).const_mul C)) fun x => ?_
          have := mul_le_mul_of_nonneg_left (pw x) (sq_nonneg ‖q n x‖)
          calc ‖q n x‖ ^ 2 / ‖x‖ = ‖q n x‖ ^ 2 * (1 / ‖x‖) := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = δ * (∫ x, ‖q n x‖ ^ 2 / ‖x‖ ^ 2) + δ * nsq (q n) + C * ∫ x, ‖q n x‖ ^ 2 * wt x := by
          rw [(int3 k1 (sq_int (h n).hf) (iq n) δ δ C).2]
          rfl
      _ ≤ _ := by
          have e1 : ∫ x, ‖q n x‖ ^ 2 / ‖x‖ ^ 2 ≤ 4 * M := k2.trans (by linarith [hG n])
          have e2 := hF n
          gcongr
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (10 * (M + 1))
  have δ0 : 0 < δ := by positivity
  have hδ : δ * (4 * M) + δ * M ≤ ε / 2 := by
    have : δ * (10 * (M + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  set C := 1 / δ * (1 + 1 / δ) ^ (4 : ℝ) with hC
  have C0 : 0 ≤ C := by positivity
  have hl' : Tendsto (fun n => C * ∫ x, ‖q n x‖ ^ 2 * wt x) atTop (𝓝 0) := by simpa using hl.const_mul C
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl' (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (att_nonneg _)]
  have h2 := key δ δ0 n
  linarith [le_abs_self (C * ∫ x, ‖q n x‖ ^ 2 * wt x)]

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

/-- The density of an orbital. -/
noncomputable def sq (f : E3 → ℂ) (x : E3) : ℝ := ‖f x‖ ^ 2

/-- The Coulomb pairing of two densities. -/
noncomputable def DD (α β : E3 → ℝ) : ℝ := ∫ z : E3 × E3, α z.1 * β z.2 / dist z.1 z.2 ∂(volume.prod volume)

/-- The density pair is integrable against the Coulomb kernel. -/
abbrev Icou (α β : E3 → ℝ) : Prop :=
  Integrable (fun z : E3 × E3 => α z.1 * β z.2 / dist z.1 z.2) (volume.prod volume)

lemma sq_nonneg' (f : E3 → ℂ) (x : E3) : 0 ≤ sq f x := by unfold sq; positivity

lemma DD_symm (α β : E3 → ℝ) : DD α β = DD β α := by
  rw [DD, ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [dist_comm, mul_comm]

lemma Icou.symm {α β : E3 → ℝ} (h : Icou α β) : Icou β α := by
  refine h.swap.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [dist_comm, mul_comm]

/-- Bound for the Coulomb pairing with the density of an `H¹` function. -/
theorem DD_bound {f h : E3 → ℂ} {k : Fin 3 → E3 → ℂ} (hf : MemLp f 2 volume) (hh : W h k) :
    Icou (sq f) (sq h) ∧ ∀ Z : ℝ, 0 ≤ Z → Z * DD (sq f) (sq h) ≤ nsq f * (1 / 2 * gsq k + Z ^ 2 / 2 * nsq h) := by
  have hm : AEStronglyMeasurable (fun z : E3 × E3 => sq f z.1 * sq h z.2 / dist z.1 z.2) (volume.prod volume) := by
    have a1 : AEStronglyMeasurable (fun z : E3 × E3 => sq f z.1) (volume.prod volume) := (hf.1.norm.pow 2).comp_fst
    have a2 : AEStronglyMeasurable (fun z : E3 × E3 => sq h z.2) (volume.prod volume) := (hh.hf.1.norm.pow 2).comp_snd
    have a3 : Measurable fun z : E3 × E3 => (dist z.1 z.2)⁻¹ := (measurable_fst.dist measurable_snd).inv
    simp only [div_eq_mul_inv]
    exact (a1.mul a2).mul a3.aestronglyMeasurable
  let P : E3 → ℝ := fun x => ∫ y, ‖h y‖ ^ 2 / dist y x
  have sec : ∀ x y, sq f x * sq h y / dist x y = sq f x * (‖h y‖ ^ 2 / dist y x) := fun x y => by
    rw [dist_comm x y, mul_div_assoc]; rfl
  have P0 : ∀ x, 0 ≤ P x := fun x => integral_nonneg fun y => by positivity
  have PB : ∀ x, P x ≤ 1 / 2 * gsq k + 1 ^ 2 / 2 * nsq h := fun x => by simpa using (coul hh x).2 1 zero_le_one
  have s1 : ∀ x, Integrable (fun y => sq f x * sq h y / dist x y) volume := fun x => by
    simp_rw [sec]; exact (coul hh x).1.const_mul _
  have s2 : ∀ x, ∫ y, sq f x * sq h y / dist x y = sq f x * P x := fun x => by
    simp_rw [sec]; rw [integral_const_mul]
  have s3 : ∀ x, ∫ y, ‖sq f x * sq h y / dist x y‖ = sq f x * P x := fun x => by
    rw [← s2]
    refine integral_congr_ae (Eventually.of_forall fun y => Real.norm_of_nonneg ?_)
    exact div_nonneg (mul_nonneg (sq_nonneg' f x) (sq_nonneg' h y)) dist_nonneg
  have s4 : Integrable (fun x => ∫ y, ‖sq f x * sq h y / dist x y‖) volume := by
    refine ((sq_int hf).mul_const (1 / 2 * gsq k + 1 ^ 2 / 2 * nsq h)).mono' hm.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [s3, Real.norm_of_nonneg (mul_nonneg (sq_nonneg' f x) (P0 x))]
    exact mul_le_mul_of_nonneg_left (PB x) (sq_nonneg' f x)
  have hi : Icou (sq f) (sq h) := (integrable_prod_iff hm).mpr ⟨Eventually.of_forall s1, s4⟩
  refine ⟨hi, fun Z hZ => ?_⟩
  have s5 : Integrable (fun x => sq f x * P x) volume := s4.congr (Eventually.of_forall s3)
  rw [DD, integral_prod _ hi]
  simp only [s2]
  rw [← integral_const_mul, nsq, ← integral_mul_const]
  refine integral_mono (s5.const_mul Z) ((sq_int hf).mul_const _) fun x => ?_
  calc Z * (sq f x * P x) = sq f x * (Z * P x) := by ring
    _ ≤ sq f x * (1 / 2 * gsq k + Z ^ 2 / 2 * nsq h) := mul_le_mul_of_nonneg_left ((coul hh x).2 Z hZ) (sq_nonneg' f x)

/-- The same with the optimal constant. -/
theorem DD_sharp {f h : E3 → ℂ} {k : Fin 3 → E3 → ℂ} (hf : MemLp f 2 volume) (hh : W h k) (h0 : 0 < nsq h) (h1 : 0 < gsq k) :
    DD (sq f) (sq h) ≤ nsq f * Real.sqrt (gsq k * nsq h) := by
  set a := Real.sqrt (gsq k)
  set b := Real.sqrt (nsq h)
  have a0 : 0 < a := Real.sqrt_pos.mpr h1
  have b0 : 0 < b := Real.sqrt_pos.mpr h0
  have a2 : a ^ 2 = gsq k := Real.sq_sqrt h1.le
  have b2 : b ^ 2 = nsq h := Real.sq_sqrt h0.le
  have h2 := (DD_bound hf hh).2 (a / b) (by positivity)
  rw [Real.sqrt_mul h1.le]
  have e : nsq f * (1 / 2 * gsq k + (a / b) ^ 2 / 2 * nsq h) = a / b * (nsq f * (a * b)) := by
    rw [← a2, ← b2]; field_simp; ring
  rw [e] at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

lemma DD_iter {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : W p g) :
    ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y = DD (sq p) (sq p) :=
  (integral_prod _ (DD_bound hp.hf hp).1).symm

/-- The restricted energy of an orbital. -/
noncomputable def en (Z : ℝ) (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : ℝ := gsq g - 2 * Z * att f + DD (sq f) (sq f)

lemma DD_nonneg (f h : E3 → ℂ) : 0 ≤ DD (sq f) (sq h) :=
  integral_nonneg fun z => div_nonneg (mul_nonneg (sq_nonneg' f _) (sq_nonneg' h _)) dist_nonneg

/-- Real multiples of a real test function. -/
noncomputable abbrev up (p : E3 → ℂ) (ψ : E3 → ℝ) (s : ℝ) (x : E3) : ℂ := p x + (s : ℂ) * (ψ x : ℂ)

/-- The transition density. -/
noncomputable def tr (p : E3 → ℂ) (ψ : E3 → ℝ) (x : E3) : ℝ := ψ x * (p x).re

lemma norm_up (z w : ℂ) (s : ℝ) : ‖z + (s : ℂ) * w‖ ^ 2 = ‖z‖ ^ 2 + 2 * s * (z.re * w.re + z.im * w.im) + s ^ 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma sq_up (p : E3 → ℂ) (ψ : E3 → ℝ) (s : ℝ) (x : E3) :
    sq (up p ψ s) x = sq p x + 2 * s * tr p ψ x + s ^ 2 * sq (fun x => (ψ x : ℂ)) x := by
  simp only [sq, up, tr, norm_up, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma nsq_para {f h : E3 → ℂ} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) (s : ℝ) :
    nsq (fun x => f x + (s : ℂ) * h x) + nsq (fun x => f x + ((-s : ℝ) : ℂ) * h x) = 2 * nsq f + 2 * s ^ 2 * nsq h := by
  have i1 := sq_int (hf.add (hh.const_mul (s : ℂ)))
  have i2 := sq_int (hf.add (hh.const_mul ((-s : ℝ) : ℂ)))
  have i0 : Integrable (fun _ : E3 => (0 : ℝ)) volume := integrable_zero _ _ _
  have e1 := (int3 i1 i2 i0 1 1 0).2
  have e2 := (int3 (sq_int hf) (sq_int hh) i0 2 (2 * s ^ 2) 0).2
  have e3 : ∀ x, 1 * ‖(f + fun x => (s : ℂ) * h x) x‖ ^ 2 + 1 * ‖(f + fun x => ((-s : ℝ) : ℂ) * h x) x‖ ^ 2 + 0 * (0 : ℝ) =
      2 * ‖f x‖ ^ 2 + 2 * s ^ 2 * ‖h x‖ ^ 2 + 0 * (0 : ℝ) := fun x => by
    simp only [Pi.add_apply, norm_up]; ring
  simp_rw [e3] at e1
  rw [e2] at e1
  simp only [zero_mul, add_zero, one_mul] at e1
  exact e1.symm

lemma att_para {f h : E3 → ℂ} {g k : Fin 3 → E3 → ℂ} (hf : W f g) (hh : W h k) (s : ℝ) :
    att (fun x => f x + (s : ℂ) * h x) + att (fun x => f x + ((-s : ℝ) : ℂ) * h x) = 2 * att f + 2 * s ^ 2 * att h := by
  have i1 := att_int (hf.add_mul hh (s : ℂ))
  have i2 := att_int (hf.add_mul hh ((-s : ℝ) : ℂ))
  have i0 : Integrable (fun _ : E3 => (0 : ℝ)) volume := integrable_zero _ _ _
  have e1 := (int3 i1 i2 i0 1 1 0).2
  have e2 := (int3 (att_int hf) (att_int hh) i0 2 (2 * s ^ 2) 0).2
  have e3 : ∀ x, 1 * (‖f x + (s : ℂ) * h x‖ ^ 2 / ‖x‖) + 1 * (‖f x + ((-s : ℝ) : ℂ) * h x‖ ^ 2 / ‖x‖) + 0 * (0 : ℝ) =
      2 * (‖f x‖ ^ 2 / ‖x‖) + 2 * s ^ 2 * (‖h x‖ ^ 2 / ‖x‖) + 0 * (0 : ℝ) := fun x => by
    simp only [norm_up]; ring
  simp_rw [e3] at e1
  rw [e2] at e1
  simp only [zero_mul, add_zero, one_mul] at e1
  exact e1.symm

lemma Icou_tr {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : W p g) {ψ : E3 → ℝ} {k : Fin 3 → E3 → ℂ} (hψ : W (fun x => (ψ x : ℂ)) k) :
    Icou (tr p ψ) (tr p ψ) := by
  have i1 := (DD_bound hp.hf hψ).1
  have i2 := i1.symm
  have m0 : AEStronglyMeasurable (tr p ψ) volume := by
    have h1 : AEStronglyMeasurable (fun x => ((ψ x : ℂ)).re) volume := Complex.continuous_re.comp_aestronglyMeasurable hψ.hf.1
    have h2 : AEStronglyMeasurable (fun x => (p x).re) volume := Complex.continuous_re.comp_aestronglyMeasurable hp.hf.1
    exact h1.mul h2
  have hm : AEStronglyMeasurable (fun z : E3 × E3 => tr p ψ z.1 * tr p ψ z.2 / dist z.1 z.2) (volume.prod volume) := by
    have a3 : Measurable fun z : E3 × E3 => (dist z.1 z.2)⁻¹ := (measurable_fst.dist measurable_snd).inv
    simp only [div_eq_mul_inv]
    exact (m0.comp_fst.mul m0.comp_snd).mul a3.aestronglyMeasurable
  refine (i1.add i2).mono' hm (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (dist_nonneg (x := z.1) (y := z.2)), Pi.add_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ dist_nonneg
  have t : ∀ x, |(p x).re| ≤ ‖p x‖ := fun x => Complex.abs_re_le_norm _
  have n1 : ∀ x, ‖((ψ x : ℝ) : ℂ)‖ = |ψ x| := fun x => by rw [Complex.norm_real, Real.norm_eq_abs]
  simp only [sq, tr, abs_mul, n1]
  have h1 := t z.1
  have h2 := t z.2
  calc |ψ z.1| * |(p z.1).re| * (|ψ z.2| * |(p z.2).re|) ≤ |ψ z.1| * ‖p z.1‖ * (|ψ z.2| * ‖p z.2‖) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖p z.1‖ * |ψ z.2| - |ψ z.1| * ‖p z.2‖), mul_nonneg (mul_nonneg (norm_nonneg (p z.1)) (abs_nonneg (ψ z.2))) (mul_nonneg (abs_nonneg (ψ z.1)) (norm_nonneg (p z.2)))]

lemma DD_para {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : W p g) {ψ : E3 → ℝ} {k : Fin 3 → E3 → ℂ} (hψ : W (fun x => (ψ x : ℂ)) k) (s : ℝ) :
    DD (sq (up p ψ s)) (sq (up p ψ s)) + DD (sq (up p ψ (-s))) (sq (up p ψ (-s))) =
      2 * DD (sq p) (sq p) + 4 * s ^ 2 * DD (sq p) (sq fun x => (ψ x : ℂ)) + (8 * s ^ 2 * DD (tr p ψ) (tr p ψ) +
        2 * s ^ 4 * DD (sq fun x => (ψ x : ℂ)) (sq fun x => (ψ x : ℂ))) := by
  have w1 : W (up p ψ s) _ := hp.add_mul hψ (s : ℂ)
  have w2 : W (up p ψ (-s)) _ := hp.add_mul hψ ((-s : ℝ) : ℂ)
  have i1 := (DD_bound w1.hf w1).1
  have i2 := (DD_bound w2.hf w2).1
  have j1 := (DD_bound hp.hf hp).1
  have j2 := (DD_bound hp.hf hψ).1
  have j3 := j2.symm
  have j4 := Icou_tr hp hψ
  have j5 := (DD_bound hψ.hf hψ).1
  have e1 := (int3 i1 i2 i2 1 1 0).2
  obtain ⟨f1, f2⟩ := int3 j1 j2 j3 2 (2 * s ^ 2) (2 * s ^ 2)
  have e2 := (int3 f1 j4 j5 1 (8 * s ^ 2) (2 * s ^ 4)).2
  rw [f2] at e2
  have s1 := DD_symm (sq fun x => (ψ x : ℂ)) (sq p)
  simp only [DD] at s1 ⊢
  rw [s1] at e2
  have e3 : ∀ z : E3 × E3, 1 * (sq (up p ψ s) z.1 * sq (up p ψ s) z.2 / dist z.1 z.2) +
      1 * (sq (up p ψ (-s)) z.1 * sq (up p ψ (-s)) z.2 / dist z.1 z.2) + 0 * (sq (up p ψ (-s)) z.1 * sq (up p ψ (-s)) z.2 / dist z.1 z.2) =
      1 * (2 * (sq p z.1 * sq p z.2 / dist z.1 z.2) + 2 * s ^ 2 * (sq p z.1 * sq (fun x => (ψ x : ℂ)) z.2 / dist z.1 z.2) +
        2 * s ^ 2 * (sq (fun x => (ψ x : ℂ)) z.1 * sq p z.2 / dist z.1 z.2)) + 8 * s ^ 2 * (tr p ψ z.1 * tr p ψ z.2 / dist z.1 z.2) +
        2 * s ^ 4 * (sq (fun x => (ψ x : ℂ)) z.1 * sq (fun x => (ψ x : ℂ)) z.2 / dist z.1 z.2) := fun z => by
    rw [sq_up, sq_up, sq_up, sq_up]; ring
  simp_rw [e3] at e1
  rw [e2] at e1
  linarith

/-- The averaged second variation at a minimiser inside the unit ball. -/
theorem variation {Z : ℝ} {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : W p g) (hlt : nsq p < 1)
    (hmin : ∀ u k, W u k → nsq u ≤ 1 → en Z p g ≤ en Z u k) {ψ : E3 → ℝ} {k : Fin 3 → E3 → ℂ} (hψ : W (fun x => (ψ x : ℂ)) k) :
    0 ≤ gsq k - 2 * Z * att (fun x => (ψ x : ℂ)) + 2 * DD (sq p) (sq fun x => (ψ x : ℂ)) + 4 * DD (tr p ψ) (tr p ψ) := by
  set e := gsq k - 2 * Z * att (fun x => (ψ x : ℂ)) + 2 * DD (sq p) (sq fun x => (ψ x : ℂ)) + 4 * DD (tr p ψ) (tr p ψ)
  set e' := DD (sq fun x => (ψ x : ℂ)) (sq fun x => (ψ x : ℂ))
  set m := nsq p
  set N := nsq fun x => (ψ x : ℂ)
  have m0 : 0 ≤ m := nsq_nonneg _
  have N0 : 0 ≤ N := nsq_nonneg _
  have small : ∀ s : ℝ, |s| ≤ 1 → |s| * (m + 2 * N) ≤ 1 - m → nsq (up p ψ s) ≤ 1 := by
    intro s h1 h2
    have i0 : Integrable (fun _ : E3 => (0 : ℝ)) volume := integrable_zero _ _ _
    obtain ⟨f1, f2⟩ := int3 (sq_int hp.hf) (sq_int hψ.hf) i0 (1 + |s|) (|s| + s ^ 2) 0
    have h3 : nsq (up p ψ s) ≤ ∫ x, ((1 + |s|) * ‖p x‖ ^ 2 + (|s| + s ^ 2) * ‖(ψ x : ℂ)‖ ^ 2 + 0 * (0 : ℝ)) := by
      refine integral_mono (sq_int (hp.add_mul hψ (s : ℂ)).hf) f1 fun x => ?_
      have h4 := sq_up p ψ s x
      simp only [sq] at h4
      have h5 : 2 * s * tr p ψ x ≤ |s| * (‖p x‖ ^ 2 + ‖(ψ x : ℂ)‖ ^ 2) := by
        have a1 : |tr p ψ x| ≤ ‖(ψ x : ℂ)‖ * ‖p x‖ := by
          rw [tr, abs_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
        have a2 : 2 * |tr p ψ x| ≤ ‖p x‖ ^ 2 + ‖(ψ x : ℂ)‖ ^ 2 := by nlinarith [sq_nonneg (‖p x‖ - ‖(ψ x : ℂ)‖)]
        calc 2 * s * tr p ψ x ≤ |2 * s * tr p ψ x| := le_abs_self _
          _ = |s| * (2 * |tr p ψ x|) := by rw [abs_mul, abs_mul, abs_two]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
      change ‖up p ψ s x‖ ^ 2 ≤ _
      rw [h4]
      linarith
    rw [f2] at h3
    change nsq (up p ψ s) ≤ (1 + |s|) * m + (|s| + s ^ 2) * N + _ at h3
    have h6 : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have h7 : s ^ 2 * N ≤ |s| * N := mul_le_mul_of_nonneg_right h6 N0
    simp only [zero_mul, add_zero] at h3
    nlinarith
  have main : ∀ s : ℝ, 0 < s → s ≤ 1 → s * (m + 2 * N) ≤ 1 - m → 0 ≤ e + s ^ 2 * e' := by
    intro s s0 s1 s2
    have b1 := hmin _ _ (hp.add_mul hψ (s : ℂ)) (small s (by rwa [abs_of_pos s0]) (by rwa [abs_of_pos s0]))
    have b2 := hmin _ _ (hp.add_mul hψ ((-s : ℝ) : ℂ)) (small (-s) (by rwa [abs_neg, abs_of_pos s0]) (by rwa [abs_neg, abs_of_pos s0]))
    have c1 := att_para hp hψ s
    have c2 := DD_para hp hψ s
    have c3 : gsq (fun a x => g a x + (s : ℂ) * k a x) + gsq (fun a x => g a x + ((-s : ℝ) : ℂ) * k a x) = 2 * gsq g + 2 * s ^ 2 * gsq k := by
      simp only [gsq]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => nsq_para (hp.hg a) (hψ.hg a) s
    simp only [en] at b1 b2
    have c4 : 0 ≤ s ^ 2 * (e + s ^ 2 * e') := by
      simp only [e, e']
      have c1' := congrArg (fun t => Z * t) c1
      linear_combination (1 / 2 : ℝ) * b1 + (1 / 2 : ℝ) * b2 + (1 / 2 : ℝ) * c3 - c1' + (1 / 2 : ℝ) * c2
    exact nonneg_of_mul_nonneg_right c4 (by positivity)
  have lim : Tendsto (fun s : ℝ => e + s ^ 2 * e') (𝓝[>] 0) (𝓝 e) := by
    have : Tendsto (fun s : ℝ => e + s ^ 2 * e') (𝓝 0) (𝓝 (e + 0 ^ 2 * e')) := Continuous.tendsto (by fun_prop) _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  have d0 : 0 < min 1 ((1 - m) / (m + 2 * N + 1)) := lt_min one_pos (div_pos (by linarith) (by linarith))
  filter_upwards [Ioo_mem_nhdsGT d0] with s hs
  refine main s hs.1 (hs.2.le.trans (min_le_left _ _)) ?_
  have h1 := hs.2.le.trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith)] at h1
  nlinarith [hs.1]

/-- The exchange-type term is small compared with the direct one for spread-out test functions. -/
theorem exch {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : W p g) {ψ om : E3 → ℝ} {k kom : Fin 3 → E3 → ℂ}
    (hψ : W (fun x => (ψ x : ℂ)) k) (hom : W (fun x => (om x : ℂ)) kom) (ψ0 : ∀ x, 0 ≤ ψ x) (ψ1 : ∀ x, ψ x ≤ 1) {K : ℝ}
    (hK : ∀ x, ‖x‖ ≤ K → 1 ≤ om x ^ 2) {θ : ℝ} (hθ : 0 < θ) :
    DD (tr p ψ) (tr p ψ) ≤ DD (sq p) (sq fun x => (om x : ℂ)) +
      θ⁻¹ * DD (sq (indicator {x | K < ‖x‖} p)) (sq fun x => (ψ x : ℂ)) + θ * DD (sq p) (sq fun x => (ψ x : ℂ)) := by
  set p2 := indicator {x : E3 | K < ‖x‖} p
  have hS : MeasurableSet {x : E3 | K < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have m2 : MemLp p2 2 volume := hp.hf.indicator hS
  set β := sq fun x => (ψ x : ℂ)
  set w := sq fun x => (om x : ℂ)
  have i1 : Icou (sq p) w := (DD_bound hp.hf hom).1
  have i2 : Icou (sq p2) β := (DD_bound m2 hψ).1
  have i3 : Icou (sq p) β := (DD_bound hp.hf hψ).1
  obtain ⟨f1, f2⟩ := int3 i1 i2 i3 (1 / 2) (1 / 2 * θ⁻¹) (1 / 2 * θ)
  obtain ⟨g1, g2⟩ := int3 i1.symm i2.symm i3.symm (1 / 2) (1 / 2 * θ⁻¹) (1 / 2 * θ)
  have pw : ∀ z : E3 × E3, tr p ψ z.1 * tr p ψ z.2 / dist z.1 z.2 ≤
      (1 / 2 * (sq p z.1 * w z.2 / dist z.1 z.2) + 1 / 2 * θ⁻¹ * (sq p2 z.1 * β z.2 / dist z.1 z.2) + 1 / 2 * θ * (sq p z.1 * β z.2 / dist z.1 z.2)) +
      (1 / 2 * (w z.1 * sq p z.2 / dist z.1 z.2) + 1 / 2 * θ⁻¹ * (β z.1 * sq p2 z.2 / dist z.1 z.2) + 1 / 2 * θ * (β z.1 * sq p z.2 / dist z.1 z.2)) := by
    rintro ⟨x, y⟩
    have young : ∀ A B : ℝ, A * B ≤ 1 / 2 * θ⁻¹ * A ^ 2 + 1 / 2 * θ * B ^ 2 := by
      intro A B
      have h1 : 0 ≤ θ⁻¹ * (A - θ * B) ^ 2 := by positivity
      have h2 : θ⁻¹ * (A - θ * B) ^ 2 = θ⁻¹ * A ^ 2 - 2 * (θ⁻¹ * θ) * (A * B) + (θ⁻¹ * θ) * θ * B ^ 2 := by ring
      rw [h2, inv_mul_cancel₀ hθ.ne'] at h1
      linarith
    have ti : θ⁻¹ > 0 := inv_pos.mpr hθ
    have eb : ∀ x, β x = ψ x ^ 2 := fun x => by simp [β, sq, Complex.norm_real]
    have ew : ∀ x, w x = om x ^ 2 := fun x => by simp [w, sq, Complex.norm_real]
    have tl : tr p ψ x * tr p ψ y ≤ (ψ x * ‖p x‖) * (ψ y * ‖p y‖) := by
      have a : ∀ x, |tr p ψ x| ≤ ψ x * ‖p x‖ := fun x => by
        rw [tr, abs_mul, abs_of_nonneg (ψ0 x)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (ψ0 x)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (a x) (a y) (abs_nonneg _) (mul_nonneg (ψ0 x) (norm_nonneg _))
    have num : tr p ψ x * tr p ψ y ≤ (1 / 2 * (sq p x * w y) + 1 / 2 * θ⁻¹ * (sq p2 x * β y) + 1 / 2 * θ * (sq p x * β y)) +
        (1 / 2 * (w x * sq p y) + 1 / 2 * θ⁻¹ * (β x * sq p2 y) + 1 / 2 * θ * (β x * sq p y)) := by
      refine tl.trans ?_
      have n1 : 0 ≤ sq p x * w y := mul_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _)
      have n2 : 0 ≤ θ⁻¹ * (sq p2 x * β y) := mul_nonneg ti.le (mul_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _))
      have n3 : 0 ≤ θ * (sq p x * β y) := mul_nonneg hθ.le (mul_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _))
      have n4 : 0 ≤ w x * sq p y := mul_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _)
      have n5 : 0 ≤ θ⁻¹ * (β x * sq p2 y) := mul_nonneg ti.le (mul_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _))
      have n6 : 0 ≤ θ * (β x * sq p y) := mul_nonneg hθ.le (mul_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _))
      by_cases hx : K < ‖x‖
      · have ex : sq p2 x = ‖p x‖ ^ 2 := by simp only [sq, p2, indicator_of_mem (show x ∈ {x : E3 | K < ‖x‖} from hx)]
        have h1 := young (‖p x‖ * ψ y) (ψ x * ‖p y‖)
        rw [ex, eb, eb] at *
        simp only [sq] at *
        nlinarith
      by_cases hy : K < ‖y‖
      · have ey : sq p2 y = ‖p y‖ ^ 2 := by simp only [sq, p2, indicator_of_mem (show y ∈ {x : E3 | K < ‖x‖} from hy)]
        have h1 := young (ψ x * ‖p y‖) (‖p x‖ * ψ y)
        rw [ey, eb, eb] at *
        simp only [sq] at *
        nlinarith
      · have h1 := hK x (not_lt.mp hx)
        have h2 := hK y (not_lt.mp hy)
        have h3 : (ψ x * ‖p x‖) * (ψ y * ‖p y‖) ≤ ‖p x‖ * ‖p y‖ :=
          mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (ψ1 x)) (mul_le_of_le_one_left (norm_nonneg _) (ψ1 y))
            (mul_nonneg (ψ0 y) (norm_nonneg _)) (norm_nonneg _)
        have h4 : ‖p x‖ ^ 2 ≤ sq p x * w y := by rw [ew]; exact le_mul_of_one_le_right (by positivity) h2
        have h5 : ‖p y‖ ^ 2 ≤ w x * sq p y := by rw [ew]; exact le_mul_of_one_le_left (by positivity) h1
        nlinarith [sq_nonneg (‖p x‖ - ‖p y‖)]
    calc tr p ψ x * tr p ψ y / dist x y ≤ _ / dist x y := div_le_div_of_nonneg_right num dist_nonneg
      _ = _ := by simp only; ring
  have h := integral_mono (Icou_tr hp hψ) (f1.add g1) pw
  have h' := integral_add f1 g1
  simp only [Pi.add_apply] at h
  rw [h', f2, g2] at h
  have s1 := DD_symm (sq p) w
  have s2 := DD_symm (sq p2) β
  have s3 := DD_symm (sq p) β
  simp only [DD] at s1 s2 s3 h ⊢
  rw [← s1, ← s2, ← s3] at h
  linarith

lemma W.zero : W (fun _ => 0) (fun _ _ => 0) :=
  ⟨MemLp.zero' , fun _ => MemLp.zero', fun ψ _ _ a => by simp⟩

lemma att_split {f u : E3 → ℂ} {g k : Fin 3 → E3 → ℂ} (hf : W f g) (hu : W u k) {t : ℝ} (ht : 0 < t) :
    att f ≤ (1 + t) * att u + (1 + t⁻¹) * att (fun x => f x + ((-1 : ℝ) : ℂ) * u x) := by
  have hq := hf.add_mul hu ((-1 : ℝ) : ℂ)
  have i0 : Integrable (fun _ : E3 => (0 : ℝ)) volume := integrable_zero _ _ _
  obtain ⟨f1, f2⟩ := int3 (att_int hu) (att_int hq) i0 (1 + t) (1 + t⁻¹) 0
  have h := integral_mono (att_int hf) f1 fun x => ?_
  · rw [f2] at h
    simpa [att] using h
  · have a : ‖f x‖ ≤ ‖u x‖ + ‖f x + ((-1 : ℝ) : ℂ) * u x‖ := by
      have := norm_add_le (u x) (f x + ((-1 : ℝ) : ℂ) * u x)
      have e : u x + (f x + ((-1 : ℝ) : ℂ) * u x) = f x := by push_cast; ring
      rwa [e] at this
    set A := ‖u x‖
    set B := ‖f x + ((-1 : ℝ) : ℂ) * u x‖
    have b : ‖f x‖ ^ 2 ≤ (1 + t) * A ^ 2 + (1 + t⁻¹) * B ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
      have c : 0 ≤ t⁻¹ * (t * A - B) ^ 2 := by positivity
      have d : t⁻¹ * (t * A - B) ^ 2 = (t⁻¹ * t) * t * A ^ 2 - 2 * (t⁻¹ * t) * (A * B) + t⁻¹ * B ^ 2 := by ring
      rw [d, inv_mul_cancel₀ ht.ne'] at c
      nlinarith
    calc ‖f x‖ ^ 2 / ‖x‖ ≤ ((1 + t) * A ^ 2 + (1 + t⁻¹) * B ^ 2) / ‖x‖ := div_le_div_of_nonneg_right b (norm_nonneg _)
      _ = _ := by simp only [zero_mul, add_zero]; ring

/-- The relaxed problem, over the unit ball, has a minimiser. -/
theorem relaxed {Z : ℝ} (hZ : 0 ≤ Z) : ∃ (p : E3 → ℂ) (g : Fin 3 → E3 → ℂ), W p g ∧ nsq p ≤ 1 ∧
    ∀ u k, W u k → nsq u ≤ 1 → en Z p g ≤ en Z u k := by
  let S : Set ℝ := {e | ∃ (u : E3 → ℂ) (k : Fin 3 → E3 → ℂ), W u k ∧ nsq u ≤ 1 ∧ en Z u k = e}
  have low : ∀ u k, W u k → nsq u ≤ 1 → 1 / 2 * gsq k - 2 * Z ^ 2 ≤ en Z u k := by
    intro u k h h1
    have a := att_le h (Z := 2 * Z) (by positivity)
    have b := DD_nonneg u u
    have c : (2 * Z) ^ 2 / 2 * nsq u ≤ 2 * Z ^ 2 := by nlinarith [sq_nonneg Z]
    simp only [en]; linarith
  have Sne : S.Nonempty := ⟨_, _, _, W.zero, by simp [nsq], rfl⟩
  have Sb : BddBelow S := ⟨-(2 * Z ^ 2), by
    rintro e ⟨u, k, h, h1, rfl⟩
    linarith [low u k h h1, gsq_nonneg k]⟩
  obtain ⟨e, e1, e2, e3⟩ := exists_seq_tendsto_sInf Sne Sb
  choose f g h h1 he using e3
  let M := max 1 (2 * (e 0 + 2 * Z ^ 2))
  have hF : ∀ n, nsq (f n) ≤ M := fun n => (h1 n).trans (le_max_left _ _)
  have hG : ∀ n, gsq (g n) ≤ M := fun n => by
    have a := low _ _ (h n) (h1 n)
    have b : e n ≤ e 0 := e1 (Nat.zero_le n)
    rw [he n] at a
    exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨φ, p1, u, k, hu, ⟨L, l1, l2⟩, ⟨Lg, l3, l4⟩, l5⟩ := weak_W f g h M hF hG
  have L1 : L ≤ 1 := le_of_tendsto' l1 fun n => h1 _
  have LM : Lg ≤ M := le_of_tendsto' l3 fun n => hG _
  have M1 : 1 ≤ M := le_max_left _ _
  let q : ℕ → E3 → ℂ := fun n x => f (φ n) x + ((-1 : ℝ) : ℂ) * u x
  let gq : ℕ → Fin 3 → E3 → ℂ := fun n a x => g (φ n) a x + ((-1 : ℝ) : ℂ) * k a x
  have hq : ∀ n, W (q n) (gq n) := fun n => (h _).add_mul hu _
  have qF : ∀ n, nsq (q n) ≤ 4 * M := fun n => by
    have a := nsq_para (h (φ n)).hf hu.hf 1
    have b := nsq_nonneg (fun x => f (φ n) x + ((1 : ℝ) : ℂ) * u x)
    have c := hF (φ n)
    change _ + nsq (q n) = _ at a
    linarith
  have qG : ∀ n, gsq (gq n) ≤ 4 * M := fun n => by
    have a : ∀ a, nsq (gq n a) ≤ 2 * nsq (g (φ n) a) + 2 * nsq (k a) := fun a => by
      have a1 := nsq_para ((h (φ n)).hg a) (hu.hg a) 1
      have b := nsq_nonneg (fun x => g (φ n) a x + ((1 : ℝ) : ℂ) * k a x)
      change _ + nsq (gq n a) = _ at a1
      linarith
    have b : gsq (gq n) ≤ 2 * gsq (g (φ n)) + 2 * gsq k := by
      simp only [gsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => a i
    linarith [hG (φ n)]
  have qw : ∀ w, MemLp w 2 volume → Tendsto (fun n => ∫ x, q n x * w x) atTop (𝓝 0) := by
    intro w hw
    have a := (l5 w hw).add_const (((-1 : ℝ) : ℂ) * ∫ x, u x * w x)
    have b : (∫ x, u x * w x) + ((-1 : ℝ) : ℂ) * ∫ x, u x * w x = 0 := by push_cast; ring
    rw [b] at a
    refine a.congr fun n => ?_
    have j1 : Integrable (fun x => f (φ n) x * w x) volume := (h _).hf.integrable_mul hw
    have j2 : Integrable (fun x => ((-1 : ℝ) : ℂ) * (u x * w x)) volume := (hu.hf.integrable_mul hw).const_mul _
    rw [← integral_const_mul, ← integral_add j1 j2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [q]; ring
  have loc := loc_strong q gq hq (4 * M) qF qG qw
  obtain ⟨χ, c1, c2⟩ := ae_sub q (fun n => (hq n).hf) loc
  have an := (att_null q gq hq (4 * M) qF qG loc).comp c1.tendsto_atTop
  have ae1 : ∀ᵐ x, Tendsto (fun n => sq (f (φ (χ n))) x) atTop (𝓝 (sq u x)) := by
    filter_upwards [c2] with x hx
    have a : Tendsto (fun n => f (φ (χ n)) x) atTop (𝓝 (u x)) := by
      have := hx.add_const (u x)
      rw [zero_add] at this
      refine this.congr fun n => ?_
      simp only [q]; push_cast; ring
    exact a.norm.pow 2
  have t1 : Tendsto (fun n => φ (χ n)) atTop atTop := p1.tendsto_atTop.comp c1.tendsto_atTop
  have key : ∀ t : ℝ, 0 < t → DD (sq u) (sq u) ≤ sInf S - Lg + 2 * Z * ((1 + t) * att u) := by
    intro t ht
    refine (fatou_bound (μ := (volume : Measure E3).prod volume)
      (F := fun n z => sq (f (φ (χ n))) z.1 * sq (f (φ (χ n))) z.2 / dist z.1 z.2) (f := fun z => sq u z.1 * sq u z.2 / dist z.1 z.2)
      (B := fun n => e (φ (χ n)) - gsq (g (φ (χ n))) + 2 * Z * ((1 + t) * att u + (1 + t⁻¹) * att (q (χ n)))) (fun n z => ?_)
      (fun n => (DD_bound (h _).hf (h _)).1) (fun n => ?_) ?_ ?_).2
    · exact div_nonneg (mul_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _)) dist_nonneg
    · have a := he (φ (χ n))
      have b := mul_le_mul_of_nonneg_left (att_split (h (φ (χ n))) hu ht) (show 0 ≤ 2 * Z by positivity)
      simp only [en, DD] at a
      simp only [q]
      linarith
    · have a := ((e2.comp t1).sub (l3.comp c1.tendsto_atTop)).add ((((an.const_mul (1 + t⁻¹)).const_add ((1 + t) * att u))).const_mul (2 * Z))
      simpa [Function.comp_def] using a
    · have a1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E3)) (ν := (volume : Measure E3))).ae ae1
      have a2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E3)) (ν := (volume : Measure E3))).ae ae1
      filter_upwards [a1, a2] with z b1 b2
      exact (b1.mul b2).div_const _
  have fin : en Z u k ≤ sInf S := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have a0 := att_nonneg u
    have a := key (ε / (2 * Z * att u + 1)) (by positivity)
    have b : ε / (2 * Z * att u + 1) * (2 * Z * att u) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    simp only [en]
    nlinarith
  exact ⟨u, k, hu, l2.trans L1, fun v kv hv hv1 => fin.trans (csInf_le Sb ⟨v, kv, hv, hv1, rfl⟩)⟩

/-- Radial Gaussian moments. -/
lemma rad {b s : ℝ} (hb : 0 < b) (hs : -3 < s) : Integrable (fun x : E3 => ‖x‖ ^ s * Real.exp (-b * ‖x‖ ^ 2)) volume ∧
    ∫ x : E3, ‖x‖ ^ s * Real.exp (-b * ‖x‖ ^ 2) =
      3 * (volume : Measure E3).real (ball 0 1) * (b ^ (-(s + 3) / 2) * (1 / 2) * Real.Gamma ((s + 3) / 2)) := by
  have hd : Module.finrank ℝ E3 = 3 := by simp
  have e : ∀ y ∈ Ioi (0 : ℝ), y ^ (2 : ℕ) • (y ^ s * Real.exp (-b * y ^ 2)) = y ^ (s + 2) * Real.exp (-b * y ^ (2 : ℝ)) := by
    intro y hy
    rw [Real.rpow_add hy, Real.rpow_two, smul_eq_mul]
    ring
  constructor
  · rw [integrable_fun_norm_addHaar (μ := (volume : Measure E3)) (f := fun y => y ^ s * Real.exp (-b * y ^ 2)), hd]
    refine IntegrableOn.congr_fun ?_ (fun y hy => (e y hy).symm) measurableSet_Ioi
    have := (integrable_rpow_mul_exp_neg_mul_sq hb (show -1 < s + 2 by linarith)).integrableOn (s := Ioi 0)
    simpa only [Real.rpow_two] using this
  · rw [integral_fun_norm_addHaar volume fun y => y ^ s * Real.exp (-b * y ^ 2), hd, setIntegral_congr_fun measurableSet_Ioi e,
      integral_rpow_mul_exp_neg_mul_rpow two_pos (show -1 < s + 2 by linarith) hb]
    have e2 : s + 2 + 1 = s + 3 := by ring
    rw [e2]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring

/-- The Gaussian test function of width `1 / r`. -/
noncomputable def ga (r : ℝ) (x : E3) : ℝ := Real.exp (-(r ^ 2 / 2) * ‖x‖ ^ 2)

lemma ga_sq (r : ℝ) (x : E3) : ga r x ^ 2 = Real.exp (-(r ^ 2) * ‖x‖ ^ 2) := by
  rw [ga, ← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma ga_fderiv (r : ℝ) (x : E3) (a : Fin 3) : HasFDerivAt (ga r) (ga r x • ((-(r ^ 2 / 2)) • (2 • innerSL ℝ x))) x :=
  (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-(r ^ 2 / 2))).exp

lemma ga_contDiff (r : ℝ) : ContDiff ℝ 1 (ga r) := (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

lemma ga_dir (r : ℝ) (x : E3) (a : Fin 3) : fderiv ℝ (ga r) x (ev a) = -(r ^ 2) * x a * ga r x := by
  rw [(ga_fderiv r x a).fderiv]
  have : innerSL ℝ x (ev a) = x a := by simp [EuclideanSpace.inner_single_right]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, this]
  push_cast; ring

/-- All the Gaussian integrals that are needed. -/
theorem gauss : ∃ κ : ℝ, 0 < κ ∧ ∀ r : ℝ, 0 < r → ∃ k : Fin 3 → E3 → ℂ, W (fun x => (ga r x : ℂ)) k ∧
    nsq (fun x => (ga r x : ℂ)) = κ * (Real.sqrt Real.pi / 2) / r ^ 3 ∧ gsq k = κ * (3 * Real.sqrt Real.pi / 4) / r ∧
    att (fun x => (ga r x : ℂ)) = κ / r ^ 2 := by
  have V0 : 0 < (volume : Measure E3).real (ball 0 1) := 
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨3 * (volume : Measure E3).real (ball 0 1) / 2, by positivity, fun r hr => ?_⟩
  have hb : 0 < r ^ 2 := by positivity
  have g1 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have g2 : Real.Gamma (5 / 2) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g1]; ring
  have pw : ∀ n : ℕ, (r ^ 2) ^ (-(n : ℝ) / 2) = (r ^ n)⁻¹ := fun n => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r n, ← Real.rpow_neg hr.le]
    congr 1; push_cast; ring
  obtain ⟨a1, a2⟩ := rad hb (show (-3 : ℝ) < 0 by norm_num)
  obtain ⟨b1, b2⟩ := rad hb (show (-3 : ℝ) < 2 by norm_num)
  obtain ⟨c1, c2⟩ := rad hb (show (-3 : ℝ) < -1 by norm_num)
  have p3 := pw 3
  have p5 := pw 5
  have p2 := pw 2
  norm_num at p3 p5 p2
  norm_num [g1, g2, p3, p5, p2] at a1 a2 b1 b2 c1 c2
  have n1 : ∀ x : E3, ‖(ga r x : ℂ)‖ ^ 2 = Real.exp (-(r ^ 2 * ‖x‖ ^ 2)) := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ga_sq, neg_mul]
  have cg : Continuous (ga r) := (ga_contDiff r).continuous
  have cx : ∀ a : Fin 3, Continuous fun x : E3 => x a := fun a => (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous
  let k : Fin 3 → E3 → ℂ := fun a x => ((-(r ^ 2) * x a * ga r x : ℝ) : ℂ)
  have ck : ∀ a, Continuous (k a) := fun a => Complex.continuous_ofReal.comp ((continuous_const.mul (cx a)).mul cg)
  have n2 : ∀ a x, ‖k a x‖ ^ 2 = r ^ 4 * (x a ^ 2 * Real.exp (-(r ^ 2 * ‖x‖ ^ 2))) := fun a x => by
    simp only [k]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ga_sq, neg_mul]; ring
  have n3 : ∀ x : E3, ∑ a, x a ^ 2 = ‖x‖ ^ 2 := fun x => (EuclideanSpace.real_norm_sq_eq x).symm
  have b1' : Integrable (fun x : E3 => ‖x‖ ^ 2 * Real.exp (-(r ^ 2 * ‖x‖ ^ 2))) volume := by simpa using b1
  have ik : ∀ a, Integrable (fun x => ‖k a x‖ ^ 2) volume := fun a => by
    refine (b1'.const_mul (r ^ 4)).mono' ((ck a).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), n2]
    have : x a ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← n3]; exact Finset.single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    gcongr
  have hW : W (fun x => (ga r x : ℂ)) k := by
    refine ⟨?_, fun a => ?_, ?_⟩
    · refine (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp cg).aestronglyMeasurable).mpr ?_
      refine Integrable.congr ?_ (Eventually.of_forall fun x => (n1 x).symm)
      simpa using a1
    · exact (memLp_two_iff_integrable_sq_norm (ck a).aestronglyMeasurable).mpr (ik a)
    · intro φ h1 h2 a
      obtain ⟨d1, d2⟩ := dtest h1 h2 a
      have cd : Continuous fun x => fderiv ℝ (ga r) x (ev a) := ((ga_contDiff r).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3)) (f := ga r) (g := φ) (v := ev a)
        ((cd.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left) ((cg.mul d1).integrable_of_hasCompactSupport d2.mul_left)
        ((cg.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left)
        (fun x _ => (ga_contDiff r).differentiable one_ne_zero x) (fun x _ => h1.differentiable one_ne_zero x)
      have l : ∫ x, (ga r x : ℂ) * (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ) = ((∫ x, ga r x * fderiv ℝ φ x (ev a) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (Eventually.of_forall fun x => by push_cast; rfl)
      have l2 : ∫ x, k a x * (φ x : ℂ) = ((∫ x, fderiv ℝ (ga r) x (ev a) * φ x : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [ga_dir, k]; push_cast; rfl
      rw [l, l2, ibp]; push_cast; rfl
  refine ⟨k, hW, ?_, ?_, ?_⟩
  · simp only [nsq, n1]
    rw [show (∫ x : E3, Real.exp (-(r ^ 2 * ‖x‖ ^ 2))) = _ from by simpa using a2]
    field_simp
  · simp only [gsq, nsq]
    rw [← integral_finsetSum _ fun a _ => ik a]
    simp only [n2, ← Finset.mul_sum, ← Finset.sum_mul, n3]
    rw [integral_const_mul, show (∫ x : E3, ‖x‖ ^ 2 * Real.exp (-(r ^ 2 * ‖x‖ ^ 2))) = _ from by simpa using b2]
    field_simp
  · simp only [att, n1]
    have e : ∀ x : E3, Real.exp (-(r ^ 2 * ‖x‖ ^ 2)) / ‖x‖ = ‖x‖ ^ (-1 : ℝ) * Real.exp (-(r ^ 2 * ‖x‖ ^ 2)) := fun x => by
      rw [Real.rpow_neg_one]; ring
    simp only [e]
    rw [show (∫ x : E3, ‖x‖ ^ (-1 : ℝ) * Real.exp (-(r ^ 2 * ‖x‖ ^ 2))) = _ from by simpa using c2]
    field_simp

/-- The mass of a square integrable function outside a large ball is small. -/
lemma tail {p : E3 → ℂ} (hp : MemLp p 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, nsq (indicator {x | K < ‖x‖} p) ≤ δ := by
  have hS : ∀ n : ℕ, MeasurableSet {x : E3 | (n : ℝ) < ‖x‖} := fun n => measurableSet_lt measurable_const measurable_norm
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure E3))
    (F := fun (n : ℕ) x => ‖indicator {x : E3 | (n : ℝ) < ‖x‖} p x‖ ^ 2) (f := fun _ => 0) (fun x => ‖p x‖ ^ 2)
    (fun n => ((hp.1.indicator (hS n)).norm.pow 2)) (sq_int hp)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2)
    (Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : x ∉ {x : E3 | (n : ℝ) < ‖x‖} := not_lt.mpr (hN.trans (by exact_mod_cast hn))
      rw [indicator_of_notMem this]; simp)
  rw [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hδ)).exists
  exact ⟨n, le_of_lt hn⟩

/-- For charge at least two the relaxed minimiser has full mass. -/
theorem full_mass {Z : ℝ} (hZ : 2 ≤ Z) {p : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hp : W p g) (h1 : nsq p ≤ 1)
    (hmin : ∀ u k, W u k → nsq u ≤ 1 → en Z p g ≤ en Z u k) : nsq p = 1 := by
  by_contra hne
  have hlt : nsq p < 1 := lt_of_le_of_ne h1 hne
  obtain ⟨κ, κ0, hg⟩ := gauss
  obtain ⟨K, hK⟩ := tail hp.hf (show (0 : ℝ) < 1 / 10000 by norm_num)
  set p2 := indicator {x : E3 | K < ‖x‖} p
  have hS : MeasurableSet {x : E3 | K < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have m2 : MemLp p2 2 volume := hp.hf.indicator hS
  -- the comparison function on the ball of radius `K`
  let om : E3 → ℝ := fun x => Real.exp (K ^ 2 / 2) * ga 1 x
  obtain ⟨k1, w1, -⟩ := hg 1 one_pos
  have hom : W (fun x => (om x : ℂ)) (fun a x => 0 + ((Real.exp (K ^ 2 / 2) : ℝ) : ℂ) * k1 a x) := by
    have := W.zero.add_mul w1 ((Real.exp (K ^ 2 / 2) : ℝ) : ℂ)
    have e : (fun x => (om x : ℂ)) = fun x => 0 + ((Real.exp (K ^ 2 / 2) : ℝ) : ℂ) * (ga 1 x : ℂ) := by
      funext x; simp only [om]; push_cast; ring
    rw [e]; exact this
  have om1 : ∀ x : E3, ‖x‖ ≤ K → 1 ≤ om x ^ 2 := by
    intro x hx
    have a : 1 ≤ om x := by
      simp only [om, ga]
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith [norm_nonneg x]
    nlinarith
  set C := DD (sq p) (sq fun x => (om x : ℂ))
  have C0 : 0 ≤ C := DD_nonneg p _
  set s := Real.sqrt Real.pi
  have s0 : 0 < s := Real.sqrt_pos.mpr Real.pi_pos
  have s2 : s ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have main : ∀ r : ℝ, 0 < r → 0 ≤ κ * (3 * s / 4) * r - κ * (17 / 10) + 4 * C * r ^ 2 := by
    intro r hr
    obtain ⟨k, w, n1, n2, n3⟩ := hg r hr
    set J := Real.sqrt (gsq k * nsq fun x => (ga r x : ℂ)) with hJ
    have J1 : J ≤ 11 / 10 * κ / r ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [n1, n2]
      have e : κ * (3 * s / 4) / r * (κ * (s / 2) / r ^ 3) = (3 * s ^ 2 / 8) * (κ ^ 2 / r ^ 4) := by field_simp; ring
      have e' : (11 / 10 * κ / r ^ 2) ^ 2 = 121 / 100 * (κ ^ 2 / r ^ 4) := by field_simp; ring
      rw [e, e', s2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [Real.pi_lt_d2]
    have J0 : 0 ≤ J := Real.sqrt_nonneg _
    have a0 : 0 < nsq fun x => (ga r x : ℂ) := by rw [n1]; positivity
    have b0 : 0 < gsq k := by rw [n2]; positivity
    have d1 : DD (sq p) (sq fun x => (ga r x : ℂ)) ≤ J :=
      (DD_sharp hp.hf w a0 b0).trans (mul_le_of_le_one_left J0 h1)
    have d2 : DD (sq p2) (sq fun x => (ga r x : ℂ)) ≤ 1 / 10000 * J :=
      (DD_sharp m2 w a0 b0).trans (mul_le_mul_of_nonneg_right hK J0)
    have ga0 : ∀ x, 0 ≤ ga r x := fun x => (Real.exp_pos _).le
    have ga1 : ∀ x, ga r x ≤ 1 := fun x => Real.exp_le_one_iff.mpr (by
      have : 0 ≤ r ^ 2 / 2 * ‖x‖ ^ 2 := by positivity
      linarith)
    have d3 := exch hp w hom ga0 ga1 om1 (show (0 : ℝ) < 1 / 100 by norm_num)
    have d4 := variation hp hlt hmin w
    change DD (tr p (ga r)) (tr p (ga r)) ≤ C + _ * DD (sq p2) _ + _ at d3
    norm_num at d3
    rw [n2, n3] at d4
    have d5 : 4 * (κ / r ^ 2) ≤ 2 * Z * (κ / r ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have d6 : 0 ≤ κ * (3 * s / 4) / r - κ * (17 / 10) / r ^ 2 + 4 * C := by
      have e1 : 11 / 10 * κ / r ^ 2 = 11 / 10 * (κ / r ^ 2) := by ring
      have e2 : κ * (17 / 10) / r ^ 2 = 17 / 10 * (κ / r ^ 2) := by ring
      have q0 : 0 ≤ κ / r ^ 2 := by positivity
      rw [e1] at J1
      rw [e2]
      linarith
    have d7 := mul_nonneg d6 (sq_nonneg r)
    have e : (κ * (3 * s / 4) / r - κ * (17 / 10) / r ^ 2 + 4 * C) * r ^ 2 = κ * (3 * s / 4) * r - κ * (17 / 10) + 4 * C * r ^ 2 := by
      field_simp
    rwa [e] at d7
  set A := κ * (3 * s / 4)
  have A0 : 0 < A := by positivity
  have r0 : 0 < κ / (A + 4 * C + κ) := by positivity
  have r1 : κ / (A + 4 * C + κ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have r2 : κ / (A + 4 * C + κ) * (A + 4 * C + κ) = κ := div_mul_cancel₀ _ (by positivity)
  have m := main _ r0
  set r := κ / (A + 4 * C + κ)
  have r3 : 4 * C * r ^ 2 ≤ 4 * C * r := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

lemma inner2_self {f : E3 → ℂ} : inner2 f f = (nsq f : ℂ) := by
  rw [inner2, nsq, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.star_def, Complex.conj_mul']
  push_cast; rfl

lemma energy_eq {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : W f g) (Z : ℝ) :
    2 * ((1 / 2 : ℝ) * dirichlet f - ∫ x, Z / ‖x‖ * ‖f x‖ ^ 2) + ∫ x, ∫ y, ‖f x‖ ^ 2 * ‖f y‖ ^ 2 / dist x y = en Z f g := by
  have e : ∫ x, Z / ‖x‖ * ‖f x‖ ^ 2 = Z * att f := by
    rw [att, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [e, DD_iter h, dirichlet_eq h, en]; ring

/-- Existence of a restricted minimiser for every charge at least two. -/
theorem exists_minimiser {Z : ℝ} (hZ : 2 ≤ Z) : ∃ (p : E3 → ℂ) (g : Fin 3 → E3 → ℂ), W p g ∧ inner2 p p = 1 ∧
    ∀ u k, W u k → inner2 u u = 1 → en Z p g ≤ en Z u k := by
  obtain ⟨p, g, h1, h2, h3⟩ := relaxed (show 0 ≤ Z by linarith)
  have h4 := full_mass hZ h1 h2 h3
  refine ⟨p, g, h1, by rw [inner2_self, h4]; simp, fun u k hu hu1 => h3 u k hu (le_of_eq ?_)⟩
  rw [inner2_self] at hu1
  exact_mod_cast hu1

/-- The hypothesis, word for word. -/
theorem target :
    let V := fun f : E3 → ℂ =>
      MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g
    let e := fun (Z : ℕ) (f : E3 → ℂ) =>
      (1 / 2 : ℝ) * dirichlet f - ∫ x, (Z : ℝ) / ‖x‖ * ‖f x‖ ^ 2
    let E := fun (Z : ℕ) (p : E3 → ℂ) =>
      2 * e Z p + ∫ x, ∫ y, ‖p x‖ ^ 2 * ‖p y‖ ^ 2 / dist x y
    ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
      ∃ p, V p ∧ inner2 p p = 1 ∧ ∀ u, V u → inner2 u u = 1 → E Z p ≤ E Z u := by
  intro V e E Z hZ _
  obtain ⟨p, g, h1, h2, h3⟩ := exists_minimiser (Z := (Z : ℝ)) (by exact_mod_cast hZ)
  refine ⟨p, ⟨h1.hf, g, h1.hg, h1.hw⟩, h2, ?_⟩
  rintro u ⟨u1, k, u2, u3⟩ hu
  have w : W u k := ⟨u1, u2, u3⟩
  simp only [E, e]
  rw [energy_eq h1, energy_eq w]
  exact h3 u k w hu

end HartreeMin

/-- The restricted Hartree minimum of two electrons is attained for every charge from 2 to 34. -/
theorem OMA.solution : OMA.R_helium_hartree_fock_ground_state_unique_R1.H1 := HartreeMin.target
