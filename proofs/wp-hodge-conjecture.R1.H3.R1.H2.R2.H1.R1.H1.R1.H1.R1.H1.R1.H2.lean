import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! On every complex line, summing the four rotations cancels all three
low-degree Taylor coefficients. The higher-order Schwarz lemma upgrades
this local cancellation to a uniform estimate. -/

open Complex Filter Metric Asymptotics
open scoped Topology

private def rotations (f : ℂ → ℂ) (z : ℂ) :=
  f z + f (-z) + f (I * z) + f (-(I * z))

private lemma fourth_order (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    (fun z => rotations f z - rotations f 0) =o[𝓝 0] (fun z => ‖z - 0‖ ^ 3) := by
  obtain ⟨F, hF, eq⟩ := (hf.analyticAt 0).exists_eq_sum_add_pow_mul 4
  have h : (fun z => rotations f z - rotations f 0) =
      fun z => (z * rotations F z) * z ^ 3 := by
    funext z
    unfold rotations
    simp only [mul_zero, neg_zero]
    rw [eq z, eq (-z), eq (I * z), eq (-(I * z)), eq 0]
    simp only [Finset.sum_range_succ, smul_eq_mul, iteratedDeriv_zero]
    ring_nf
    simp only [I_pow_four, I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]
    ring
  have hc : ContinuousAt (rotations F) 0 := by
    have ct := hF.continuousAt
    unfold rotations
    have ca : ContinuousAt (fun z : ℂ => F (-z)) 0 :=
      ct.comp_of_eq (by fun_prop) (by simp)
    have cb : ContinuousAt (fun z : ℂ => F (I*z)) 0 :=
      ct.comp_of_eq (by fun_prop) (by simp)
    have cc : ContinuousAt (fun z : ℂ => F (-(I*z))) 0 :=
      ct.comp_of_eq (by fun_prop) (by simp)
    exact ((ct.add ca).add cb).add cc
  have ht : (fun z => z * rotations F z) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
    apply (isLittleO_one_iff ℝ).mpr
    simpa [Pi.mul_def] using (continuousAt_id.mul hc).tendsto
  rw [h]
  have ho : (fun z : ℂ => z ^ 3) =O[𝓝 0] (fun z => ‖z‖ ^ 3) := by
    apply (isBigO_refl (fun z : ℂ => z ^ 3) (𝓝 0)).norm_right.congr (fun _ => rfl)
    exact fun z => _root_.norm_pow z 3
  simpa only [one_mul, sub_zero] using ht.mul_isBigO ho

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n E P hP
  let D (x : E × E) := P (x.1 + x.2) + P (x.1 - x.2) +
    P (x.1 + I • x.2) + P (x.1 - I • x.2) - 4 * P x.1
  have cD : Continuous D := by
    have := hP.continuous
    unfold D
    fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) 3).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn cD.continuousOn
  refine ⟨max C 1, by simp, ?_⟩
  intro u h hu hh
  by_cases hh0 : h = 0
  · simp [hh0, show P u + P u + P u + P u - 4 * P u = 0 by ring]
  have pos := norm_pos_iff.mpr hh0
  let f (z : ℂ) := P (u + z • h)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hg : Differentiable ℂ (rotations f) := by unfold rotations; fun_prop
  have eq (z : ℂ) : rotations f z - rotations f 0 = D (u, z • h) := by
    simp only [rotations, f, D, mul_zero, neg_zero, zero_smul, add_zero, neg_smul,
      mul_smul, sub_eq_add_neg]
    ring
  have maps : Set.MapsTo (rotations f) (ball 0 (1 / ‖h‖))
      (closedBall (rotations f 0) (max C 1)) := by
    intro z hz
    rw [mem_ball_iff_norm, sub_zero, lt_div_iff₀ pos] at hz
    rw [mem_closedBall_iff_norm, eq]
    exact (hC _ ⟨by simpa [mem_closedBall_iff_norm] using hu,
      by simpa [mem_closedBall_iff_norm, norm_smul] using hz.le⟩).trans (le_max_left _ _)
  have h1 : (1 : ℂ) ∈ ball 0 (1 / ‖h‖) := by
    rw [mem_ball_iff_norm, sub_zero, norm_one, lt_div_iff₀ pos]
    linarith
  have hbound := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hg.differentiableOn maps
    (fourth_order f hf) h1
  simpa [dist_eq_norm_sub, eq, D] using hbound
