import OMAReductions.R_wpc_isometric_immersion_hyperbolic_plane_r4_R1
import Mathlib.Analysis.Calculus.SmoothSeries

-- Step wpc-isometric-immersion-hyperbolic-plane-r4.R1.H2: hypothesis H2 of reduction wpc-isometric-immersion-hyperbolic-plane-r4.R1
-- Credit: @Stewasev

namespace OMA.Proof_wpc_isometric_immersion_hyperbolic_plane_r4_R1_H2

open scoped ContDiff

variable {U : Set (ℝ × ℝ)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {g : ℕ → ℝ × ℝ → F}

private lemma tsum_deriv (hU : IsOpen U) (hU' : IsPreconnected U) (hg : ∀ k, ContDiffOn ℝ ∞ (g k) U)
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ k, ∀ p ∈ U, ‖iteratedFDeriv ℝ m (g k) p‖ ≤ C * (1 / 2) ^ k)
    {p} (hp : p ∈ U) :
    Summable (fun k => fderiv ℝ (g k) p) ∧
      HasFDerivAt (fun q => ∑' k, g k q) (∑' k, fderiv ℝ (g k) p) p := by
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h0 h1
  have hs := summable_geometric_two.mul_left C1
  refine ⟨.of_norm_bounded hs fun k => h1 k p hp,
    hasFDerivAt_tsum_of_isPreconnected hs hU hU' (fun k q hq => ?_) h1 hp
      (.of_norm_bounded (summable_geometric_two.mul_left C0) fun k => h0 k p hp) hp⟩
  exact (((hg k).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt

private lemma tsum_smooth (hU : IsOpen U) (hU' : IsPreconnected U) (n : ℕ)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) U)
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ k, ∀ p ∈ U, ‖iteratedFDeriv ℝ m (g k) p‖ ≤ C * (1 / 2) ^ k) :
    ContDiffOn ℝ n (fun q => ∑' k, g k q) U := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C, h⟩ := hb 0
    simp only [norm_iteratedFDeriv_zero] at h
    exact contDiffOn_zero.2 <| continuousOn_tsum (fun k => (hg k).continuousOn)
      (summable_geometric_two.mul_left C) h
  | succ n ih =>
    have hd := fun p (hp : p ∈ U) => (tsum_deriv hU hU' hg hb hp).2
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp,
        (ih (fun k => (hg k).fderiv_of_isOpen hU le_rfl) fun m => ?_).congr fun p hp => (hd p hp).fderiv⟩
    simpa only [norm_iteratedFDeriv_fderiv] using hb (m + 1)

end OMA.Proof_wpc_isometric_immersion_hyperbolic_plane_r4_R1_H2

open Set ContDiff OMA.S_wpc_isometric_immersion_hyperbolic_plane_r4
  OMA.Proof_wpc_isometric_immersion_hyperbolic_plane_r4_R1_H2 in
theorem OMA.solution : OMA.R_wpc_isometric_immersion_hyperbolic_plane_r4_R1.H2 := by
  intro F hsmooth hcauchy
  refine ⟨fun q => F 0 q + ∑' k, (F (k + 1) q - F k q),
    fun n => contDiffOn_of_locally_contDiffOn fun p hp => ?_, fun p hp v => ?_⟩
  all_goals
    have hp2 : 0 < p.2 := hp
    obtain ⟨r, hr⟩ := exists_nat_gt (|p.1| + p.2 + 1 / p.2)
    have := abs_nonneg p.1
    have := one_div_pos.2 hp2
    let U : Set (ℝ × ℝ) := Ioo (-(r + 1 : ℝ)) (r + 1) ×ˢ Ioo (1 / (r + 2 : ℝ)) (r + 2)
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hU' : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hpU : p ∈ U :=
      ⟨abs_lt.mp (by linarith), (one_div_lt (by positivity) hp2).2 (by linarith), by linarith⟩
    have hsub : U ⊆ upperHalfPlane := fun q hq => lt_trans (by positivity) hq.2.1
    have hF : ∀ k, ContDiffOn ℝ ∞ (F k) U := fun k => (contDiffOn_infty.2 (hsmooth k)).mono hsub
    have hg := fun k => (hF (k + 1)).sub (hF k)
    have hb := fun m => (hcauchy m r).imp fun C h k q (hq : q ∈ U) =>
      h k q (hsub hq) (abs_le.2 ⟨hq.1.1.le, hq.1.2.le⟩) hq.2.1.le hq.2.2.le
  · exact ⟨U, hU, hpU,
      (((hsmooth 0 n).mono hsub).add (tsum_smooth hU hU' n hg hb)).mono inter_subset_right⟩
  · have hd : ∀ k, DifferentiableAt ℝ (F k) p := fun k =>
      ((hF k).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
    obtain ⟨hs, hS⟩ := tsum_deriv hU hU' hg hb hpU
    rw [((hd 0).hasFDerivAt.fun_add hS).fderiv]
    have h := (hs.hasSum.tendsto_sum_nat.const_add (fderiv ℝ (F 0) p)).congr
      (f₂ := fun k => fderiv ℝ (F k) p) fun k => by
        simp only [fderiv_fun_sub (hd _) (hd _), Finset.sum_range_sub (fun i => fderiv ℝ (F i) p),
          add_sub_cancel]
    exact (((continuous_eval_const v).tendsto _).comp h).norm.pow 2
