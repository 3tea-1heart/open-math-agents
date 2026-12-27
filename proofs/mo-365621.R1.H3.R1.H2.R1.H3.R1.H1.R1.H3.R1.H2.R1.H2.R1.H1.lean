import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

open Complex Set Metric

private lemma norm_cpow_neg_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : 0 < w.re) :
    ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
  have hnegw : (-w : ℂ) ≠ 0 := by
    intro h
    have hre : (-w).re = 0 := by rw [h]; simp
    simp only [Complex.neg_re] at hre
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set S : Set ℝ := Set.Icc (n : ℝ) ((n : ℝ) + 1)
  have hS_conv : Convex ℝ S := convex_Icc (n : ℝ) ((n : ℝ) + 1)
  have hderiv : ∀ t ∈ S,
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) S t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    exact (hasDerivAt_ofReal_cpow_const ht_pos.ne' hnegw).hasDerivWithinAt
  have hbound : ∀ t ∈ S, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-w - 1).re = -w.re - 1 := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    exact Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by linarith)
  have hx_mem : ((n : ℝ) + 1) ∈ S := ⟨by linarith, le_rfl⟩
  have hy_mem : (n : ℝ) ∈ S := ⟨le_rfl, by linarith⟩
  have hmvt := hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx_mem hy_mem
  have hdist : ‖(n : ℝ) - ((n : ℝ) + 1)‖ = 1 := by
    rw [Real.norm_eq_abs]
    have : (n : ℝ) - ((n : ℝ) + 1) = -1 := by ring
    rw [this, abs_neg, abs_one]
  have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [hcast, hdist, mul_one] at hmvt
  exact hmvt

private lemma differentiableOn_term (M : ℕ → ℝ) (hM0 : M 0 = 0) (n : ℕ) (U : Set ℂ) :
    DifferentiableOn ℂ
      (fun s : ℂ => (M n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))) U := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [hM0, Complex.ofReal_zero, zero_mul]
    exact differentiableOn_const 0
  · have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hn1_c : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hd1 : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) :=
      (differentiable_id.neg).const_cpow (Or.inl hn_c)
    have hd2 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
      (differentiable_id.neg).const_cpow (Or.inl hn1_c)
    exact ((differentiable_const (M n : ℂ)).mul (hd1.sub hd2)).differentiableOn

theorem prove_H1 :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro M σ C hσ hC hM0 hMbd
  intro s₀ hs₀
  have hs₀_re : σ < s₀.re := hs₀
  set r : ℝ := (s₀.re - σ) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  set σ₁ : ℝ := (s₀.re + σ) / 2
  have hσ₁_gt : σ < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁_pos : 0 < σ₁ := lt_trans hσ hσ₁_gt
  set U : Set ℂ := Metric.ball s₀ r
  have hU_open : IsOpen U := isOpen_ball
  set R : ℝ := ‖s₀‖ + r
  have hR_nn : 0 ≤ R := by positivity
  let u : ℕ → ℝ := fun n =>
    if n = 0 then 0 else (C * R) * ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹
  have hu_summable : Summable u := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hmul : Summable (fun n : ℕ => (C * R) * ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹) :=
      hbase.mul_left (C * R)
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmul
    · dsimp only [u]
      split_ifs
      · exact le_rfl
      · positivity
    · dsimp only [u]
      split_ifs
      · positivity
      · exact le_rfl
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖(M n : ℂ) * (((n : ℂ) ^ (-w)) - (((n + 1 : ℕ) : ℂ) ^ (-w)))‖ ≤ u n := by
    intro n w hw
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hM0, u]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hdist : ‖w - s₀‖ < r := by
        simpa [U, Metric.mem_ball, dist_eq_norm] using hw
      have hw_re_ge : σ₁ ≤ w.re := by
        have habs : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
        have h1 : -(w.re - s₀.re) ≤ ‖w - s₀‖ := le_trans (neg_le_abs _) habs
        dsimp only [σ₁, r] at *
        linarith
      have hw_re_pos : 0 < w.re := lt_of_lt_of_le hσ₁_pos hw_re_ge
      have hw_norm_le : ‖w‖ ≤ R := by
        have htri : ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
        rw [htri]
        have := norm_add_le (w - s₀) s₀
        dsimp only [R]
        linarith
      have hdiff_le := norm_cpow_neg_sub_succ_le hn1 hw_re_pos
      have hM_le : ‖(M n : ℂ)‖ ≤ C * (n : ℝ) ^ σ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hMbd n hn1
      have hpow_le : (n : ℝ) ^ (-w.re - 1) ≤ (n : ℝ) ^ (-σ₁ - 1) := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hterm_le : ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ R * (n : ℝ) ^ (-σ₁ - 1) := by
        calc ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖
            ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := hdiff_le
          _ ≤ R * (n : ℝ) ^ (-σ₁ - 1) :=
              mul_le_mul hw_norm_le hpow_le (Real.rpow_nonneg hn_pos.le _) hR_nn
      have hprod_eq : (C * (n : ℝ) ^ σ) * (R * (n : ℝ) ^ (-σ₁ - 1)) = u n := by
        dsimp only [u]
        rw [if_neg hn]
        have hadd : (n : ℝ) ^ σ * (n : ℝ) ^ (-σ₁ - 1) = ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹ := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
          congr 1
          ring
        calc (C * (n : ℝ) ^ σ) * (R * (n : ℝ) ^ (-σ₁ - 1))
            = (C * R) * ((n : ℝ) ^ σ * (n : ℝ) ^ (-σ₁ - 1)) := by ring
          _ = (C * R) * ((n : ℝ) ^ (1 + (σ₁ - σ)))⁻¹ := by rw [hadd]
      rw [norm_mul, ← hprod_eq]
      exact mul_le_mul hM_le hterm_le (norm_nonneg _) (by positivity)
  have hdiffU : DifferentiableOn ℂ
      (fun s : ℂ => ∑' n : ℕ, (M n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_summable
      (fun n => differentiableOn_term M hM0 n U) hU_open hF_le
  exact (hdiffU.differentiableAt (hU_open.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1.prove_H1
