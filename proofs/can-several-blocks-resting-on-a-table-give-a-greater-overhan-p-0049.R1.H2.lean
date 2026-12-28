import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Attainable comparison function for single-base overhang stacks (`H2`)

Author: Xavier Butler (with AI research assistance)

We prove `OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H2`
using the explicit comparison function
`g(w) = Real.log w + 2 / Real.sqrt w - (5 / 12) / w - 1076 / 1000`.
The single-base stack assembly primitives (`Open`, `shift`, `step`, `One`, `close`,
`one_block`, `column`, `finish`) follow the `OMA.Grow` pattern from
`proofs/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H3.lean`
(credit: `@vince-gonzalez`).
-/

namespace OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H2

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

/-! ## Part 1: Explicit comparison function `g` and its two functional inequalities -/

/-- Explicit comparison function `g(w) = log w + 2/√w - 5/(12w) - 1076/1000`. -/
noncomputable def gFun (w : ℝ) : ℝ :=
  Real.log w + 2 / Real.sqrt w - (5 / 12 : ℝ) / w - (1076 / 1000 : ℝ)

/-- Elementary quadratic lower bound `x - x^2 / 2 ≤ log (1 + x)` for `0 ≤ x`. -/
private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (1 / (1 + t) - (1 - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have hadd : HasDerivAt (fun u : ℝ => (1 : ℝ) + u) 1 t := (hasDerivAt_id t).const_add 1
      have hcomp := (Real.hasDerivAt_log (by linarith : (1 + t : ℝ) ≠ 0)).comp t hadd
      exact hcomp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - t) t := by
      have ha := hasDerivAt_id t
      have hb := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      exact (ha.sub hb).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine Real.continuousOn_log.comp (by fun_prop) ?_
      intro t ht; simp only [Set.mem_Ici] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      rw [(hderiv t ht).deriv]
      have hpos : (0 : ℝ) < 1 + t := by linarith
      rw [sub_nonneg, le_div_iff₀ hpos]
      nlinarith
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, add_zero, Real.log_one, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at h0
  linarith

/-- Lower boundary inequality: `1 - (1/2)/w ≤ gFun w` for all `w ≥ 1`. -/
private lemma gFun_lower (w : ℝ) (hw : 1 ≤ w) : 1 - (1 / 2 : ℝ) / w ≤ gFun w := by
  have hw0 : (0 : ℝ) < w := by linarith
  set s := Real.sqrt w
  have hs1 : (1 : ℝ) ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hw
  have hs0 : (0 : ℝ) < s := by linarith
  have hsq : s ^ 2 = w := Real.sq_sqrt hw0.le
  have hlogw : Real.log w = 2 * Real.log (13 / 12 : ℝ) + 2 * Real.log (s / (13 / 12 : ℝ)) := by
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    have hsplit : s = (13 / 12 : ℝ) * (s / (13 / 12 : ℝ)) := by ring
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by norm_num) (div_ne_zero hs0.ne' (by norm_num))]
    ring
  have hlog13 : (23 / 288 : ℝ) ≤ Real.log (13 / 12 : ℝ) := by
    have h := sub_sq_div_two_le_log_one_add (by norm_num : (0 : ℝ) ≤ 1 / 12)
    have h1 : (1 : ℝ) + 1 / 12 = 13 / 12 := by norm_num
    rw [h1] at h
    linarith
  have hlog_ratio : 1 - (13 / 12 : ℝ) / s ≤ Real.log (s / (13 / 12 : ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hs0 (by norm_num : (0 : ℝ) < 13 / 12))
    rwa [inv_div] at h
  have hinv : (1 : ℝ) / w = (1 / s) ^ 2 := by
    rw [← hsq]; field_simp
  have hsq_nonneg : (0 : ℝ) ≤ (1 / 12 : ℝ) * (1 / s - 1) ^ 2 := by positivity
  unfold gFun
  have hrew : (5 / 12 : ℝ) / w = (5 / 12 : ℝ) * (1 / s) ^ 2 := by rw [div_eq_mul_inv, ← one_div, hinv]
  have hrew2 : (1 / 2 : ℝ) / w = (1 / 2 : ℝ) * (1 / s) ^ 2 := by rw [div_eq_mul_inv, ← one_div, hinv]
  have hrew3 : (2 : ℝ) / s = 2 * (1 / s) := by ring
  have hrew4 : (13 / 12 : ℝ) / s = (13 / 12 : ℝ) * (1 / s) := by ring
  rw [hlogw, hrew, hrew2, hrew3]
  rw [hrew4] at hlog_ratio
  nlinarith

/-- Key single-variable discriminant inequality for `r ≥ 1`:
`12 * (r - 1)^2 / (5 * r^2 + 1) ≤ 2 * log r - (1 - 1 / r^2)`. -/
private lemma disc_ineq {r : ℝ} (hr : 1 ≤ r) :
    12 * (r - 1) ^ 2 / (5 * r ^ 2 + 1) ≤ 2 * Real.log r - (1 - 1 / r ^ 2) := by
  let F : ℝ → ℝ := fun t => 2 * Real.log t - (1 - 1 / t ^ 2) - 12 * (t - 1) ^ 2 / (5 * t ^ 2 + 1)
  have hderiv : ∀ t : ℝ, 1 < t →
      HasDerivAt F (2 * (t - 1) ^ 3 * (25 * t ^ 3 + 15 * t ^ 2 + 3 * t + 1) /
        (t ^ 3 * (5 * t ^ 2 + 1) ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hd_pos : 5 * t ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun u : ℝ => 2 * Real.log u) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul 2
    have h2 : HasDerivAt (fun u : ℝ => 1 - 1 / u ^ 2) (2 / t ^ 3) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by ring)
      have hd := (hasDerivAt_const t (1 : ℝ)).div hp (pow_ne_zero 2 ht0)
      exact ((hasDerivAt_const t (1 : ℝ)).sub hd).congr_deriv (by field_simp; ring)
    have hnum : HasDerivAt (fun u : ℝ => 12 * (u - 1) ^ 2) (24 * (t - 1)) t := by
      have hu : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hp := (hasDerivAt_pow 2 (t - 1)).comp t hu
      exact (hp.const_mul 12).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ => 5 * u ^ 2 + 1) (10 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul 5
      exact (hp.add_const 1).congr_deriv (by ring)
    have h3 := hnum.div hden hd_pos
    exact ((h1.sub h2).sub h3).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn F (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
      · refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono ?_)
        intro t ht; simp only [Set.mem_Ici] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
      · refine ContinuousOn.sub continuousOn_const (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
        intro t ht; simp only [Set.mem_Ici] at ht; positivity
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        intro t ht; simp only [Set.mem_Ici] at ht; positivity
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      rw [(hderiv t ht).deriv]
      have ht1 : (0 : ℝ) ≤ t - 1 := by linarith
      have htpos : (0 : ℝ) < t := by linarith
      positivity
  have h0 : F 1 ≤ F r := hmono (Set.mem_Ici.mpr le_rfl) hr hr
  simp only [F, Real.log_one, mul_zero, one_pow, div_one, sub_self,
    zero_pow (by decide : 2 ≠ 0), zero_div] at h0
  linarith

/-- Step difference inequality: `1 - (min v u + 1/2) / u ≤ gFun u - gFun v`. -/
private lemma gFun_diff (u v : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hvu : v ≤ u + 1 / 2) :
    1 - (min v u + 1 / 2) / u ≤ gFun u - gFun v := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  by_cases hle : v ≤ u
  · rw [min_eq_left hle]
    set x := Real.sqrt u
    set y := Real.sqrt v
    have hx1 : (1 : ℝ) ≤ x := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hu
    have hy1 : (1 : ℝ) ≤ y := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hv
    have hx0 : (0 : ℝ) < x := by linarith
    have hy0 : (0 : ℝ) < y := by linarith
    have hxy : y ≤ x := Real.sqrt_le_sqrt hle
    have hx2 : x ^ 2 = u := Real.sq_sqrt hu0.le
    have hy2 : y ^ 2 = v := Real.sq_sqrt hv0.le
    set r := x / y
    have hr1 : (1 : ℝ) ≤ r := (one_le_div hy0).mpr hxy
    have hr0 : (0 : ℝ) < r := by linarith
    have hlog : Real.log u - Real.log v = 2 * Real.log r := by
      rw [← Real.log_div hu0.ne' hv0.ne', ← hx2, ← hy2, ← div_pow, Real.log_pow, Nat.cast_ofNat]
    have hdisc := disc_ineq hr1
    set D : ℝ := (5 / 12 : ℝ) * (r ^ 2 - 1) + 1 / 2
    have hD_pos : (0 : ℝ) < D := by
      have : (0 : ℝ) ≤ r ^ 2 - 1 := by nlinarith
      dsimp only [D]; linarith
    have hD_eq : 12 * (r - 1) ^ 2 / (5 * r ^ 2 + 1) = (r - 1) ^ 2 / D := by
      have h5 : (5 * r ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      have hDne : D ≠ 0 := hD_pos.ne'
      rw [div_eq_div_iff h5 hDne]
      dsimp only [D]; ring
    rw [hD_eq] at hdisc
    have hcomp : (0 : ℝ) ≤ D * (1 / x - (r - 1) / D) ^ 2 := by positivity
    have halg :
        gFun u - gFun v - (1 - (v + 1 / 2) / u) =
          (2 * Real.log r - (1 - 1 / r ^ 2) - (r - 1) ^ 2 / D) +
            D * (1 / x - (r - 1) / D) ^ 2 := by
      unfold gFun
      rw [show Real.log u + 2 / x - (5 / 12 : ℝ) / u - 1076 / 1000 -
            (Real.log v + 2 / y - (5 / 12 : ℝ) / v - 1076 / 1000) =
          (Real.log u - Real.log v) + (2 / x - 2 / y) - (5 / 12 : ℝ) / u + (5 / 12 : ℝ) / v by ring]
      rw [hlog, ← hx2, ← hy2]
      have hDne : D ≠ 0 := hD_pos.ne'
      have h1 : (2 / x - 2 / y) - (5 / 12 : ℝ) / x ^ 2 + (5 / 12 : ℝ) / y ^ 2 -
          (1 - (y ^ 2 + 1 / 2) / x ^ 2) =
          -(1 - 1 / r ^ 2) - 2 * (r - 1) / x + D / x ^ 2 := by
        dsimp only [D, r]; field_simp; ring
      have h2 : -(r - 1) ^ 2 / D + D * (1 / x - (r - 1) / D) ^ 2 =
          -2 * (r - 1) / x + D / x ^ 2 := by
        field_simp; ring
      calc 2 * Real.log r + (2 / x - 2 / y) - (5 / 12 : ℝ) / x ^ 2 + (5 / 12 : ℝ) / y ^ 2 -
            (1 - (y ^ 2 + 1 / 2) / x ^ 2)
          = 2 * Real.log r + ((2 / x - 2 / y) - (5 / 12 : ℝ) / x ^ 2 + (5 / 12 : ℝ) / y ^ 2 -
            (1 - (y ^ 2 + 1 / 2) / x ^ 2)) := by ring
        _ = 2 * Real.log r + (-(1 - 1 / r ^ 2) - 2 * (r - 1) / x + D / x ^ 2) := by rw [h1]
        _ = 2 * Real.log r - (1 - 1 / r ^ 2) + (-(r - 1) ^ 2 / D + D * (1 / x - (r - 1) / D) ^ 2) := by
            rw [h2]; ring
        _ = (2 * Real.log r - (1 - 1 / r ^ 2) - (r - 1) ^ 2 / D) + D * (1 / x - (r - 1) / D) ^ 2 := by ring
    linarith
  · push Not at hle
    rw [min_eq_right hle.le]
    set a := Real.sqrt u
    set b := Real.sqrt v
    have ha1 : (1 : ℝ) ≤ a := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hu
    have hb1 : (1 : ℝ) ≤ b := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hv
    have ha0 : (0 : ℝ) < a := by linarith
    have hb0 : (0 : ℝ) < b := by linarith
    have hab : a ≤ b := Real.sqrt_le_sqrt hle.le
    have ha2 : a ^ 2 = u := Real.sq_sqrt hu0.le
    have hb2 : b ^ 2 = v := Real.sq_sqrt hv0.le
    have hcorr : 2 / b - (5 / 12 : ℝ) / v ≤ 2 / a - (5 / 12 : ℝ) / u := by
      rw [← ha2, ← hb2]
      have h1 : 2 / a - (5 / 12 : ℝ) / a ^ 2 - (2 / b - (5 / 12 : ℝ) / b ^ 2) =
          (b - a) * (24 * a * b - 5 * (a + b)) / (12 * a ^ 2 * b ^ 2) := by
        field_simp; ring
      have hnum : (0 : ℝ) ≤ 24 * a * b - 5 * (a + b) := by nlinarith
      have hba : (0 : ℝ) ≤ b - a := by linarith
      have hnn : (0 : ℝ) ≤ (b - a) * (24 * a * b - 5 * (a + b)) / (12 * a ^ 2 * b ^ 2) := by
        positivity
      linarith
    have hlog_ub : Real.log v - Real.log u ≤ (1 / 2 : ℝ) / u := by
      rw [← Real.log_div hv0.ne' hu0.ne']
      calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
        _ = (v - u) / u := by field_simp
        _ ≤ (1 / 2 : ℝ) / u := div_le_div_of_nonneg_right (by linarith) hu0.le
    have hrhs : 1 - (u + 1 / 2) / u = -((1 / 2 : ℝ) / u) := by field_simp; ring
    rw [hrhs]
    unfold gFun
    linarith

/-- Elementary upper bound `2 * log s ≤ s - 1 / s` for `1 ≤ s`. -/
private lemma two_mul_log_le_sub_inv {s : ℝ} (hs : 1 ≤ s) :
    2 * Real.log s ≤ s - 1 / s := by
  let F : ℝ → ℝ := fun t => t - 1 / t - 2 * Real.log t
  have hderiv : ∀ t : ℝ, 1 < t → HasDerivAt F ((t - 1) ^ 2 / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun u : ℝ => 1 / u) (-1 / t ^ 2) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0
      exact hd.congr_deriv (by simp)
    have h3 : HasDerivAt (fun u : ℝ => 2 * Real.log u) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul 2
    exact ((h1.sub h2).sub h3).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn F (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · refine ContinuousOn.sub (ContinuousOn.sub (by fun_prop) ?_) ?_
      · refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
        intro t ht; simp only [Set.mem_Ici] at ht; linarith
      · refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono ?_)
        intro t ht; simp only [Set.mem_Ici] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      rw [(hderiv t ht).deriv]
      positivity
  have h0 : F 1 ≤ F s := hmono (Set.mem_Ici.mpr le_rfl) hs hs
  simp only [F, div_one, sub_self, Real.log_one, mul_zero] at h0
  linarith

/-- For all `M ≥ 50`, the 13-block extension gain `(132 / 10) / (M + 13)` exceeds
`gFun (M + 12) - gFun (M - 1)`. -/
private lemma gFun_step13 (M : ℕ) (hM : 50 ≤ M) :
    gFun ((M + 13 : ℕ) - 1 : ℝ) - gFun ((M : ℝ) - 1) ≤ (132 / 10 : ℝ) / ((M : ℝ) + 13) := by
  have hMr : (50 : ℝ) ≤ M := by exact_mod_cast hM
  set u : ℝ := (M : ℝ) - 1
  set v : ℝ := u + 13
  have hu49 : (49 : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu0 : (0 : ℝ) < u := by linarith
  have hv0 : (0 : ℝ) < v := by dsimp only [v]; linarith
  have hcast : ((M + 13 : ℕ) : ℝ) - 1 = v := by push_cast; dsimp only [v, u]; ring
  rw [hcast]
  have hM13 : (M : ℝ) + 13 = u + 14 := by dsimp only [u]; ring
  rw [hM13]
  set a := Real.sqrt u
  set b := Real.sqrt v
  have ha7 : (7 : ℝ) ≤ a := by
    have h49 : (7 : ℝ) = Real.sqrt 49 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h49]; exact Real.sqrt_le_sqrt hu49
  have ha0 : (0 : ℝ) < a := by linarith
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu0.le
  have hb2 : b ^ 2 = v := Real.sq_sqrt hv0.le
  have hab : a < b := Real.sqrt_lt_sqrt hu0.le (by dsimp only [v]; linarith)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog : Real.log v - Real.log u ≤ 13 / (a * b) := by
    rw [← Real.log_div hv0.ne' hu0.ne', ← hb2, ← ha2, ← div_pow, Real.log_pow, Nat.cast_ofNat]
    have hba1 : (1 : ℝ) ≤ b / a := (one_le_div ha0).mpr hab.le
    have h := two_mul_log_le_sub_inv hba1
    have heq : b / a - 1 / (b / a) = 13 / (a * b) := by
      have hbv : b ^ 2 - a ^ 2 = 13 := by rw [hb2, ha2]; dsimp only [v]; ring
      field_simp; linarith
    linarith
  -- Elementary algebraic inequalities for `a = √u ≥ 7`, `b = √(u + 13)`:
  have hbv : b ^ 2 = u + 13 := hb2
  have hba_ub : b - a ≤ 13 / (2 * a) := by
    have h1 : (b - a) * (b + a) = 13 := by nlinarith [ha2, hbv]
    have h2 : (b - a) * (2 * a) ≤ 13 := by nlinarith [hab]
    exact (le_div_iff₀ (by linarith)).mpr h2
  have hab_ub : a * b ≤ u + 13 / 2 := by
    have h1 : a * (b - a) ≤ 13 / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hba_ub ha0.le
      have h3 : a * (13 / (2 * a)) = 13 / 2 := by field_simp
      linarith
    nlinarith [ha2]
  have hab_lb : u ≤ a * b := by nlinarith [ha2, hab]
  have h2a1 : b + a ≤ 2 * a + 1 := by
    have : 13 / (2 * a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hba_prod : 13 ≤ (b - a) * (2 * a + 1) := by
    have h1 : (b - a) * (b + a) = 13 := by nlinarith [ha2, hbv]
    nlinarith [hab]
  -- Direct positive denominator check for `13/(a*b) + 2/b - 2/a + 65/(12*u*v) ≤ (132/10)/(u+14)`:
  -- First note `(5/12)/u - (5/12)/v = 65/(12*u*(u+13))`, and `2/b - 2/a = -2*(b-a)/(a*b)`.
  -- We bound `(13 - 2*(b-a)) / (a*b) ≤ (13 - 26/(2*a+1)) / u`? Even better:
  -- since `b - a ≥ 13/(2*a+1)` and `a*b ≥ u`,
  -- `(13 - 2*(b-a)) / (a*b)` can be compared directly using `a*b ≥ u`:
  -- Wait: `13/(a*b) ≤ 13/u` and `2*(b-a)/(a*b) ≥ 26 / ((2*a+1)*(u+13/2))`.
  have hab_lb6 : u + 6 ≤ a * b := by
    have hsq : (u + 6) ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow, ha2, hbv]; nlinarith [hu49]
    nlinarith [ha0, hb0]
  have h1 : 13 / (a * b) ≤ 13 / (u + 6) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hab_lb6
  have h2 : 26 / ((2 * a + 1) * (u + 13 / 2)) ≤ 2 / a - 2 / b := by
    have heq : 2 / a - 2 / b = 2 * (b - a) / (a * b) := by field_simp
    rw [heq]
    have hd1 : (0 : ℝ) < (2 * a + 1) * (u + 13 / 2) := by positivity
    have hd2 : (0 : ℝ) < a * b := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [hba_prod, hab_ub, hab]
  have h3 : (5 / 12 : ℝ) / u - (5 / 12 : ℝ) / v = 65 / (12 * u * (u + 13)) := by
    dsimp only [v]; field_simp; ring
  have hmain :
      13 / (u + 6) - 26 / ((2 * a + 1) * (u + 13 / 2)) + 65 / (12 * u * (u + 13)) ≤
        (132 / 10 : ℝ) / (u + 14) := by
    rw [← ha2]
    have hd : (0 : ℝ) <
        60 * a ^ 2 * (2 * a + 1) * (a ^ 2 + 6) * (2 * a ^ 2 + 13) * (a ^ 2 + 13) * (a ^ 2 + 14) := by
      positivity
    have hdiff :
        (132 / 10 : ℝ) / (a ^ 2 + 14) -
          (13 / (a ^ 2 + 6) - 26 / ((2 * a + 1) * (a ^ 2 + 13 / 2)) +
            65 / (12 * a ^ 2 * (a ^ 2 + 13))) =
        (48 * a ^ 9 + 3144 * a ^ 8 - 25036 * a ^ 7 + 90442 * a ^ 6 - 511498 * a ^ 5 +
          817531 * a ^ 4 - 2362984 * a ^ 3 + 2225548 * a ^ 2 - 709800 * a - 354900) /
          (60 * a ^ 2 * (2 * a + 1) * (a ^ 2 + 6) * (2 * a ^ 2 + 13) * (a ^ 2 + 13) * (a ^ 2 + 14)) := by
      field_simp; ring
    have hpoly : (0 : ℝ) ≤
        48 * a ^ 9 + 3144 * a ^ 8 - 25036 * a ^ 7 + 90442 * a ^ 6 - 511498 * a ^ 5 +
          817531 * a ^ 4 - 2362984 * a ^ 3 + 2225548 * a ^ 2 - 709800 * a - 354900 := by
      set t := a - 7
      have ht : 0 ≤ t := by dsimp only [t]; linarith
      have ha_eq : a = t + 7 := by dsimp only [t]; ring
      rw [ha_eq]
      have hexp :
          48 * (t + 7) ^ 9 + 3144 * (t + 7) ^ 8 - 25036 * (t + 7) ^ 7 + 90442 * (t + 7) ^ 6 -
            511498 * (t + 7) ^ 5 + 817531 * (t + 7) ^ 4 - 2362984 * (t + 7) ^ 3 +
            2225548 * (t + 7) ^ 2 - 709800 * (t + 7) - 354900 =
          48 * t ^ 9 + 6168 * t ^ 8 + 235700 * t ^ 7 + 4560222 * t ^ 6 + 52436222 * t ^ 5 +
            378893607 * t ^ 4 + 1719894140 * t ^ 3 + 4639365468 * t ^ 2 +
            6370485450 * t + 2743065675 := by ring
      rw [hexp]
      positivity
    have hq : (0 : ℝ) ≤
        (48 * a ^ 9 + 3144 * a ^ 8 - 25036 * a ^ 7 + 90442 * a ^ 6 - 511498 * a ^ 5 +
          817531 * a ^ 4 - 2362984 * a ^ 3 + 2225548 * a ^ 2 - 709800 * a - 354900) /
          (60 * a ^ 2 * (2 * a + 1) * (a ^ 2 + 6) * (2 * a ^ 2 + 13) * (a ^ 2 + 13) * (a ^ 2 + 14)) :=
      div_nonneg hpoly hd.le
    linarith
  unfold gFun
  linarith


/-! ## Part 2: Single-base stack assembly engine & `group13` extension (`M ≥ 50`)

The `Open` / `shift` / `step` / `One` / `close` / `one_block` / `finish` assembly pattern is
adapted from `proofs/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H3.lean`
(credit: `@vince-gonzalez`). -/

/-- An assembly of `n` blocks whose bottom row consists of `m` blocks with centres `c`, total
loads `W` and first moments `Q`. All higher blocks are balanced. Some centre is at least `z`. -/
private def Open (n m : ℕ) (z : ℝ) (c W Q : Fin m → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℝ) (l : ι → ℕ) (F p : ι → ι → ℝ) (R r : ι → Fin m → ℝ),
    Fintype.card ι + m = n ∧
    (∀ i, 2 ≤ l i ∧ l i ≤ n) ∧
    (∀ i j, i ≠ j → l i = l j → 1 ≤ |x i - x j|) ∧
    (∀ s t, s ≠ t → 1 ≤ |c s - c t|) ∧
    ((∃ i, z ≤ x i) ∨ ∃ s, z ≤ c s) ∧
    (∀ i j, 0 ≤ F i j) ∧ (∀ i s, 0 ≤ R i s) ∧
    (∀ i j, F i j ≠ 0 → l i = l j + 1 ∧ p i j ∈ Set.Icc (x i - 1 / 2) (x i + 1 / 2) ∧
      p i j ∈ Set.Icc (x j - 1 / 2) (x j + 1 / 2)) ∧
    (∀ i s, R i s ≠ 0 → l i = 2 ∧ r i s ∈ Set.Icc (x i - 1 / 2) (x i + 1 / 2) ∧
      r i s ∈ Set.Icc (c s - 1 / 2) (c s + 1 / 2)) ∧
    (∀ i, ∑ j, F i j + ∑ s, R i s = 1 + ∑ k, F k i) ∧
    (∀ i, ∑ j, F i j * p i j + ∑ s, R i s * r i s = x i + ∑ k, F k i * p k i) ∧
    (∀ s, W s = 1 + ∑ k, R k s) ∧ (∀ s, Q s = c s + ∑ k, R k s * r k s)

private lemma shift {n m : ℕ} {z : ℝ} {c W Q : Fin m → ℝ} (h : Open n m z c W Q) (a : ℝ) :
    Open n m (z + a) (fun s => c s + a) W (fun s => Q s + W s * a) := by
  obtain ⟨ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨ι, inferInstance, fun i => x i + a, l, F, fun i j => p i j + a, R, fun i s => r i s + a,
    h1, h2, ?_, ?_, ?_, h6, h7, ?_, ?_, h10, ?_, h12, ?_⟩
  · intro i j ij e; simpa using h3 i j ij e
  · intro i j ij; simpa using h4 i j ij
  · rcases h5 with ⟨i, h⟩ | ⟨i, h⟩
    · exact Or.inl ⟨i, by linarith⟩
    · exact Or.inr ⟨i, by linarith⟩
  · intro i j hf
    obtain ⟨u, ⟨v1, v2⟩, w1, w2⟩ := h8 i j hf
    exact ⟨u, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro i j hf
    obtain ⟨u, ⟨v1, v2⟩, w1, w2⟩ := h9 i j hf
    exact ⟨u, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro i
    have e := h11 i
    have e' := congrArg (· * a) (h10 i)
    simp only [mul_add, add_mul, sum_add_distrib, ← sum_mul] at e' ⊢
    linarith
  · intro s
    have e := h13 s
    have e' := h12 s
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [e, e']; ring

private lemma step {n m m' : ℕ} {z : ℝ} {c W Q : Fin m → ℝ} (h : Open n m z c W Q) (hm : 1 ≤ m')
    (c' W' Q' : Fin m' → ℝ) (f g : Fin m → Fin m' → ℝ)
    (sp : ∀ s t, s ≠ t → 1 ≤ |c' s - c' t|)
    (f0 : ∀ s t, 0 ≤ f s t)
    (up : ∀ s t, f s t * (c s - 1 / 2) ≤ g s t ∧ g s t ≤ f s t * (c s + 1 / 2))
    (dn : ∀ s t, f s t * (c' t - 1 / 2) ≤ g s t ∧ g s t ≤ f s t * (c' t + 1 / 2))
    (ws : ∀ s, ∑ t, f s t = W s) (qs : ∀ s, ∑ t, g s t = Q s)
    (we : ∀ t, W' t = 1 + ∑ s, f s t) (qe : ∀ t, Q' t = c' t + ∑ s, g s t) :
    Open (n + m') m' z c' W' Q' := by
  obtain ⟨ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have fg : ∀ s t, f s t * (g s t / f s t) = g s t := by
    intro s t
    by_cases hf : f s t = 0
    · have a := up s t; rw [hf] at a ⊢; linarith [a.1, a.2]
    · field_simp
  have mid : ∀ a u v : ℝ, 0 ≤ a → a ≠ 0 → a * (v - 1 / 2) ≤ u ∧ u ≤ a * (v + 1 / 2) →
      u / a ∈ Set.Icc (v - 1 / 2) (v + 1 / 2) := by
    intro a u v a0 a1 ⟨e1, e2⟩
    have ap : 0 < a := lt_of_le_of_ne a0 (Ne.symm a1)
    exact ⟨by rw [le_div_iff₀ ap]; linarith, by rw [div_le_iff₀ ap]; linarith⟩
  refine ⟨ι ⊕ Fin m, inferInstance, Sum.elim x c, Sum.elim (fun i => l i + 1) (fun _ => 2),
    Sum.elim (fun i => Sum.elim (F i) (R i)) (fun _ _ => 0),
    Sum.elim (fun i => Sum.elim (p i) (r i)) (fun _ _ => 0),
    Sum.elim (fun _ _ => 0) f,
    Sum.elim (fun _ _ => 0) (fun s t => g s t / f s t), ?_, ?_, ?_, sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1]
  · rintro (i | s)
    · have := h2 i; simp only [Sum.elim_inl]; omega
    · have := s.pos; simp only [Sum.elim_inr]; omega
  · rintro (i | s) (j | t) ij e
    · simp only [Sum.elim_inl] at e ⊢; exact h3 i j (fun h => ij (by rw [h])) (by omega)
    · have := h2 i; simp only [Sum.elim_inl, Sum.elim_inr] at e; omega
    · have := h2 j; simp only [Sum.elim_inl, Sum.elim_inr] at e; omega
    · exact h4 s t (fun h => ij (by rw [h]))
  · rcases h5 with ⟨i, h⟩ | ⟨i, h⟩
    · exact Or.inl ⟨Sum.inl i, h⟩
    · exact Or.inl ⟨Sum.inr i, h⟩
  · rintro (i | s) (j | t)
    · exact h6 i j
    · exact h7 i t
    · exact le_rfl
    · exact le_rfl
  · rintro (i | s) t
    · exact le_rfl
    · exact f0 s t
  · rintro (i | s) (j | t) hf
    · obtain ⟨a, b⟩ := h8 i j hf; exact ⟨by simp only [Sum.elim_inl]; omega, b⟩
    · obtain ⟨a, b⟩ := h9 i t hf; exact ⟨by simp only [Sum.elim_inl, Sum.elim_inr]; omega, b⟩
    · exact (hf rfl).elim
    · exact (hf rfl).elim
  · rintro (i | s) t hf
    · exact (hf rfl).elim
    · exact ⟨rfl, mid _ _ _ (f0 s t) hf (up s t), mid _ _ _ (f0 s t) hf (dn s t)⟩
  · rintro (i | s)
    · simpa [Fintype.sum_sum_type] using h10 i
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero, zero_add]
      rw [ws, h12]
  · rintro (i | s)
    · simpa [Fintype.sum_sum_type] using h11 i
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero, zero_add,
        zero_mul, fg]
      rw [qs, h13]
  · intro t
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add]
    exact we t
  · intro t
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add, zero_mul, fg]
    exact qe t

/-- A single base stack of `n` blocks, shifted so that the table reaction acts at `0`. -/
private def One (n : ℕ) (z : ℝ) : Prop :=
  ∃ c : ℝ, -1 / 2 ≤ c ∧ c ≤ 1 / 2 ∧ Open n 1 z (fun _ => c) (fun _ => n) (fun _ => 0)

private lemma One.mono {n : ℕ} {z z' : ℝ} (h : One n z) (le : z' ≤ z) : One n z' := by
  obtain ⟨c, c1, c2, ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨c, c1, c2, ι, inferInstance, x, l, F, p, R, r, h1, h2, h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases h5 with ⟨i, hi⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨i, le.trans hi⟩
  · exact Or.inr ⟨s, le.trans hs⟩

private lemma close {n : ℕ} {z c q : ℝ} (hn : 0 < n)
    (h : Open n 1 z (fun _ => c) (fun _ => n) (fun _ => q))
    (lo : n * (c - 1 / 2) ≤ q) (hi : q ≤ n * (c + 1 / 2)) : One n (z - q / n) := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e1 : c - 1 / 2 ≤ q / n := by rw [le_div_iff₀ np]; linarith
  have e2 : q / n ≤ c + 1 / 2 := by rw [div_le_iff₀ np]; linarith
  have k := shift h (-(q / n))
  refine ⟨c + -(q / n), by linarith, by linarith, ?_⟩
  have z0 : q + (n : ℝ) * -(q / n) = 0 := by field_simp; ring
  simp only [z0] at k
  exact k

private lemma one_block {n : ℕ} {z : ℝ} (h : One n z) : One (n + 1) (z + (1 / 2) / ((n : ℝ) + 1)) := by
  obtain ⟨c, c1, c2, h⟩ := h
  have np : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k := step h le_rfl (fun _ => -1 / 2) (fun _ => ((n + 1 : ℕ) : ℝ)) (fun _ => -1 / 2) (fun _ _ => n)
    (fun _ _ => 0) (fun s t st => (st (Subsingleton.elim s t)).elim) (fun _ _ => np)
    (fun _ _ => ⟨by nlinarith, by nlinarith⟩) (fun _ _ => ⟨by nlinarith, by nlinarith⟩)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by push_cast; simp; ring) (fun _ => by simp)
  have k' := close (Nat.succ_pos n) k (by push_cast; nlinarith) (by push_cast; nlinarith)
  convert k' using 1
  push_cast; ring

private lemma finish {n : ℕ} {z : ℝ} (hn : 0 < n) (h : One n z) :
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ z + 1 / 2 ≤ overhang hn t := by
  obtain ⟨c, c1, c2, ι, _, x, l, F, p, R, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hc : Fintype.card (ι ⊕ Fin 1) = n := by simp [h1]
  let e : Fin n ≃ ι ⊕ Fin 1 := (Fintype.equivFinOfCardEq hc).symm
  let X : ι ⊕ Fin 1 → ℝ := Sum.elim x (fun _ => c)
  let L : ι ⊕ Fin 1 → ℕ := Sum.elim l (fun _ => 1)
  let G : ι ⊕ Fin 1 → ι ⊕ Fin 1 → ℝ :=
    Sum.elim (fun i => Sum.elim (F i) (R i)) (fun _ _ => 0)
  let P : ι ⊕ Fin 1 → ι ⊕ Fin 1 → ℝ :=
    Sum.elim (fun i => Sum.elim (p i) (r i)) (fun _ _ => 0)
  let T : ι ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 0) (fun _ => n)
  let t : Stack n := ⟨fun i => X (e i), fun i => L (e i)⟩
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have G0 : ∀ a b, 0 ≤ G a b := by
    rintro (i | s) (j | u)
    · exact h6 i j
    · exact h7 i u
    · exact le_rfl
    · exact le_rfl
  have T0 : ∀ a, 0 ≤ T a := by
    rintro (i | s)
    · exact le_rfl
    · exact np.le
  have contact : ∀ a b, G a b ≠ 0 → L a = L b + 1 ∧ P a b ∈ Set.Icc (X a - 1 / 2) (X a + 1 / 2) ∧
      P a b ∈ Set.Icc (X b - 1 / 2) (X b + 1 / 2) := by
    rintro (i | s) (j | u) hf
    · exact h8 i j hf
    · exact h9 i u hf
    · exact (hf rfl).elim
    · exact (hf rfl).elim
  have table : ∀ a, T a ≠ 0 → L a = 0 + 1 ∧ (0 : ℝ) ∈ Set.Icc (X a - 1 / 2) (X a + 1 / 2) := by
    rintro (i | s) hf
    · exact (hf rfl).elim
    · exact ⟨rfl, by simp only [X, Sum.elim_inr]; linarith, by simp only [X, Sum.elim_inr]; linarith⟩
  have force : ∀ a, T a + ∑ b, G a b = 1 + ∑ k, G k a := by
    rintro (i | s)
    · simpa [T, G, Fintype.sum_sum_type] using h10 i
    · have := h12 s
      simp only [T, G, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero]
      exact this
  have moment : ∀ a, ∑ b, G a b * P a b = X a + ∑ k, G k a * P k a := by
    rintro (i | s)
    · simpa [T, G, P, X, Fintype.sum_sum_type] using h11 i
    · have := h13 s
      simp only [G, P, X, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, add_zero,
        zero_mul]
      exact this
  refine ⟨t, ⟨⟨?_, ?_⟩, fun i j => j.elim (T (e i)) (fun b => G (e i) (e b)),
    fun i j => j.elim 0 (fun b => P (e i) (e b)), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    change 1 ≤ L (e i) ∧ L (e i) ≤ n
    rcases e i with j | s
    · have := h2 j; simp only [L, Sum.elim_inl]; omega
    · simp only [L, Sum.elim_inr]; omega
  · intro i j ij
    change L (e i) = L (e j) → 1 ≤ |X (e i) - X (e j)|
    have ne : e i ≠ e j := fun h => ij (e.injective h)
    revert ne
    rcases e i with a | a <;> rcases e j with b | b
    · intro ne q; exact h3 a b (fun h => ne (by rw [h])) q
    · intro ne q; have := h2 a; simp only [L, Sum.elim_inl, Sum.elim_inr] at q; omega
    · intro ne q; have := h2 b; simp only [L, Sum.elim_inl, Sum.elim_inr] at q; omega
    · intro ne; exact (ne (by rw [Subsingleton.elim a b])).elim
  · rintro i (_ | b)
    · exact T0 _
    · exact G0 _ _
  · rintro i (_ | b) hf
    · obtain ⟨a, b⟩ := table (e i) hf; exact ⟨a, b, le_refl (0 : ℝ)⟩
    · exact contact (e i) (e b) hf
  · intro i
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [Equiv.sum_comp e (fun b => G (e i) b), Equiv.sum_comp e (fun b => G b (e i))]
    exact force (e i)
  · intro i
    rw [Fintype.sum_option]
    simp only [Option.elim, mul_zero, zero_add]
    rw [Equiv.sum_comp e (fun b => G (e i) b * P (e i) b),
      Equiv.sum_comp e (fun b => G b (e i) * P b (e i))]
    exact moment (e i)
  · refine ⟨e.symm (Sum.inr 0), ?_, ?_⟩
    · change L (e (e.symm (Sum.inr 0))) = 1; rw [Equiv.apply_symm_apply]; rfl
    · intro i hi
      change L (e i) = 1 at hi
      rw [Equiv.eq_symm_apply]
      revert hi
      rcases e i with a | a
      · intro hi; have := h2 a; simp only [L, Sum.elim_inl] at hi; omega
      · intro _; rw [Subsingleton.elim a 0]
  · have key : ∀ a, z ≤ X a → z + 1 / 2 ≤ overhang hn t := by
      intro a ha
      have := le_sup' (fun i => t.x i + 1 / 2) (mem_univ (e.symm a))
      have ex : t.x (e.symm a) = X a := by
        change X (e (e.symm a)) = X a; rw [Equiv.apply_symm_apply]
      simp only [ex] at this
      unfold overhang
      linarith
    rcases h5 with ⟨i, h⟩ | ⟨i, h⟩
    · exact key (Sum.inl i) h
    · exact key (Sum.inr i) h

private lemma third {α : Type} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma sum2 (f : Fin 2 → ℝ) : ∑ i, f i = f 0 + f 1 := by simp [Fin.sum_univ_two]
private lemma sum3 (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_three]; ring
private lemma sp1 (c : Fin 1 → ℝ) : ∀ s t, s ≠ t → 1 ≤ |c s - c t| :=
  fun s t st => (st (Subsingleton.elim s t)).elim
private lemma sp2 {a b : ℝ} (h : 1 ≤ a - b) :
    ∀ s t : Fin 2, s ≠ t → 1 ≤ |![a, b] s - ![a, b] t| := by
  intro s t st
  fin_cases s <;> fin_cases t
  · exact (st rfl).elim
  · change 1 ≤ |a - b|; exact le_trans h (le_abs_self _)
  · change 1 ≤ |b - a|; exact le_trans (by linarith : 1 ≤ -(b - a)) (neg_le_abs _)
  · exact (st rfl).elim
private lemma sp3 {a b c : ℝ} (h : 1 ≤ a - b) (k : 1 ≤ b - c) :
    ∀ s t : Fin 3, s ≠ t → 1 ≤ |![a, b, c] s - ![a, b, c] t| := by
  intro s t st
  fin_cases s <;> fin_cases t
  · exact (st rfl).elim
  · change 1 ≤ |a - b|; exact le_trans h (le_abs_self _)
  · change 1 ≤ |a - c|; exact le_trans (by linarith) (le_abs_self _)
  · change 1 ≤ |b - a|; exact le_trans (by linarith : 1 ≤ -(b - a)) (neg_le_abs _)
  · exact (st rfl).elim
  · change 1 ≤ |b - c|; exact le_trans k (le_abs_self _)
  · change 1 ≤ |c - a|; exact le_trans (by linarith : 1 ≤ -(c - a)) (neg_le_abs _)
  · change 1 ≤ |c - b|; exact le_trans (by linarith : 1 ≤ -(c - b)) (neg_le_abs _)
  · exact (st rfl).elim

/-- 13 new blocks in rows 2, 3, 3, 2, 2, 1 (top to bottom), valid for all `M ≥ 50`,
gaining `(13259 / 1000) / (M + 13) ≥ (132 / 10) / (M + 13)`. -/
private lemma group13 {M : ℕ} {z : ℝ} (hM : 50 ≤ M) (h : One M z) :
    One (M + 13) (z + (132 / 10 : ℝ) / ((M : ℝ) + 13)) := by
  obtain ⟨c, c1, c2, h⟩ := h
  have v : (50 : ℝ) ≤ M := by exact_mod_cast hM
  have a1 : (M : ℝ) * (c - 1 / 2) ≤ 0 := by nlinarith
  have a2 : 0 ≤ (M : ℝ) * (c + 1 / 2) := by nlinarith
  have h0 := step h (by norm_num) ![(-123/250:ℝ), (-3971/2000:ℝ)] ![(M:ℝ) + (1:ℝ), (1:ℝ)] ![(-123/250:ℝ), (-3971/2000:ℝ)]
    (fun _ => ![(M:ℝ), 0])
    (fun _ => ![0, 0])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s; fin_cases t <;> norm_num)
    (by intro s t; fin_cases s; fin_cases t <;> norm_num; (try constructor) <;> linarith)
    (by intro s t; fin_cases s; fin_cases t <;> norm_num)
    (by intro s; fin_cases s; norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s; norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
  have h1 := step h0 (by norm_num) ![(-951/2000:ℝ), (-2973/2000:ℝ), (-311/125:ℝ)] ![(M:ℝ) + (23/20:ℝ), (57/20:ℝ), (1:ℝ)] ![(-16/125:ℝ), (-8623/2000:ℝ), (-311/125:ℝ)]
    (![![(M:ℝ) + (3/20:ℝ), (17/20:ℝ), (0:ℝ)], ![(0:ℝ), (1:ℝ), (0:ℝ)]])
    (![![(139/400:ℝ), (-1679/2000:ℝ), (0:ℝ)], ![(0:ℝ), (-3971/2000:ℝ), (0:ℝ)]])
    (by apply sp3 <;> norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
  have h2 := step h1 (by norm_num) ![(-23/2000:ℝ), (-1013/1000:ℝ), (-1007/500:ℝ)] ![(M:ℝ) - (3/10:ℝ), (107/20:ℝ), (59/20:ℝ)] ![(28/25:ℝ), (-10289/2000:ℝ), (-11883/2000:ℝ)]
    (![![(M:ℝ) - (13/10:ℝ), (49/20:ℝ), (0:ℝ)], ![(0:ℝ), (19/10:ℝ), (19/20:ℝ)], ![(0:ℝ), (0:ℝ), (1:ℝ)]])
    (![![(2263/2000:ℝ), (-2519/2000:ℝ), (0:ℝ)], ![(0:ℝ), (-359/125:ℝ), (-2879/2000:ℝ)], ![(0:ℝ), (0:ℝ), (-311/125:ℝ)]])
    (by apply sp3 <;> norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
  have h3 := step h2 (by norm_num) ![(-389/1000:ℝ), (-303/200:ℝ)] ![(M:ℝ) + (57/20:ℝ), (143/20:ℝ)] ![(-1161/1000:ℝ), (-10709/1000:ℝ)]
    (![![(M:ℝ) - (3/10:ℝ), (0:ℝ)], ![(43/20:ℝ), (16/5:ℝ)], ![(0:ℝ), (59/20:ℝ)]])
    (![![(28/25:ℝ), (0:ℝ)], ![(-473/250:ℝ), (-1301/400:ℝ)], ![(0:ℝ), (-11883/2000:ℝ)]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
  have h4 := step h3 (by norm_num) ![(1/500:ℝ), (-999/1000:ℝ)] ![(M:ℝ) - (151/20:ℝ), (391/20:ℝ)] ![(9087/2000:ℝ), (-34821/2000:ℝ)]
    (![![(M:ℝ) - (171/20:ℝ), (57/5:ℝ)], ![(0:ℝ), (143/20:ℝ)]])
    (![![(9083/2000:ℝ), (-2281/400:ℝ)], ![(0:ℝ), (-10709/1000:ℝ)]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
  have h5 := step h4 (by norm_num) (fun _ => (-49/125:ℝ)) (fun _ => ((M + 2 + 3 + 3 + 2 + 2 + 1 : ℕ) : ℝ)) (fun _ => (-13259/1000:ℝ))
    (![![(M:ℝ) - (151/20:ℝ)], ![(391/20:ℝ)]])
    (![![(9087/2000:ℝ)], ![(-34821/2000:ℝ)]])
    (by exact sp1 _)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num [third]; (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third, Matrix.cons_val_two])
    (by intro s; fin_cases s; push_cast; norm_num [sum2, sum3, third, Matrix.cons_val_two]; linarith)
    (by intro s; fin_cases s; norm_num [sum2, sum3, third, Matrix.cons_val_two])
  have k := close (by omega) h5 (by push_cast; linarith) (by push_cast; linarith)
  have e : M + 2 + 3 + 3 + 2 + 2 + 1 = M + 13 := by omega
  rw [e] at k
  refine k.mono ?_
  have hpos : (0 : ℝ) < (M : ℝ) + 13 := by positivity
  have hnum : (132 / 10 : ℝ) ≤ 13259 / 1000 := by norm_num
  have hdiv := div_le_div_of_nonneg_right hnum hpos.le
  push_cast
  have hneg : z - -(13259 / 1000 : ℝ) / ((M : ℝ) + 13) = z + (13259 / 1000) / ((M : ℝ) + 13) := by
    ring
  linarith

/-! ## Part 3: Integer stack certificate verifier (`IntCert`) and `gFun` rational upper bound -/

/-- Degree-5 Taylor upper bound `log (1 + x) ≤ x - x^2/2 + x^3/3 - x^4/4 + x^5/5` for `0 ≤ x`. -/
private lemma log_one_add_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5) - Real.log (1 + t)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (t ^ 5 / (1 + t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5)
        (1 - t + t ^ 2 - t ^ 3 + t ^ 4) t := by
      have d1 := hasDerivAt_id t
      have d2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 t).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      exact ((((d1.sub d2).add d3).sub d4).add d5).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have hcomp := (Real.hasDerivAt_log (by linarith : (1 + t : ℝ) ≠ 0)).comp t
        ((hasDerivAt_id t).const_add 1)
      exact hcomp.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub (by fun_prop) ?_
      refine Real.continuousOn_log.comp (by fun_prop) ?_
      intro t ht; simp only [Set.mem_Ici] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      rw [(hderiv t ht).deriv]
      positivity
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, add_zero, Real.log_one, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 5 ≠ 0), zero_div, add_zero] at h0
  linarith

/-- Rational upper bound for `gFun m` accurate to `< 2e-4` using `m = 2^k * (9/8)^j * y`. -/
private lemma log_two_le_ub : Real.log 2 ≤ (69315 / 100000 : ℝ) := by
  have hsplit : (2 : ℝ) = (11 / 10 : ℝ) ^ 7 * (20000000 / 19487171 : ℝ) := by norm_num
  have hlog : Real.log 2 = 7 * Real.log (11 / 10 : ℝ) + Real.log (20000000 / 19487171 : ℝ) := by
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h1 : Real.log (11 / 10 : ℝ) ≤
      (1 / 10 : ℝ) - (1 / 10) ^ 2 / 2 + (1 / 10) ^ 3 / 3 - (1 / 10) ^ 4 / 4 + (1 / 10) ^ 5 / 5 := by
    have := log_one_add_le_poly5 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [show (1 : ℝ) + 1 / 10 = 11 / 10 by norm_num] at this
  have h2 : Real.log (20000000 / 19487171 : ℝ) ≤
      (512829 / 19487171 : ℝ) - (512829 / 19487171) ^ 2 / 2 + (512829 / 19487171) ^ 3 / 3 -
        (512829 / 19487171) ^ 4 / 4 + (512829 / 19487171) ^ 5 / 5 := by
    have := log_one_add_le_poly5 (by norm_num : (0 : ℝ) ≤ 512829 / 19487171)
    rwa [show (1 : ℝ) + 512829 / 19487171 = 20000000 / 19487171 by norm_num] at this
  rw [hlog]
  norm_num at h1 h2
  linarith

private lemma log_nine_eighths_le_ub : Real.log (9 / 8 : ℝ) ≤ (11786 / 100000 : ℝ) := by
  have hpos : (0 : ℝ) < 9 / 8 := by norm_num
  set s := Real.sqrt (9 / 8 : ℝ)
  have hs_sq : s ^ 2 = 9 / 8 := Real.sq_sqrt hpos.le
  have hs1 : (1 : ℝ) ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < s := by linarith
  have hs_lb : (10606 / 10000 : ℝ) ≤ s := by
    have hsq : ((10606 / 10000 : ℝ)) ^ 2 ≤ s ^ 2 := by rw [hs_sq]; norm_num
    nlinarith [hs0]
  have hlog : Real.log (9 / 8 : ℝ) = 2 * Real.log s := by
    rw [← hs_sq, Real.log_pow, Nat.cast_ofNat]
  have h := two_mul_log_le_sub_inv hs1
  have heq : s - 1 / s = (1 / 8 : ℝ) / s := by
    field_simp; linarith [hs_sq]
  have hdiv : (1 / 8 : ℝ) / s ≤ (1 / 8 : ℝ) / (10606 / 10000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lb
  linarith

private lemma gFun_ub (m : ℕ) (hm : 1 ≤ m) (k j : ℕ) (s_lo r_lo B : ℝ)
    (hs_pos : 0 < s_lo) (hs_sq : s_lo ^ 2 ≤ (m : ℝ))
    (hr_pos : 0 < r_lo) (hr_sq : r_lo ^ 2 ≤ (m : ℝ) / ((2 : ℝ) ^ k * (9 / 8 : ℝ) ^ j))
    (hy1 : (2 : ℝ) ^ k * (9 / 8 : ℝ) ^ j ≤ (m : ℝ))
    (hB : (k : ℝ) * (69315 / 100000) + (j : ℝ) * (11786 / 100000) +
          ((m : ℝ) / ((2 : ℝ) ^ k * (9 / 8 : ℝ) ^ j) - 1) / r_lo +
          2 / s_lo - (5 / 12 : ℝ) / (m : ℝ) - 1076 / 1000 ≤ B) :
    gFun (m : ℝ) ≤ B := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set P : ℝ := (2 : ℝ) ^ k * (9 / 8 : ℝ) ^ j
  have hP0 : (0 : ℝ) < P := by positivity
  set y : ℝ := (m : ℝ) / P
  have hy_ge1 : (1 : ℝ) ≤ y := (one_le_div hP0).mpr hy1
  have hy0 : (0 : ℝ) < y := by linarith
  have hlog_m : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 + (j : ℝ) * Real.log (9 / 8 : ℝ) + Real.log y := by
    have hmul : (m : ℝ) = P * y := by dsimp only [y]; field_simp
    rw [hmul, Real.log_mul hP0.ne' hy0.ne']
    dsimp only [P]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hlog_y : Real.log y ≤ (y - 1) / r_lo := by
    set t := Real.sqrt y
    have ht_sq : t ^ 2 = y := Real.sq_sqrt hy0.le
    have ht1 : (1 : ℝ) ≤ t := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hy_ge1
    have ht0 : (0 : ℝ) < t := by linarith
    have ht_lb : r_lo ≤ t := by
      have : r_lo ^ 2 ≤ t ^ 2 := by rw [ht_sq]; exact hr_sq
      nlinarith
    have hl : Real.log y = 2 * Real.log t := by rw [← ht_sq, Real.log_pow, Nat.cast_ofNat]
    have h := two_mul_log_le_sub_inv ht1
    have heq : t - 1 / t = (y - 1) / t := by field_simp; linarith [ht_sq]
    have hdiv : (y - 1) / t ≤ (y - 1) / r_lo :=
      div_le_div_of_nonneg_left (by linarith) hr_pos ht_lb
    linarith
  have hsqrt_lb : s_lo ≤ Real.sqrt (m : ℝ) := by
    have h0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have : s_lo ^ 2 ≤ Real.sqrt (m : ℝ) ^ 2 := by rw [Real.sq_sqrt hm0.le]; exact hs_sq
    nlinarith
  have h2s : 2 / Real.sqrt (m : ℝ) ≤ 2 / s_lo :=
    div_le_div_of_nonneg_left (by norm_num) hs_pos hsqrt_lb
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hk_ub : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (69315 / 100000) :=
    mul_le_mul_of_nonneg_left log_two_le_ub hk0
  have hj_ub : (j : ℝ) * Real.log (9 / 8 : ℝ) ≤ (j : ℝ) * (11786 / 100000) :=
    mul_le_mul_of_nonneg_left log_nine_eighths_le_ub hj0
  unfold gFun
  linarith

/-- Integer-scaled certificate for a balanced single-base stack of `N` blocks.
Block `0` is the unique bottom-layer block (`layer = 1`), with table reaction `N` at `p = 0`. -/
private structure IntCert where
  N : ℕ
  D : ℕ
  Df : ℕ
  x : List ℤ
  layer : List ℕ
  edges : List (ℕ × ℕ × ℤ × ℤ)
  ohNum : ℤ
  ohDen : ℕ

private def IntCert.edgeF (c : IntCert) (u v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u && e.2.1 == v).map (·.2.2.1)).sum

private def IntCert.edgeM (c : IntCert) (u v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u && e.2.1 == v).map (·.2.2.2)).sum

private def IntCert.outF (c : IntCert) (u : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u).map (·.2.2.1)).sum

private def IntCert.inF (c : IntCert) (v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.2.1 == v).map (·.2.2.1)).sum

private def IntCert.outM (c : IntCert) (u : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.1 == u).map (·.2.2.2)).sum

private def IntCert.inM (c : IntCert) (v : ℕ) : ℤ :=
  ((c.edges.filter fun e => e.2.1 == v).map (·.2.2.2)).sum

private def IntCert.valid (c : IntCert) : Bool :=
  (0 < c.N) && (0 < c.D) && (0 < c.Df) && (0 < c.ohDen) &&
  (c.x.length == c.N) && (c.layer.length == c.N) &&
  (c.layer.getD 0 0 == 1) &&
  (-(c.D : ℤ) ≤ 2 * c.x.getD 0 0) && (2 * c.x.getD 0 0 ≤ (c.D : ℤ)) &&
  ((List.range c.N).all fun u =>
    if u == 0 then true else (2 ≤ c.layer.getD u 0) && (c.layer.getD u 0 ≤ c.N)) &&
  ((List.range c.N).all fun u =>
    (List.range c.N).all fun v =>
      if u != v && c.layer.getD u 0 == c.layer.getD v 0 then
        (c.D : ℤ) ≤ ((c.x.getD u 0 - c.x.getD v 0).natAbs : ℤ)
      else true) &&
  (c.edges.all fun e =>
    (e.1 < c.N) && (e.2.1 < c.N) && (0 < e.2.2.1) &&
    (c.layer.getD e.1 0 == c.layer.getD e.2.1 0 + 1) &&
    (e.2.2.1 * (2 * c.x.getD e.1 0 - (c.D : ℤ)) ≤ 2 * e.2.2.2) &&
    (2 * e.2.2.2 ≤ e.2.2.1 * (2 * c.x.getD e.1 0 + (c.D : ℤ))) &&
    (e.2.2.1 * (2 * c.x.getD e.2.1 0 - (c.D : ℤ)) ≤ 2 * e.2.2.2) &&
    (2 * e.2.2.2 ≤ e.2.2.1 * (2 * c.x.getD e.2.1 0 + (c.D : ℤ)))) &&
  ((c.N : ℤ) * (c.Df : ℤ) == (c.Df : ℤ) + c.inF 0) &&
  (0 == c.x.getD 0 0 * (c.Df : ℤ) + c.inM 0) &&
  ((List.range c.N).all fun u =>
    if u == 0 then true
    else
      (c.outF u == (c.Df : ℤ) + c.inF u) &&
      (c.outM u == c.x.getD u 0 * (c.Df : ℤ) + c.inM u)) &&
  ((List.range c.N).any fun u =>
    c.ohNum * (2 * (c.D : ℤ)) ≤ (2 * c.x.getD u 0 + (c.D : ℤ)) * (c.ohDen : ℤ))

private lemma sum_fin_filter_map {α : Type*} (N : ℕ) (L : List α) (p : α → ℕ) (g : α → ℤ)
    (hp : ∀ a ∈ L, p a < N) :
    (∑ i : Fin N, ((L.filter fun a => p a == i.val).map g).sum) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha : p a < N := hp a (by simp)
    have hrest : ∀ b ∈ rest, p b < N := fun b hb => hp b (by simp [hb])
    have hstep :
        (∑ i : Fin N, (((a :: rest).filter fun x => p x == i.val).map g).sum) =
          (∑ i : Fin N, if p a = i.val then g a else 0) +
          (∑ i : Fin N, ((rest.filter fun x => p x == i.val).map g).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : p a = i.val
      · simp [h]
      · simp [h]
    rw [hstep, ih hrest, List.map_cons, List.sum_cons]
    have hite : (∑ i : Fin N, if p a = i.val then g a else 0) = g a := by
      have : (∑ i : Fin N, if p a = i.val then g a else 0) =
          ∑ i : Fin N, if i = ⟨p a, ha⟩ then g a else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = ⟨p a, ha⟩
        · subst h; simp
        · have hne : p a ≠ i.val := fun heq => h (Fin.ext heq.symm)
          simp [h, hne]
      rw [this, Finset.sum_ite_eq']
      simp
    rw [hite]

private lemma list_sum_nonneg {α : Type*} (L : List α) (f : α → ℤ) (hf : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf a (by simp)
    have h2 := ih (fun b hb => hf b (by simp [hb]))
    omega

private lemma list_sum_linear_bounds {α : Type*} (L : List α) (f m : α → ℤ) (A B : ℤ)
    (h : ∀ a ∈ L, f a * A ≤ 2 * m a ∧ 2 * m a ≤ f a * B) :
    (L.map f).sum * A ≤ 2 * (L.map m).sum ∧ 2 * (L.map m).sum ≤ (L.map f).sum * B := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    constructor <;> nlinarith

/-- Any valid `IntCert` yields a balanced single-base stack `One c.N (c.ohNum / c.ohDen - 1/2)`. -/
private lemma IntCert.toOne (c : IntCert) (hc : c.valid = true) :
    One c.N ((c.ohNum : ℝ) / (c.ohDen : ℝ) - 1 / 2) := by
  unfold IntCert.valid at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hD⟩, hDf⟩, hOhDen⟩, _⟩, _⟩, hL0⟩, hx0_lo⟩, hx0_hi⟩,
    hLayers⟩, hSpace⟩, hEdges⟩, hBalF0⟩, hBalM0⟩, hBalU⟩, ⟨u_oh, hu_oh_lt, hu_oh⟩⟩
  have hD_pos : (0 : ℝ) < (c.D : ℝ) := Nat.cast_pos.mpr hD
  have hDf_pos : (0 : ℝ) < (c.Df : ℝ) := Nat.cast_pos.mpr hDf
  have hOhDen_pos : (0 : ℝ) < (c.ohDen : ℝ) := Nat.cast_pos.mpr hOhDen
  -- No edge starts at 0 since `layer 0 = 1` and `layer e.2.1 ≥ 1`.
  have hLayer_ge1 : ∀ u < c.N, 1 ≤ c.layer.getD u 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; omega
    · have h := hLayers u hu
      simp only [hu0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
  have hEdge_src_ne0 : ∀ e ∈ c.edges, e.1 ≠ 0 := by
    intro e he h0
    have h := hEdges e he
    have hv := hLayer_ge1 e.2.1 h.1.1.1.1.1.1.2
    have hEq := h.1.1.1.1.2
    rw [h0, hL0] at hEq
    omega
  -- Edge force/moment properties for any `u, v : ℕ`
  have hEF_nonneg : ∀ u v, 0 ≤ c.edgeF u v := by
    intro u v
    apply list_sum_nonneg
    intro e he
    have he' := (List.mem_filter.mp he).1
    have h := hEdges e he'
    omega
  have hEF_layer : ∀ u v, c.edgeF u v ≠ 0 → c.layer.getD u 0 = c.layer.getD v 0 + 1 := by
    intro u v hne
    have hnonempty : (c.edges.filter fun e => e.1 == u && e.2.1 == v) ≠ [] := by
      intro hemp; apply hne; unfold IntCert.edgeF; simp [hemp]
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnonempty
    obtain ⟨he_mem, he_pred⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have h := hEdges e he_mem
    rw [← he_pred.1, ← he_pred.2]
    exact h.1.1.1.1.2
  have hEM_up : ∀ u v,
      c.edgeF u v * (2 * c.x.getD u 0 - (c.D : ℤ)) ≤ 2 * c.edgeM u v ∧
      2 * c.edgeM u v ≤ c.edgeF u v * (2 * c.x.getD u 0 + (c.D : ℤ)) := by
    intro u v
    apply list_sum_linear_bounds
    intro e he
    obtain ⟨he_mem, he_pred⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have h := hEdges e he_mem
    rw [← he_pred.1]
    exact ⟨h.1.1.1.2, h.1.1.2⟩
  have hEM_dn : ∀ u v,
      c.edgeF u v * (2 * c.x.getD v 0 - (c.D : ℤ)) ≤ 2 * c.edgeM u v ∧
      2 * c.edgeM u v ≤ c.edgeF u v * (2 * c.x.getD v 0 + (c.D : ℤ)) := by
    intro u v
    apply list_sum_linear_bounds
    intro e he
    obtain ⟨he_mem, he_pred⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have h := hEdges e he_mem
    rw [← he_pred.2]
    exact ⟨h.1.2, h.2⟩
  have hEF_zero_src : ∀ v, c.edgeF 0 v = 0 := by
    intro v
    unfold IntCert.edgeF
    have : (c.edges.filter fun e => e.1 == 0 && e.2.1 == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro h0 _; exact hEdge_src_ne0 e he h0
    simp [this]
  have hEM_zero_src : ∀ v, c.edgeM 0 v = 0 := by
    intro v
    unfold IntCert.edgeM
    have : (c.edges.filter fun e => e.1 == 0 && e.2.1 == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro h0 _; exact hEdge_src_ne0 e he h0
    simp [this]
  -- Sum identities over `Fin c.N`
  have hSum_outF : ∀ u, (∑ v : Fin c.N, c.edgeF u v) = c.outF u := by
    intro u
    unfold IntCert.outF
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.1 == u) (·.2.1) (·.2.2.1)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.2)
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold IntCert.edgeF
    congr 2
    rw [List.filter_filter]
    congr 1; funext e; simp [Bool.and_comm]
  have hSum_outM : ∀ u, (∑ v : Fin c.N, c.edgeM u v) = c.outM u := by
    intro u
    unfold IntCert.outM
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.1 == u) (·.2.1) (·.2.2.2)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.2)
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold IntCert.edgeM
    congr 2
    rw [List.filter_filter]
    congr 1; funext e; simp [Bool.and_comm]
  have hSum_inF : ∀ v, (∑ u : Fin c.N, c.edgeF u v) = c.inF v := by
    intro v
    unfold IntCert.inF
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.2.1 == v) (·.1) (·.2.2.1)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.1)
    rw [← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold IntCert.edgeF
    congr 2
    rw [List.filter_filter]
  have hSum_inM : ∀ v, (∑ u : Fin c.N, c.edgeM u v) = c.inM v := by
    intro v
    unfold IntCert.inM
    have h := sum_fin_filter_map c.N (c.edges.filter fun e => e.2.1 == v) (·.1) (·.2.2.2)
      (fun e he => (hEdges e (List.mem_filter.mp he).1).1.1.1.1.1.1.1)
    rw [← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold IntCert.edgeM
    congr 2
    rw [List.filter_filter]
  -- Now construct `One c.N (c.ohNum / c.ohDen - 1/2)` with `ι = Fin (c.N - 1)`!
  obtain ⟨m, hm⟩ : ∃ m, c.N = m + 1 := ⟨c.N - 1, by omega⟩
  let X (u : ℕ) : ℝ := (c.x.getD u 0 : ℝ) / (c.D : ℝ)
  let Ff (u v : ℕ) : ℝ := (c.edgeF u v : ℝ) / (c.Df : ℝ)
  let Mm (u v : ℕ) : ℝ := (c.edgeM u v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ))
  let Pp (u v : ℕ) : ℝ := Mm u v / Ff u v
  have hFP : ∀ u v, Ff u v * Pp u v = Mm u v := by
    intro u v
    by_cases h0 : Ff u v = 0
    · have hF0 : c.edgeF u v = 0 := by
        have : (c.edgeF u v : ℝ) = 0 := by
          dsimp only [Ff] at h0; exact (div_eq_zero_iff.mp h0).resolve_right hDf_pos.ne'
        exact_mod_cast this
      have hM0 : c.edgeM u v = 0 := by
        have hu := hEM_up u v; rw [hF0] at hu; omega
      simp [h0, Mm, hM0]
    · dsimp only [Pp]; field_simp
  have hP_mem : ∀ u v, Ff u v ≠ 0 →
      Pp u v ∈ Set.Icc (X u - 1 / 2) (X u + 1 / 2) ∧
      Pp u v ∈ Set.Icc (X v - 1 / 2) (X v + 1 / 2) := by
    intro u v hne
    have hFnn : 0 ≤ Ff u v := div_nonneg (by exact_mod_cast hEF_nonneg u v) hDf_pos.le
    have hFpos : 0 < Ff u v := lt_of_le_of_ne hFnn (Ne.symm hne)
    have hup := hEM_up u v
    have hdn := hEM_dn u v
    have hup1 : (c.edgeF u v : ℝ) * (2 * (c.x.getD u 0 : ℝ) - (c.D : ℝ)) ≤ 2 * (c.edgeM u v : ℝ) := by
      exact_mod_cast hup.1
    have hup2 : 2 * (c.edgeM u v : ℝ) ≤ (c.edgeF u v : ℝ) * (2 * (c.x.getD u 0 : ℝ) + (c.D : ℝ)) := by
      exact_mod_cast hup.2
    have hdn1 : (c.edgeF u v : ℝ) * (2 * (c.x.getD v 0 : ℝ) - (c.D : ℝ)) ≤ 2 * (c.edgeM u v : ℝ) := by
      exact_mod_cast hdn.1
    have hdn2 : 2 * (c.edgeM u v : ℝ) ≤ (c.edgeF u v : ℝ) * (2 * (c.x.getD v 0 : ℝ) + (c.D : ℝ)) := by
      exact_mod_cast hdn.2
    have hMul : ∀ w : ℕ,
        ((c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) - (c.D : ℝ)) ≤ 2 * (c.edgeM u v : ℝ)) →
        (2 * (c.edgeM u v : ℝ) ≤ (c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) + (c.D : ℝ))) →
        Pp u v ∈ Set.Icc (X w - 1 / 2) (X w + 1 / 2) := by
      intro w h1 h2
      dsimp only [Pp, Mm, Ff, X]
      have hEFpos : (0 : ℝ) < (c.edgeF u v : ℝ) := by
        dsimp only [Ff] at hFpos; exact (div_pos_iff_of_pos_right hDf_pos).mp hFpos
      constructor
      · rw [le_div_iff₀ (div_pos hEFpos hDf_pos)]
        have hrew : ((c.x.getD w 0 : ℝ) / (c.D : ℝ) - 1 / 2) * ((c.edgeF u v : ℝ) / (c.Df : ℝ)) =
            ((c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) - (c.D : ℝ))) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        have hrew2 : (c.edgeM u v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) =
            (2 * (c.edgeM u v : ℝ)) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        rw [hrew, hrew2]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · rw [div_le_iff₀ (div_pos hEFpos hDf_pos)]
        have hrew : ((c.x.getD w 0 : ℝ) / (c.D : ℝ) + 1 / 2) * ((c.edgeF u v : ℝ) / (c.Df : ℝ)) =
            ((c.edgeF u v : ℝ) * (2 * (c.x.getD w 0 : ℝ) + (c.D : ℝ))) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        have hrew2 : (c.edgeM u v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) =
            (2 * (c.edgeM u v : ℝ)) / (2 * (c.D : ℝ) * (c.Df : ℝ)) := by
          field_simp
        rw [hrew, hrew2]
        exact div_le_div_of_nonneg_right h2 (by positivity)
    exact ⟨hMul u hup1 hup2, hMul v hdn1 hdn2⟩
  -- Helper to split sums over `Fin (m + 1)` into `0` and `Fin m` (`succ`)
  have hSplitF_out : ∀ u, (∑ j : Fin m, Ff u (j.val + 1)) + Ff u 0 = (c.outF u : ℝ) / (c.Df : ℝ) := by
    intro u
    have h := hSum_outF u
    rw [hm] at h
    have hr : (∑ v : Fin (m + 1), (c.edgeF u v.val : ℝ)) = (c.outF u : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    dsimp only [Ff]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    have hcomm : (∑ x : Fin m, (c.edgeF u (x.val + 1) : ℝ)) + (c.edgeF u 0 : ℝ) = (c.outF u : ℝ) := by
      simpa [add_comm] using hr
    rw [hcomm]
  have hSplitM_out : ∀ u, (∑ j : Fin m, Mm u (j.val + 1)) + Mm u 0 =
      (c.outM u : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) := by
    intro u
    have h := hSum_outM u
    rw [hm] at h
    have hr : (∑ v : Fin (m + 1), (c.edgeM u v.val : ℝ)) = (c.outM u : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    dsimp only [Mm]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    have hcomm : (∑ x : Fin m, (c.edgeM u (x.val + 1) : ℝ)) + (c.edgeM u 0 : ℝ) = (c.outM u : ℝ) := by
      simpa [add_comm] using hr
    rw [hcomm]
  have hSplitF_in : ∀ v, (∑ k : Fin m, Ff (k.val + 1) v) = (c.inF v : ℝ) / (c.Df : ℝ) := by
    intro v
    have h := hSum_inF v
    rw [hm] at h
    have hr : (∑ u : Fin (m + 1), (c.edgeF u.val v : ℝ)) = (c.inF v : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    simp only [Fin.val_zero, hEF_zero_src, Int.cast_zero, zero_add, Fin.val_succ] at hr
    dsimp only [Ff]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hr]
  have hSplitM_in : ∀ v, (∑ k : Fin m, Mm (k.val + 1) v) = (c.inM v : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) := by
    intro v
    have h := hSum_inM v
    rw [hm] at h
    have hr : (∑ u : Fin (m + 1), (c.edgeM u.val v : ℝ)) = (c.inM v : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_succ] at hr
    simp only [Fin.val_zero, hEM_zero_src, Int.cast_zero, zero_add, Fin.val_succ] at hr
    dsimp only [Mm]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hr]
  refine ⟨X 0, ?_, ?_, Fin m, inferInstance, fun i => X (i.val + 1),
    fun i => c.layer.getD (i.val + 1) 0,
    fun i j => Ff (i.val + 1) (j.val + 1), fun i j => Pp (i.val + 1) (j.val + 1),
    fun i _ => Ff (i.val + 1) 0, fun i _ => Pp (i.val + 1) 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [X]
    rw [le_div_iff₀ hD_pos]
    have : -(c.D : ℝ) ≤ 2 * (c.x.getD 0 0 : ℝ) := by exact_mod_cast hx0_lo
    linarith
  · dsimp only [X]
    rw [div_le_iff₀ hD_pos]
    have : 2 * (c.x.getD 0 0 : ℝ) ≤ (c.D : ℝ) := by exact_mod_cast hx0_hi
    linarith
  · simp [hm]
  · intro i
    have hi : i.val + 1 < c.N := by omega
    have h := hLayers (i.val + 1) hi
    simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  · intro i j hij hEq
    have hi : i.val + 1 < c.N := by omega
    have hj : j.val + 1 < c.N := by omega
    have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
    have h := hSpace (i.val + 1) hi (j.val + 1) hj
    simp only [bne_iff_ne, hne, ne_eq, not_false_eq_true, hEq, and_self,
      ↓reduceIte, decide_eq_true_eq] at h
    have hr : (c.D : ℝ) ≤ |((c.x.getD (i.val + 1) 0 : ℝ) - (c.x.getD (j.val + 1) 0 : ℝ))| := by
      have hcast : ((c.D : ℤ) : ℝ) ≤ (((c.x.getD (i.val + 1) 0 - c.x.getD (j.val + 1) 0).natAbs : ℤ) : ℝ) := by
        exact_mod_cast h
      rw [Int.cast_natCast] at hcast
      have habs : (((c.x.getD (i.val + 1) 0 - c.x.getD (j.val + 1) 0).natAbs : ℤ) : ℝ) =
          |((c.x.getD (i.val + 1) 0 : ℝ) - (c.x.getD (j.val + 1) 0 : ℝ))| := by
        rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      linarith
    dsimp only [X]
    rw [← sub_div, abs_div, abs_of_pos hD_pos, one_le_div hD_pos]
    exact hr
  · exact sp1 _
  · have hoh_real : (c.ohNum : ℝ) / (c.ohDen : ℝ) - 1 / 2 ≤ X u_oh := by
      have h1 : (c.ohNum : ℝ) * (2 * (c.D : ℝ)) ≤
          (2 * (c.x.getD u_oh 0 : ℝ) + (c.D : ℝ)) * (c.ohDen : ℝ) := by exact_mod_cast hu_oh
      dsimp only [X]
      rw [sub_le_iff_le_add]
      have hrew : (c.x.getD u_oh 0 : ℝ) / (c.D : ℝ) + 1 / 2 =
          (2 * (c.x.getD u_oh 0 : ℝ) + (c.D : ℝ)) / (2 * (c.D : ℝ)) := by field_simp
      rw [hrew, div_le_div_iff₀ hOhDen_pos (by positivity)]
      exact h1
    by_cases hu0 : u_oh = 0
    · exact Or.inr ⟨0, hu0 ▸ hoh_real⟩
    · exact Or.inl ⟨⟨u_oh - 1, by omega⟩, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ u_oh)] using hoh_real⟩
  · intro i j; exact div_nonneg (by exact_mod_cast hEF_nonneg _ _) hDf_pos.le
  · intro i _; exact div_nonneg (by exact_mod_cast hEF_nonneg _ _) hDf_pos.le
  · intro i j hne
    have hne' : c.edgeF (i.val + 1) (j.val + 1) ≠ 0 := by
      intro h0; apply hne; simp [Ff, h0]
    exact ⟨hEF_layer _ _ hne', hP_mem _ _ hne⟩
  · intro i _ hne
    have hne' : c.edgeF (i.val + 1) 0 ≠ 0 := by
      intro h0; apply hne; simp [Ff, h0]
    have hL := hEF_layer _ _ hne'
    rw [hL0] at hL
    exact ⟨hL, hP_mem _ _ hne⟩
  · intro i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hSplitF_out, hSplitF_in]
    have hi : i.val + 1 < c.N := by omega
    have h := hBalU (i.val + 1) hi
    simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true] at h
    have hf : (c.outF (i.val + 1) : ℝ) = (c.Df : ℝ) + (c.inF (i.val + 1) : ℝ) := by exact_mod_cast h.1
    rw [hf, add_div, div_self hDf_pos.ne']
  · intro i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hFP]
    rw [hSplitM_out, hSplitM_in]
    have hi : i.val + 1 < c.N := by omega
    have h := hBalU (i.val + 1) hi
    simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true] at h
    have hm_eq : (c.outM (i.val + 1) : ℝ) =
        (c.x.getD (i.val + 1) 0 : ℝ) * (c.Df : ℝ) + (c.inM (i.val + 1) : ℝ) := by exact_mod_cast h.2
    rw [hm_eq, add_div]
    dsimp only [X]
    congr 1
    field_simp
  · intro _
    rw [hSplitF_in]
    have hf : (c.N : ℝ) * (c.Df : ℝ) = (c.Df : ℝ) + (c.inF 0 : ℝ) := by exact_mod_cast hBalF0
    have hdiv : ((c.N : ℝ) * (c.Df : ℝ)) / (c.Df : ℝ) = ((c.Df : ℝ) + (c.inF 0 : ℝ)) / (c.Df : ℝ) :=
      congrArg (· / (c.Df : ℝ)) hf
    rw [mul_div_cancel_right₀ _ hDf_pos.ne', add_div, div_self hDf_pos.ne'] at hdiv
    exact hdiv
  · intro _
    simp only [hFP]
    rw [hSplitM_in]
    have hm_eq : (0 : ℝ) = (c.x.getD 0 0 : ℝ) * (c.Df : ℝ) + (c.inM 0 : ℝ) := by exact_mod_cast hBalM0
    dsimp only [X]
    have hdiv : ((c.x.getD 0 0 : ℝ) * (c.Df : ℝ) + (c.inM 0 : ℝ)) / ((c.D : ℝ) * (c.Df : ℝ)) = 0 := by
      rw [← hm_eq, zero_div]
    rw [add_div] at hdiv
    have hcancel : (c.x.getD 0 0 : ℝ) * (c.Df : ℝ) / ((c.D : ℝ) * (c.Df : ℝ)) =
        (c.x.getD 0 0 : ℝ) / (c.D : ℝ) := by field_simp
    rw [hcancel] at hdiv
    exact hdiv.symm


/-! ## Part 4: Verified finite stack certificates for `N = 12..66` and induction for `N ≥ 54` -/

private def cert12 : IntCert :=
  { N := 12, D := 2000, Df := 200,
    x := [-516, -292, 0, 848, 2843, -362, 1633, -1248, 747, -1752, 51, -1952],
    layer := [1, 8, 7, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -58400), (2, 3, 400, -58400), (3, 4, 54, 99649), (3, 5, 546, 11551), (4, 6, 254, 668249), (5, 6, 183, 116327), (5, 7, 563, -177176), (6, 8, 637, 1111176), (7, 8, 295, -73969), (7, 9, 468, -352807), (8, 10, 1132, 1186607), (9, 10, 389, -368419), (9, 11, 279, -334788), (10, 0, 1721, 828388), (11, 0, 479, -725188)],
    ohNum := 3843, ohDen := 2000 }

private lemma one_cert12 : One 12 ((3843 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert12.toOne (by decide)

private def cert14 : IntCert :=
  { N := 14, D := 2000, Df := 200,
    x := [-431, -1818, -921, 1074, -929, 3069, 996, -1006, 1856, -193, 947, -1055, 207, -1796],
    layer := [1, 8, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -363600), (2, 3, 2, 152), (2, 4, 398, -547952), (3, 5, 55, 113930), (3, 6, 147, 101022), (4, 6, 13, -16), (4, 7, 585, -733736), (5, 8, 255, 727730), (6, 8, 197, 169116), (6, 9, 163, 131090), (7, 9, 785, -934936), (8, 10, 652, 1268046), (9, 10, 344, -17261), (9, 11, 804, -825185), (10, 12, 1196, 1440185), (11, 12, 510, -403303), (11, 13, 494, -632882), (12, 0, 1906, 1078282), (13, 0, 694, -992082)],
    ohNum := 4069, ohDen := 2000 }

private lemma one_cert14 : One 14 ((4069 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert14.toOne (by decide)

private def cert15 : IntCert :=
  { N := 15, D := 2000, Df := 200,
    x := [-596, 759, -239, 1183, 3178, 190, -1812, 1987, -815, 1118, -1562, 434, -1569, -127, -2129],
    layer := [1, 9, 8, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 151800), (2, 3, 400, 104000), (3, 4, 48, 104665), (3, 5, 552, 235935), (4, 7, 248, 740265), (5, 7, 169, 167282), (5, 8, 583, 106653), (6, 8, 200, -362400), (7, 9, 617, 1304947), (8, 9, 274, 32870), (8, 10, 709, -451617), (9, 11, 1091, 1561417), (10, 11, 365, -205860), (10, 12, 544, -558157), (11, 13, 1656, 1442357), (12, 13, 441, -495901), (12, 14, 303, -376056), (13, 0, 2297, 921056), (14, 0, 503, -801856)],
    ohNum := 2089, ohDen := 1000 }

private lemma one_cert15 : One 15 ((2089 : ℝ) / (1000 : ℝ) - 1 / 2) :=
  cert15.toOne (by decide)

private def cert16 : IntCert :=
  { N := 16, D := 2000, Df := 200,
    x := [-570, -359, 0, 1285, -1177, 3280, 493, -1510, 2083, -779, 1203, -799, 506, -1497, -78, -2081],
    layer := [1, 9, 8, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -71800), (2, 4, 400, -71800), (3, 5, 50, 114108), (3, 6, 150, 142892), (4, 6, 17, -8585), (4, 7, 583, -298615), (5, 8, 250, 770108), (6, 8, 176, 190966), (6, 9, 191, 41941), (7, 9, 783, -600615), (8, 10, 626, 1377674), (9, 10, 290, 59555), (9, 11, 884, -774029), (10, 12, 1116, 1677829), (11, 12, 403, -198229), (11, 13, 681, -735600), (12, 14, 1719, 1580800), (13, 14, 493, -530156), (13, 15, 388, -504844), (14, 0, 2412, 1035044), (15, 0, 588, -921044)],
    ohNum := 107, ohDen := 50 }

private lemma one_cert16 : One 16 ((107 : ℝ) / (50 : ℝ) - 1 / 2) :=
  cert16.toOne (by decide)

private def cert17 : IntCert :=
  { N := 17, D := 2000, Df := 200,
    x := [-538, -705, 0, 1661, -342, -2344, 3374, 656, -1346, 2173, -276, 1288, -714, 578, -1425, -19, -2021],
    layer := [1, 9, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -141000), (2, 4, 400, -141000), (3, 6, 51, 121180), (3, 7, 149, 211020), (4, 7, 8, -2733), (4, 8, 592, -206667), (5, 8, 200, -468800), (6, 9, 251, 795980), (7, 9, 180, 211699), (7, 10, 177, 127788), (8, 10, 992, -944667), (9, 11, 631, 1442279), (10, 11, 304, 88290), (10, 12, 1065, -960369), (11, 13, 1135, 1788169), (12, 13, 427, -179236), (12, 14, 838, -923933), (13, 15, 1762, 1724533), (14, 15, 555, -564299), (14, 16, 483, -644634), (15, 0, 2517, 1156434), (16, 0, 683, -1048834)],
    ohNum := 2187, ohDen := 1000 }

private lemma one_cert17 : One 17 ((2187 : ℝ) / (1000 : ℝ) - 1 / 2) :=
  cert17.toOne (by decide)

private def cert18 : IntCert :=
  { N := 18, D := 2000, Df := 200,
    x := [-515, -421, -381, 1628, -374, -2377, 3461, 1127, -875, 2254, 216, -1786, 1361, -641, 639, -1363, 25, -1978],
    layer := [1, 9, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -84200), (2, 4, 196, 120769), (2, 5, 204, -281169), (3, 6, 53, 130550), (3, 7, 147, 195050), (4, 8, 396, 45969), (5, 8, 404, -756569), (6, 9, 253, 822750), (7, 9, 186, 233678), (7, 10, 161, 186772), (8, 10, 87, -67998), (8, 11, 913, -817602), (9, 12, 639, 1507228), (10, 12, 319, 115995), (10, 13, 129, 45979), (11, 13, 1113, -1174802), (12, 14, 1158, 1895423), (13, 14, 460, -164817), (13, 15, 982, -1092206), (14, 16, 1818, 1858406), (15, 16, 610, -593141), (15, 17, 572, -771665), (16, 0, 2628, 1270265), (17, 0, 772, -1167265)],
    ohNum := 4461, ohDen := 2000 }

private lemma one_cert18 : One 18 ((4461 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert18.toOne (by decide)

private def cert19 : IntCert :=
  { N := 19, D := 2000, Df := 200,
    x := [-651, -108, -395, 1614, -388, -2390, 3546, 988, -1015, 2355, -81, 1485, -517, 799, -1204, 230, -1773, -246, -2249],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -21600), (2, 4, 278, 69321), (2, 5, 122, -169921), (3, 6, 48, 122307), (3, 7, 152, 200493), (4, 7, 1, -10), (4, 8, 477, -8269), (5, 8, 322, -647921), (6, 9, 248, 831507), (7, 9, 169, 229396), (7, 10, 184, 168687), (8, 10, 999, -859190), (9, 11, 617, 1531903), (10, 11, 276, 134551), (10, 12, 1107, -841254), (11, 13, 1093, 1963454), (12, 13, 376, -74772), (12, 14, 931, -869882), (13, 15, 1669, 2048482), (14, 15, 454, -348624), (14, 16, 677, -762058), (15, 17, 2323, 1745858), (16, 17, 517, -643109), (16, 18, 360, -473549), (17, 0, 3040, 1053549), (18, 0, 560, -923349)],
    ohNum := 2273, ohDen := 1000 }

private lemma one_cert19 : One 19 ((2273 : ℝ) / (1000 : ℝ) - 1 / 2) :=
  cert19.toOne (by decide)

private def cert20 : IntCert :=
  { N := 20, D := 10000, Df := 1000,
    x := [-3111, -1073, -3442, 8185, -1818, -11821, 18179, 7535, -4443, 12192, 2189, -7814, 7809, -2194, 4336, -5667, 1467, -8536, -985, -10988],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 1000, -1073000), (2, 4, 1090, 1694844), (2, 5, 910, -6209844), (3, 6, 247, 3255953), (3, 7, 753, 4929047), (4, 8, 2090, -123156), (5, 8, 1910, -18030844), (6, 9, 1247, 21434953), (7, 9, 865, 6223860), (7, 10, 888, 6240187), (8, 10, 557, -1563937), (8, 11, 4443, -21033063), (9, 12, 3112, 39850813), (10, 12, 1423, 4000994), (10, 13, 1022, 2864256), (11, 13, 5443, -28847063), (12, 14, 5535, 51660807), (13, 14, 1931, -1275564), (13, 15, 5534, -26901243), (14, 16, 8466, 54721243), (15, 16, 2415, -8525758), (15, 17, 4119, -24042485), (16, 18, 11881, 47662485), (17, 18, 2842, -17001408), (17, 19, 2277, -15577077), (18, 0, 15723, 29676077), (19, 0, 3277, -26565077)],
    ohNum := 23179, ohDen := 10000 }

private lemma one_cert20 : One 20 ((23179 : ℝ) / (10000 : ℝ) - 1 / 2) :=
  cert20.toOne (by decide)

private def cert21 : IntCert :=
  { N := 21, D := 2000, Df := 200,
    x := [-603, 301, -99, 1911, -91, -2094, 3708, 1496, -854, 2507, 381, -1621, 1626, -377, -2379, 923, -1079, 338, -1664, -164, -2166],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 60200), (2, 4, 336, 110556), (2, 5, 64, -70156), (3, 6, 51, 138218), (3, 7, 149, 243982), (4, 7, 44, 21944), (4, 8, 492, 70412), (5, 8, 264, -488956), (6, 9, 251, 879818), (7, 9, 178, 268754), (7, 10, 215, 296372), (8, 10, 956, -589344), (9, 12, 629, 1649972), (10, 12, 296, 185898), (10, 13, 1075, -402670), (11, 13, 1, -1374), (11, 14, 199, -322826), (12, 15, 1125, 2161070), (13, 15, 408, -30304), (13, 16, 868, -449140), (14, 16, 399, -798626), (15, 17, 1733, 2315366), (16, 17, 517, -340773), (16, 18, 950, -1122793), (17, 19, 2450, 2042193), (18, 19, 621, -721463), (18, 20, 529, -734130), (19, 0, 3271, 1287930), (20, 0, 729, -1167330)],
    ohNum := 1177, ohDen := 500 }

private lemma one_cert21 : One 21 ((1177 : ℝ) / (500 : ℝ) - 1 / 2) :=
  cert21.toOne (by decide)

private def cert22 : IntCert :=
  { N := 22, D := 10000, Df := 1000,
    x := [-2964, -1721, 1907, 11919, 1916, -8087, 18943, 7265, -2738, -12741, 12918, 2915, -7088, 8466, -1537, -11540, 4891, -5112, 1896, -8107, -699, -10702],
    layer := [1, 10, 9, 8, 8, 8, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 1000, -1721000), (2, 4, 1664, 1224203), (2, 5, 336, -1038203), (3, 6, 259, 3611977), (3, 7, 741, 8307023), (4, 7, 317, 718902), (4, 8, 2347, 2421301), (5, 8, 856, -5408002), (5, 9, 480, -3717201), (6, 10, 1259, 22554977), (7, 10, 913, 7231763), (7, 11, 1145, 9059162), (8, 11, 4203, -5724701), (9, 12, 1480, -16458201), (10, 13, 3172, 42704740), (11, 13, 1545, 5359527), (11, 14, 4803, 889934), (12, 15, 2480, -23546201), (13, 16, 5717, 56530267), (14, 16, 2161, -228969), (14, 17, 3642, -418097), (15, 17, 3480, -35086201), (16, 18, 8878, 61192298), (17, 18, 2788, -8646852), (17, 19, 5334, -31969446), (18, 20, 12666, 54441446), (19, 20, 3355, -19108164), (19, 21, 2979, -20968282), (20, 0, 17021, 34634282), (21, 0, 3979, -31670282)],
    ohNum := 23943, ohDen := 10000 }

private lemma one_cert22 : One 22 ((23943 : ℝ) / (10000 : ℝ) - 1 / 2) :=
  cert22.toOne (by decide)

private def cert23 : IntCert :=
  { N := 23, D := 20000, Df := 2000,
    x := [-6853, -5865, 4132, 24144, 4141, -15862, 38575, 12751, -7252, 26646, 3017, -18891, 17966, -2037, -22040, 11132, -8871, 5531, -15434, 804, -19199, -3266, -23269],
    layer := [1, 11, 10, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 2000, -11730000), (2, 4, 1716, 9930105), (2, 5, 2284, -13396105), (3, 6, 479, 13688697), (3, 7, 1521, 34599303), (4, 7, 1580, 12349144), (4, 8, 2136, 5862961), (5, 8, 4284, -45120105), (6, 9, 2479, 90838697), (7, 9, 1669, 27787187), (7, 10, 3432, 44663260), (8, 10, 4071, -15080077), (8, 11, 4349, -38681067), (9, 12, 6148, 171917884), (10, 12, 2712, 21612227), (10, 13, 6791, 14004956), (11, 14, 6349, -76463067), (12, 15, 10860, 229462111), (13, 15, 3615, 4103261), (13, 16, 5176, 5827695), (14, 16, 8349, -120543067), (15, 17, 16475, 255829372), (16, 17, 4411, -19698123), (16, 18, 11114, -112759249), (17, 19, 22886, 247193249), (18, 19, 5106, -46939040), (18, 20, 8008, -96688209), (19, 21, 29992, 201862209), (20, 21, 5777, -76626337), (20, 22, 4231, -58459872), (21, 0, 37769, 118703872), (22, 0, 6231, -104997872)],
    ohNum := 1943, ohDen := 800 }

private lemma one_cert23 : One 23 ((1943 : ℝ) / (800 : ℝ) - 1 / 2) :=
  cert23.toOne (by decide)

private def cert24 : IntCert :=
  { N := 24, D := 2000, Df := 200,
    x := [-666, 866, -132, 2302, 299, -1703, 3921, 1684, -318, -2320, 2727, 470, -1624, 1862, -157, -2160, 1176, -1128, 611, -1392, 132, -1870, -289, -2291],
    layer := [1, 11, 10, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 173200), (2, 4, 273, 236382), (2, 5, 127, -89582), (3, 6, 49, 143229), (3, 7, 151, 317171), (4, 7, 244, 262637), (4, 8, 229, 33545), (5, 8, 327, -430182), (6, 10, 249, 927429), (7, 10, 167, 288763), (7, 11, 428, 627845), (8, 11, 137, -72346), (8, 12, 619, -387891), (9, 12, 200, -464000), (10, 13, 616, 1761592), (11, 13, 275, 237687), (11, 14, 490, 411812), (12, 14, 1012, -1168557), (12, 15, 7, -8134), (13, 16, 1091, 2371679), (14, 16, 371, 66233), (14, 17, 1331, -854378), (15, 17, 207, -440134), (16, 18, 1662, 2673112), (17, 18, 456, -176427), (17, 19, 1282, -1343685), (18, 20, 2318, 2618885), (19, 20, 547, -473415), (19, 21, 935, -1148670), (20, 22, 3065, 2171870), (21, 22, 633, -814351), (21, 23, 502, -708319), (22, 0, 3898, 1299719), (23, 0, 702, -1166519)],
    ohNum := 4921, ohDen := 2000 }

private lemma one_cert24 : One 24 ((4921 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert24.toOne (by decide)

private def cert25 : IntCert :=
  { N := 25, D := 20000, Df := 2000,
    x := [-6567, -4140, 15854, -4149, 23624, 3621, -16382, 39969, 19829, -174, -20177, 28005, 3784, -21470, 19256, -1476, -24140, 12308, -8985, 6529, -18410, 1584, -21644, -2727, -23922],
    layer := [1, 11, 10, 10, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 732, 4287337), (1, 3, 1268, -12567337), (2, 5, 2732, 35995337), (3, 6, 3268, -20865337), (4, 7, 490, 14686330), (4, 8, 1510, 32561670), (5, 8, 4204, 41332761), (5, 9, 528, 1904576), (6, 10, 5268, -53629337), (7, 11, 2490, 94624330), (8, 11, 1715, 30883411), (8, 12, 5999, 82669020), (9, 12, 2528, 1556576), (10, 13, 7268, -93983337), (11, 14, 6205, 181517741), (12, 14, 2838, 26278284), (12, 15, 7689, 65515312), (13, 15, 3820, -43828152), (13, 16, 5448, -93095185), (14, 17, 11043, 246308025), (15, 17, 3896, 9001760), (15, 18, 9613, 9733400), (16, 18, 7448, -141375185), (17, 19, 16939, 279925785), (18, 19, 4894, -16974815), (18, 20, 14167, -132636970), (19, 21, 23833, 276008970), (20, 21, 5827, -49023100), (20, 22, 10340, -120433870), (21, 23, 31660, 230153870), (22, 23, 6759, -86005066), (22, 24, 5581, -77716804), (23, 0, 40419, 138694804), (24, 0, 7581, -125560804)],
    ohNum := 49969, ohDen := 20000 }

private lemma one_cert25 : One 25 ((49969 : ℝ) / (20000 : ℝ) - 1 / 2) :=
  cert25.toOne (by decide)

private def cert26 : IntCert :=
  { N := 26, D := 2000, Df := 200,
    x := [-269, -635, 363, 2871, 869, -1133, 4063, 1930, -72, -2074, 2838, 787, -1796, 1940, -534, -2537, 1225, -787, 652, -1469, 181, -2207, -212, -3123, 566, -1437],
    layer := [1, 12, 11, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -127000), (2, 5, 400, -54400), (3, 6, 59, 180858), (3, 7, 141, 393342), (4, 7, 188, 175343), (4, 8, 12, -1543), (5, 8, 600, -281000), (6, 10, 259, 993458), (7, 10, 194, 357065), (7, 11, 335, 597620), (8, 11, 598, -126060), (8, 12, 214, -170883), (9, 12, 200, -414800), (10, 13, 653, 1918123), (11, 13, 320, 301518), (11, 14, 813, 327442), (12, 15, 614, -944883), (13, 16, 1173, 2607641), (14, 16, 413, 94103), (14, 17, 600, 126539), (15, 17, 814, -1452283), (16, 18, 1786, 2946744), (17, 18, 483, -166750), (17, 19, 1131, -1316394), (18, 20, 2469, 2910394), (19, 20, 531, -433487), (19, 21, 800, -1176707), (20, 22, 3200, 2513107), (21, 22, 554, -670213), (21, 23, 446, -947894), (22, 24, 3004, 2217523), (22, 25, 950, -417029), (23, 25, 646, -1572494), (24, 0, 3204, 2330723), (25, 0, 1796, -2276923)],
    ohNum := 5063, ohDen := 2000 }

private lemma one_cert26 : One 26 ((5063 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert26.toOne (by decide)

private def cert27 : IntCert :=
  { N := 27, D := 2000, Df := 200,
    x := [-189, 827, -170, 2442, 440, -1563, 4136, 1732, -270, -2272, 2942, 939, -1092, -3094, 2072, -367, -2369, 1383, -1026, 811, -1191, 325, -1678, -100, -2102, 718, -1284],
    layer := [1, 12, 11, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 165400), (2, 4, 316, 178869), (2, 5, 84, -47469), (3, 6, 49, 153769), (3, 7, 151, 334631), (4, 8, 516, 266869), (5, 8, 284, -360069), (6, 10, 249, 980969), (7, 10, 170, 330518), (7, 11, 181, 350513), (8, 11, 875, -41168), (8, 12, 125, -106032), (9, 12, 169, -353029), (9, 13, 31, -101371), (10, 14, 619, 1899887), (11, 14, 279, 299630), (11, 15, 977, 197515), (12, 16, 494, -677461), (13, 16, 231, -720171), (14, 17, 1098, 2613917), (15, 17, 381, 146781), (15, 18, 796, -22666), (16, 18, 925, -1871432), (17, 19, 1679, 3037298), (18, 19, 474, -88322), (18, 20, 1447, -2010976), (19, 21, 2353, 3111176), (20, 21, 563, -378927), (20, 22, 1084, -1870249), (21, 23, 3116, 2797249), (22, 23, 642, -704859), (22, 24, 642, -1500990), (23, 25, 2909, 2373269), (23, 26, 1049, -300879), (24, 26, 842, -1921390), (25, 0, 3109, 2516869), (26, 0, 2091, -2479069)],
    ohNum := 321, ohDen := 125 }

private lemma one_cert27 : One 27 ((321 : ℝ) / (125 : ℝ) - 1 / 2) :=
  cert27.toOne (by decide)

private def cert28 : IntCert :=
  { N := 28, D := 2000, Df := 200,
    x := [-522, -457, 393, 2402, 400, -1603, 4214, 2104, 101, -1902, 3030, 590, -1895, 2176, -324, -2441, 1507, -641, 965, -1485, 511, -1871, 125, -2910, 891, -1111, 108, -2355],
    layer := [1, 13, 12, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -91400), (2, 4, 115, 159601), (2, 5, 285, -172401), (3, 6, 46, 147968), (3, 7, 154, 332432), (4, 7, 251, 277857), (4, 8, 64, -38256), (5, 8, 451, -404596), (5, 9, 34, -88405), (6, 10, 246, 990768), (7, 10, 159, 323176), (7, 11, 446, 707913), (8, 11, 306, -55795), (8, 12, 409, -366857), (9, 12, 234, -468805), (10, 13, 605, 1919944), (11, 13, 256, 301673), (11, 14, 696, 468445), (12, 14, 20, -26440), (12, 15, 823, -1188222), (13, 16, 1061, 2656817), (14, 16, 332, 168973), (14, 17, 584, 208232), (15, 17, 1023, -1676422), (16, 18, 1593, 3127190), (17, 18, 400, -12846), (17, 19, 1407, -1583544), (18, 20, 2193, 3307344), (19, 20, 450, -219158), (19, 21, 1157, -1661386), (20, 22, 2843, 3190386), (21, 22, 539, -470549), (21, 23, 818, -1565037), (22, 24, 2551, 2862048), (22, 25, 1031, -117211), (23, 25, 1018, -2147037), (24, 26, 2751, 3040248), (25, 26, 1213, -1079790), (25, 27, 1036, -1406658), (26, 0, 4164, 1982058), (27, 0, 1236, -1877658)],
    ohNum := 2607, ohDen := 1000 }

private lemma one_cert28 : One 28 ((2607 : ℝ) / (1000 : ℝ) - 1 / 2) :=
  cert28.toOne (by decide)

private def cert30 : IntCert :=
  { N := 30, D := 2000, Df := 200,
    x := [-396, -1071, -73, 2789, 787, -1216, -3218, 4368, 1784, -218, -2221, 3184, 853, -1191, 2324, 322, -1695, 1653, -885, 1110, -892, 663, -1339, 284, -1718, 1156, -847, -2849, 277, -1725],
    layer := [1, 13, 12, 11, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 3, 2, 2],
    edges := [(1, 2, 200, -214200), (2, 5, 400, -228800), (3, 7, 46, 155048), (3, 8, 154, 402752), (4, 8, 48, 38846), (4, 9, 152, 118554), (5, 9, 380, -202918), (5, 10, 220, -269082), (6, 10, 200, -643600), (7, 11, 246, 1028648), (8, 11, 162, 354209), (8, 12, 240, 444189), (9, 12, 711, -102430), (9, 13, 21, -25534), (10, 13, 620, -1356882), (11, 14, 608, 2019657), (12, 14, 259, 343616), (12, 15, 892, 168743), (13, 16, 841, -1620616), (14, 17, 1067, 2828073), (15, 17, 336, 220215), (15, 18, 756, 12928), (16, 18, 1041, -1959616), (17, 19, 1603, 3378888), (18, 19, 392, 44189), (18, 20, 1605, -2167877), (19, 21, 2195, 3645077), (20, 21, 438, -146506), (20, 22, 1367, -2199771), (21, 23, 2833, 3631171), (22, 23, 579, -413050), (22, 24, 988, -2054521), (23, 25, 2414, 3094048), (23, 26, 1198, 180873), (24, 26, 913, -1683425), (24, 27, 275, -714696), (25, 28, 2614, 3325248), (26, 28, 1276, -918918), (26, 29, 1035, -753034), (27, 29, 475, -1284496), (28, 0, 4090, 2461730), (29, 0, 1710, -2382530)],
    ohNum := 671, ohDen := 250 }

private lemma one_cert30 : One 30 ((671 : ℝ) / (250 : ℝ) - 1 / 2) :=
  cert30.toOne (by decide)

private def cert31 : IntCert :=
  { N := 31, D := 2000, Df := 200,
    x := [-619, 174, -824, 2682, 680, -1323, 4427, 1685, -318, -2320, 3236, 833, -1169, 2387, 8, -1994, 1724, -799, 1196, -1235, 760, -1576, 419, -1583, 1269, -733, -3216, 411, -1592, -160, -2430],
    layer := [1, 14, 13, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 34800), (2, 5, 400, -130000), (3, 6, 48, 164593), (3, 7, 152, 371807), (4, 8, 200, 136000), (5, 8, 513, -246982), (5, 9, 87, -147618), (6, 10, 248, 1049993), (7, 10, 158, 353658), (7, 11, 194, 355149), (8, 11, 892, -146960), (8, 12, 21, -27622), (9, 12, 287, -611618), (10, 13, 606, 2050851), (11, 13, 251, 348614), (11, 14, 1035, 26175), (12, 15, 508, -873040), (13, 16, 1057, 2876865), (14, 16, 316, 229527), (14, 17, 919, -201752), (15, 17, 708, -1271840), (16, 18, 1573, 3451192), (17, 18, 368, 73120), (17, 19, 1459, -1706512), (18, 20, 2141, 3763512), (19, 20, 362, -85951), (19, 21, 1297, -1867561), (20, 22, 2703, 3829561), (21, 22, 534, -308896), (21, 23, 963, -1873865), (22, 24, 2339, 3313838), (22, 25, 1098, 290627), (23, 25, 799, -1382799), (23, 26, 364, -807666), (24, 27, 2539, 3567638), (25, 27, 951, -557985), (25, 28, 1146, -680787), (26, 28, 564, -1450866), (27, 29, 3690, 3091853), (28, 29, 1038, -1201416), (28, 30, 872, -1248637), (29, 0, 4928, 1858437), (30, 0, 1072, -1734637)],
    ohNum := 5427, ohDen := 2000 }

private lemma one_cert31 : One 31 ((5427 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert31.toOne (by decide)

private def cert35 : IntCert :=
  { N := 35, D := 2000, Df := 200,
    x := [-713, 364, -634, 2757, 755, -1248, 4656, 2097, 95, -1907, 3472, 1093, -910, 2620, 537, -1465, 1962, -40, 1432, -570, -2572, 1000, -1002, -3005, 643, -2257, 1522, -481, -2483, 638, -1364, 95, -2300, -366, -2421],
    layer := [1, 15, 14, 13, 13, 13, 12, 12, 12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 72800), (2, 4, 75, 27296), (2, 5, 325, -81296), (3, 6, 46, 168298), (3, 7, 154, 383102), (4, 7, 2, 2200), (4, 8, 273, 176096), (5, 8, 525, -330896), (6, 10, 246, 1099498), (7, 10, 158, 390971), (7, 11, 198, 413731), (8, 12, 998, -135800), (9, 12, 200, -381400), (10, 13, 604, 2184869), (11, 13, 246, 399028), (11, 14, 152, 233303), (12, 14, 1, -460), (12, 15, 1397, -698740), (13, 16, 1050, 3107897), (14, 16, 316, 304813), (14, 17, 37, 35430), (15, 17, 1597, -991740), (16, 18, 1566, 3805110), (17, 18, 361, 156950), (17, 19, 1473, -1121260), (18, 21, 2127, 4248460), (19, 21, 385, 897), (19, 22, 1288, -1236157), (20, 23, 200, -514400), (21, 24, 2712, 4449357), (22, 24, 554, -196383), (22, 25, 934, -1240174), (23, 25, 400, -1115400), (24, 26, 2305, 3781561), (24, 27, 1161, 600013), (25, 27, 896, -1324569), (25, 28, 638, -1482405), (26, 29, 2505, 4085961), (27, 29, 867, -311450), (27, 30, 1390, -509306), (28, 30, 838, -1979005), (29, 31, 3572, 3902111), (30, 31, 1003, -905410), (30, 32, 1425, -1855701), (31, 33, 4775, 3015701), (32, 33, 931, -1269444), (32, 34, 694, -1046257), (33, 0, 5906, 1673057), (34, 0, 894, -1530457)],
    ohNum := 707, ohDen := 250 }

private lemma one_cert35 : One 35 ((707 : ℝ) / (250 : ℝ) - 1 / 2) :=
  cert35.toOne (by decide)

private def cert40 : IntCert :=
  { N := 40, D := 2000, Df := 200,
    x := [-786, -202, 796, 3355, 1352, -650, -2652, 4901, 2350, 348, -1655, 3711, 1588, -431, -2434, 2845, 842, -1172, 2179, 176, -1826, 1643, -360, -2362, 1190, -812, -2815, 833, -1623, 1680, -322, -2325, 821, -1235, 272, -1730, -182, -2281, -512, -2515],
    layer := [1, 16, 15, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, -40400), (2, 5, 400, 118800), (3, 7, 48, 187383), (3, 8, 152, 483617), (4, 8, 19, 26998), (4, 9, 181, 243402), (5, 9, 391, 126166), (5, 10, 209, -137366), (6, 10, 200, -530400), (7, 11, 248, 1167583), (8, 11, 167, 453094), (8, 12, 204, 527521), (9, 12, 80, 47231), (9, 13, 692, 391937), (10, 13, 364, -520028), (10, 14, 245, -478738), (11, 15, 615, 2362877), (12, 15, 258, 476573), (12, 16, 226, 415779), (13, 16, 64, -6541), (13, 17, 1192, -207750), (14, 17, 445, -965538), (15, 18, 1073, 3408450), (16, 18, 331, 390965), (16, 19, 159, 186673), (17, 19, 1837, -1407688), (18, 21, 1604, 4235215), (19, 21, 400, 258050), (19, 22, 1796, -1443865), (20, 22, 136, -184598), (20, 23, 64, -180602), (21, 24, 2204, 4821865), (22, 24, 421, 81040), (22, 25, 1711, -1781503), (23, 26, 264, -653002), (24, 27, 2825, 5140905), (25, 27, 634, -104517), (25, 28, 1277, -1839386), (26, 28, 464, -1216002), (27, 29, 2365, 4328989), (27, 30, 1294, 873999), (28, 30, 1025, -1352890), (28, 31, 916, -2027098), (29, 32, 2565, 4664989), (30, 32, 911, -160845), (30, 33, 1608, -382446), (31, 33, 1116, -2492098), (32, 34, 3676, 4668344), (33, 34, 1013, -734722), (33, 35, 1911, -2386822), (34, 36, 4889, 3988022), (35, 36, 922, -1087507), (35, 37, 1189, -1645315), (36, 38, 6011, 2864115), (37, 38, 838, -1265489), (37, 39, 551, -836026), (38, 0, 7049, 1496226), (39, 0, 751, -1339026)],
    ohNum := 5901, ohDen := 2000 }

private lemma one_cert40 : One 40 ((5901 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert40.toOne (by decide)

private def cert46 : IntCert :=
  { N := 46, D := 2000, Df := 200,
    x := [-649, 1212, 214, 3671, 1668, -334, -2336, 5117, 2562, 560, -1443, 3986, 1983, -251, -2253, 3178, 1175, -827, -2829, 2536, 534, -1469, -3471, 2038, 36, -1979, 1633, -370, -2372, 1281, -721, -2724, 982, -1021, -3023, 732, -1296, 1640, -362, -2364, 727, -1302, 217, -1786, -249, -2251],
    layer := [1, 17, 16, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 242400), (2, 4, 47, 51049), (2, 5, 353, 234151), (3, 7, 39, 161027), (3, 8, 161, 573173), (4, 8, 6, 9388), (4, 9, 241, 375261), (5, 9, 535, 175360), (5, 10, 18, -8009), (6, 10, 200, -467200), (7, 11, 239, 1184427), (8, 11, 137, 409367), (8, 12, 230, 685594), (9, 12, 130, 128139), (9, 13, 846, 534482), (10, 13, 215, -268457), (10, 14, 203, -495352), (11, 15, 576, 2390994), (12, 15, 210, 457859), (12, 16, 350, 752474), (13, 16, 106, 18855), (13, 17, 1155, 196970), (14, 17, 152, -277327), (14, 18, 251, -668625), (15, 19, 986, 3484453), (16, 19, 261, 401580), (16, 20, 395, 604749), (17, 20, 1253, -120506), (17, 21, 254, -125251), (18, 21, 18, -44391), (18, 22, 433, -1190034), (19, 23, 1447, 4393233), (20, 23, 295, 307052), (20, 24, 1553, 283991), (21, 25, 472, -463442), (22, 25, 633, -1884234), (23, 26, 1942, 5107885), (24, 26, 337, 214006), (24, 27, 1416, 77185), (25, 27, 3, -4102), (25, 28, 1302, -2739374), (26, 29, 2479, 5648491), (27, 29, 355, 100578), (27, 30, 1264, -101495), (28, 31, 1502, -3213774), (29, 32, 3034, 6005269), (30, 32, 367, -5834), (30, 33, 1097, -239861), (31, 34, 1702, -3758574), (32, 35, 3601, 6195835), (33, 35, 730, -194026), (33, 36, 567, -250035), (34, 36, 1902, -4363174), (35, 37, 2987, 5166841), (35, 38, 1544, 981368), (36, 38, 1332, -1810985), (36, 39, 1337, -3061424), (37, 40, 3187, 5494841), (38, 40, 1028, -278536), (38, 41, 2048, -623481), (39, 41, 1537, -3534224), (40, 42, 4415, 5361705), (41, 42, 1274, -994622), (41, 43, 2511, -3423483), (42, 44, 5889, 4410483), (43, 44, 1406, -1751965), (43, 45, 1305, -2028718), (44, 0, 7495, 2608718), (45, 0, 1505, -2478918)],
    ohNum := 6117, ohDen := 2000 }

private lemma one_cert46 : One 46 ((6117 : ℝ) / (2000 : ℝ) - 1 / 2) :=
  cert46.toOne (by decide)

private def cert51 : IntCert :=
  { N := 51, D := 2000, Df := 200,
    x := [-359, 622, 1619, 4128, 2125, 123, -1879, 5382, 3054, 1051, -951, 4198, 1969, -35, -2038, 3342, 1333, -670, -2873, 2679, 592, -1410, -3413, 2138, 136, -1866, 1709, -294, -2296, 1343, -659, -2662, 1067, -935, -2938, 860, -1468, 1748, -255, -2257, 854, -1155, -3158, 377, -1918, -31, -2347, -351, -3077, 424, -1578],
    layer := [1, 19, 18, 17, 17, 17, 17, 16, 16, 16, 16, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 200, 124400), (2, 5, 400, 448200), (3, 7, 46, 201670), (3, 8, 154, 623930), (4, 8, 177, 377877), (4, 9, 23, 47123), (5, 9, 600, 472800), (6, 10, 200, -375800), (7, 11, 246, 1278070), (8, 11, 160, 511999), (8, 12, 371, 1100608), (9, 12, 118, 114614), (9, 13, 705, 615509), (10, 13, 233, -240556), (10, 14, 167, -325444), (11, 15, 606, 2629669), (12, 15, 251, 588336), (12, 16, 438, 1020686), (13, 16, 1010, 338453), (13, 17, 128, 29500), (14, 17, 45, -46805), (14, 18, 322, -686239), (15, 19, 1057, 3886405), (16, 19, 330, 554868), (16, 20, 1318, 1070871), (17, 20, 373, -151305), (18, 22, 522, -1260839), (19, 23, 1587, 4977073), (20, 23, 363, 414116), (20, 24, 1528, 623850), (21, 25, 200, -282000), (22, 25, 722, -1943439), (23, 26, 2150, 5818789), (24, 26, 405, 288016), (24, 27, 1323, 363034), (25, 28, 1122, -2598639), (26, 29, 2755, 6448605), (27, 29, 358, 123662), (27, 30, 1165, 180572), (28, 31, 1322, -3057839), (29, 32, 3313, 6840867), (30, 32, 302, 21020), (30, 33, 1063, 27752), (31, 33, 129, -249331), (31, 34, 1393, -3340908), (32, 35, 3815, 7075287), (33, 35, 739, -101146), (33, 36, 653, -307433), (34, 36, 1593, -3928508), (35, 37, 3241, 6022198), (35, 38, 1513, 1123943), (36, 38, 1214, -1520344), (36, 39, 1232, -3009197), (37, 40, 3441, 6371798), (38, 40, 1012, -145288), (38, 41, 1915, -302113), (39, 41, 873, -1879571), (39, 42, 559, -1581026), (40, 43, 4653, 6397310), (41, 43, 1122, -696077), (41, 44, 1866, -1716607), (42, 44, 759, -2212626), (43, 45, 5975, 5776633), (44, 45, 1063, -1093238), (44, 46, 1762, -3219595), (45, 47, 7238, 4677195), (46, 47, 1031, -1391121), (46, 48, 931, -2297874), (47, 49, 6632, 4282569), (47, 50, 1837, -1066695), (48, 50, 1131, -2913274), (49, 0, 6832, 4367369), (50, 0, 3168, -4295569)],
    ohNum := 3191, ohDen := 1000 }

private lemma one_cert51 : One 51 ((3191 : ℝ) / (1000 : ℝ) - 1 / 2) :=
  cert51.toOne (by decide)

private def cert54 : IntCert :=
  { N := 54, D := 4000, Df := 400,
    x := [-1274, 2009, 4006, 8371, 4369, 366, -3636, 11103, 6132, 2130, -1873, 8709, 4682, 680, -3322, 6986, 2932, -1071, -5073, 5621, 1542, -2460, -6463, 4508, 288, -3714, 3563, -1359, -5361, 4353, 350, -3652, -7654, 2802, -1204, -5207, 2084, -2865, 3857, -145, -5609, 2078, -1924, -7014, 1120, -3441, -246, -6210, -401, -6496, 1251, -2752, -411, -5055],
    layer := [1, 20, 19, 18, 18, 18, 18, 17, 17, 17, 17, 16, 16, 16, 16, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2],
    edges := [(1, 2, 400, 803600), (2, 4, 397, 1547696), (2, 5, 403, 858304), (3, 7, 99, 901430), (3, 8, 301, 2446970), (4, 8, 797, 3295296), (5, 9, 404, 954862), (5, 10, 399, 49842), (6, 10, 400, -1454400), (7, 11, 499, 5342630), (8, 11, 330, 2214773), (8, 12, 1168, 5980293), (9, 12, 50, 134243), (9, 13, 754, 1672619), (10, 13, 961, -1266281), (10, 14, 238, -887477), (11, 15, 1229, 11041003), (12, 15, 542, 2703780), (12, 16, 1076, 5283556), (13, 16, 450, 420431), (13, 17, 1665, 257907), (14, 17, 523, -1604483), (14, 18, 115, -611794), (15, 19, 2171, 16539183), (16, 19, 715, 2590483), (16, 20, 1211, 4286304), (17, 20, 2360, -1075447), (17, 21, 228, -699529), (18, 22, 515, -2640994), (19, 23, 3286, 21378066), (20, 23, 881, 2211815), (20, 24, 3090, 1615842), (21, 24, 128, -59236), (21, 25, 500, -1624293), (22, 25, 915, -5226194), (23, 26, 4567, 25393081), (24, 26, 2324, 3636226), (24, 27, 1294, -1964420), (25, 27, 862, -2892986), (25, 28, 953, -5443101), (26, 29, 5367, 25937091), (26, 30, 1924, 4517416), (27, 30, 1148, -1891067), (27, 31, 1408, -3509939), (28, 31, 364, -1992836), (28, 32, 989, -5594665), (29, 33, 5767, 27678291), (30, 33, 1107, 890338), (30, 34, 2365, 1876011), (31, 34, 939, -3006589), (31, 35, 1233, -3956986), (32, 35, 1389, -8656265), (33, 36, 7274, 29689429), (34, 36, 1679, 145097), (34, 37, 2025, -1757275), (35, 37, 3022, -14696051), (36, 38, 5992, 24443016), (36, 39, 3361, 6225110), (37, 39, 2652, -5683342), (37, 40, 2795, -11915984), (38, 41, 6392, 25985816), (39, 41, 1857, 149532), (39, 42, 4556, 334236), (40, 42, 1706, -6690835), (40, 43, 1489, -7468749), (41, 44, 8649, 26966548), (42, 44, 4399, -3859002), (42, 45, 2263, -3267197), (43, 45, 1889, -10274349), (44, 46, 13448, 23555546), (45, 46, 2162, -4850617), (45, 47, 2390, -10067329), (46, 48, 16010, 18606529), (47, 49, 2790, -12551329), (48, 50, 13111, 20933348), (48, 51, 3299, -2487219), (49, 51, 3190, -15149729), (50, 52, 13511, 21433748), (51, 52, 3583, -8630884), (51, 53, 3306, -10106864), (52, 0, 17494, 12638464), (53, 0, 3706, -12128864)],
    ohNum := 13103, ohDen := 4000 }

private lemma one_cert54 : One 54 ((13103 : ℝ) / (4000 : ℝ) - 1 / 2) :=
  cert54.toOne (by decide)

/-- Coasting `d` steps with `one_block` from `One n z`. -/
private lemma one_coast {n : ℕ} {z : ℝ} (h : One n z) :
    ∀ d : ℕ, One (n + d) (z + ∑ j ∈ range d, (1 / 2 : ℝ) / ((n + j : ℕ) + 1 : ℝ)) := by
  intro d
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have h1 := one_block ih
    rw [show n + d + 1 = n + (d + 1) by omega] at h1
    refine h1.mono ?_
    rw [Finset.sum_range_succ]
    push_cast
    linarith

private lemma one_small_12 : One 12 (gFun ((12 : ℝ) - 1) - 1 / 2) := by
  refine one_cert12.mono ?_
  have hgb : gFun ((11 : ℕ) : ℝ) ≤ (3843 : ℝ) / (2000 : ℝ) :=
    gFun_ub 11 (by omega) 3 2 (829 / 250 : ℝ) (521 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((12 : ℝ) - 1) = ((11 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_13 : One 13 (gFun ((13 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert12 1
  rw [show 12 + 1 = 13 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((12 : ℕ) : ℝ) ≤ (3843 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((12 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 12 (by omega) 3 3 (433 / 125 : ℝ) (513 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((13 : ℝ) - 1) = ((12 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_14 : One 14 (gFun ((14 : ℝ) - 1) - 1 / 2) := by
  refine one_cert14.mono ?_
  have hgb : gFun ((13 : ℕ) : ℝ) ≤ (4069 : ℝ) / (2000 : ℝ) :=
    gFun_ub 13 (by omega) 3 4 (721 / 200 : ℝ) (1007 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((14 : ℝ) - 1) = ((13 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_15 : One 15 (gFun ((15 : ℝ) - 1) - 1 / 2) := by
  refine one_cert15.mono ?_
  have hgb : gFun ((14 : ℕ) : ℝ) ≤ (2089 : ℝ) / (1000 : ℝ) :=
    gFun_ub 14 (by omega) 3 4 (3741 / 1000 : ℝ) (209 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((15 : ℝ) - 1) = ((14 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_16 : One 16 (gFun ((16 : ℝ) - 1) - 1 / 2) := by
  refine one_cert16.mono ?_
  have hgb : gFun ((15 : ℕ) : ℝ) ≤ (107 : ℝ) / (50 : ℝ) :=
    gFun_ub 15 (by omega) 3 5 (484 / 125 : ℝ) (51 / 50 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((16 : ℝ) - 1) = ((15 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_17 : One 17 (gFun ((17 : ℝ) - 1) - 1 / 2) := by
  refine one_cert17.mono ?_
  have hgb : gFun ((16 : ℕ) : ℝ) ≤ (2187 : ℝ) / (1000 : ℝ) :=
    gFun_ub 16 (by omega) 4 0 (4 : ℝ) (1 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((17 : ℝ) - 1) = ((16 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_18 : One 18 (gFun ((18 : ℝ) - 1) - 1 / 2) := by
  refine one_cert18.mono ?_
  have hgb : gFun ((17 : ℕ) : ℝ) ≤ (4461 : ℝ) / (2000 : ℝ) :=
    gFun_ub 17 (by omega) 4 0 (4123 / 1000 : ℝ) (103 / 100 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((18 : ℝ) - 1) = ((17 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_19 : One 19 (gFun ((19 : ℝ) - 1) - 1 / 2) := by
  refine one_cert19.mono ?_
  have hgb : gFun ((18 : ℕ) : ℝ) ≤ (2273 : ℝ) / (1000 : ℝ) :=
    gFun_ub 18 (by omega) 4 1 (2121 / 500 : ℝ) (1 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((19 : ℝ) - 1) = ((18 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_20 : One 20 (gFun ((20 : ℝ) - 1) - 1 / 2) := by
  refine one_cert20.mono ?_
  have hgb : gFun ((19 : ℕ) : ℝ) ≤ (23179 : ℝ) / (10000 : ℝ) :=
    gFun_ub 19 (by omega) 4 1 (2179 / 500 : ℝ) (1027 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((20 : ℝ) - 1) = ((19 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_21 : One 21 (gFun ((21 : ℝ) - 1) - 1 / 2) := by
  refine one_cert21.mono ?_
  have hgb : gFun ((20 : ℕ) : ℝ) ≤ (1177 : ℝ) / (500 : ℝ) :=
    gFun_ub 20 (by omega) 4 1 (559 / 125 : ℝ) (527 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((21 : ℝ) - 1) = ((20 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_22 : One 22 (gFun ((22 : ℝ) - 1) - 1 / 2) := by
  refine one_cert22.mono ?_
  have hgb : gFun ((21 : ℕ) : ℝ) ≤ (23943 : ℝ) / (10000 : ℝ) :=
    gFun_ub 21 (by omega) 4 2 (2291 / 500 : ℝ) (509 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((22 : ℝ) - 1) = ((21 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_23 : One 23 (gFun ((23 : ℝ) - 1) - 1 / 2) := by
  refine one_cert23.mono ?_
  have hgb : gFun ((22 : ℕ) : ℝ) ≤ (1943 : ℝ) / (800 : ℝ) :=
    gFun_ub 22 (by omega) 4 2 (469 / 100 : ℝ) (521 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((23 : ℝ) - 1) = ((22 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_24 : One 24 (gFun ((24 : ℝ) - 1) - 1 / 2) := by
  refine one_cert24.mono ?_
  have hgb : gFun ((23 : ℕ) : ℝ) ≤ (4921 : ℝ) / (2000 : ℝ) :=
    gFun_ub 23 (by omega) 4 3 (959 / 200 : ℝ) (251 / 250 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((24 : ℝ) - 1) = ((23 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_25 : One 25 (gFun ((25 : ℝ) - 1) - 1 / 2) := by
  refine one_cert25.mono ?_
  have hgb : gFun ((24 : ℕ) : ℝ) ≤ (49969 : ℝ) / (20000 : ℝ) :=
    gFun_ub 24 (by omega) 4 3 (2449 / 500 : ℝ) (513 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((25 : ℝ) - 1) = ((24 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_26 : One 26 (gFun ((26 : ℝ) - 1) - 1 / 2) := by
  refine one_cert26.mono ?_
  have hgb : gFun ((25 : ℕ) : ℝ) ≤ (5063 : ℝ) / (2000 : ℝ) :=
    gFun_ub 25 (by omega) 4 3 (5 : ℝ) (1047 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((26 : ℝ) - 1) = ((25 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_27 : One 27 (gFun ((27 : ℝ) - 1) - 1 / 2) := by
  refine one_cert27.mono ?_
  have hgb : gFun ((26 : ℕ) : ℝ) ≤ (321 : ℝ) / (125 : ℝ) :=
    gFun_ub 26 (by omega) 4 4 (5099 / 1000 : ℝ) (1007 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((27 : ℝ) - 1) = ((26 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_28 : One 28 (gFun ((28 : ℝ) - 1) - 1 / 2) := by
  refine one_cert28.mono ?_
  have hgb : gFun ((27 : ℕ) : ℝ) ≤ (2607 : ℝ) / (1000 : ℝ) :=
    gFun_ub 27 (by omega) 4 4 (1299 / 250 : ℝ) (513 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((28 : ℝ) - 1) = ((27 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_29 : One 29 (gFun ((29 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert28 1
  rw [show 28 + 1 = 29 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((28 : ℕ) : ℝ) ≤ (2607 : ℝ) / (1000 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((28 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 28 (by omega) 4 4 (5291 / 1000 : ℝ) (209 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((29 : ℝ) - 1) = ((28 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_30 : One 30 (gFun ((30 : ℝ) - 1) - 1 / 2) := by
  refine one_cert30.mono ?_
  have hgb : gFun ((29 : ℕ) : ℝ) ≤ (671 : ℝ) / (250 : ℝ) :=
    gFun_ub 29 (by omega) 4 5 (1077 / 200 : ℝ) (501 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((30 : ℝ) - 1) = ((29 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_31 : One 31 (gFun ((31 : ℝ) - 1) - 1 / 2) := by
  refine one_cert31.mono ?_
  have hgb : gFun ((30 : ℕ) : ℝ) ≤ (5427 : ℝ) / (2000 : ℝ) :=
    gFun_ub 30 (by omega) 4 5 (5477 / 1000 : ℝ) (51 / 50 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((31 : ℝ) - 1) = ((30 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_32 : One 32 (gFun ((32 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert31 1
  rw [show 31 + 1 = 32 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((31 : ℕ) : ℝ) ≤ (5427 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((31 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 31 (by omega) 4 5 (5567 / 1000 : ℝ) (259 / 250 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((32 : ℝ) - 1) = ((31 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_33 : One 33 (gFun ((33 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert31 2
  rw [show 31 + 2 = 33 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((32 : ℕ) : ℝ) ≤ (5427 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 2, (1 / 2 : ℝ) / ((31 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 32 (by omega) 5 0 (707 / 125 : ℝ) (1 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((33 : ℝ) - 1) = ((32 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_34 : One 34 (gFun ((34 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert31 3
  rw [show 31 + 3 = 34 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((33 : ℕ) : ℝ) ≤ (5427 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 3, (1 / 2 : ℝ) / ((31 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 33 (by omega) 5 0 (718 / 125 : ℝ) (203 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((34 : ℝ) - 1) = ((33 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_35 : One 35 (gFun ((35 : ℝ) - 1) - 1 / 2) := by
  refine one_cert35.mono ?_
  have hgb : gFun ((34 : ℕ) : ℝ) ≤ (707 : ℝ) / (250 : ℝ) :=
    gFun_ub 34 (by omega) 5 0 (583 / 100 : ℝ) (103 / 100 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((35 : ℝ) - 1) = ((34 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_36 : One 36 (gFun ((36 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert35 1
  rw [show 35 + 1 = 36 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((35 : ℕ) : ℝ) ≤ (707 : ℝ) / (250 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((35 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 35 (by omega) 5 0 (1479 / 250 : ℝ) (209 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((36 : ℝ) - 1) = ((35 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_37 : One 37 (gFun ((37 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert35 2
  rw [show 35 + 2 = 37 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((36 : ℕ) : ℝ) ≤ (707 : ℝ) / (250 : ℝ) + ∑ j ∈ range 2, (1 / 2 : ℝ) / ((35 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 36 (by omega) 5 1 (6 : ℝ) (1 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((37 : ℝ) - 1) = ((36 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_38 : One 38 (gFun ((38 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert35 3
  rw [show 35 + 3 = 38 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((37 : ℕ) : ℝ) ≤ (707 : ℝ) / (250 : ℝ) + ∑ j ∈ range 3, (1 / 2 : ℝ) / ((35 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 37 (by omega) 5 1 (3041 / 500 : ℝ) (1013 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((38 : ℝ) - 1) = ((37 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_39 : One 39 (gFun ((39 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert35 4
  rw [show 35 + 4 = 39 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((38 : ℕ) : ℝ) ≤ (707 : ℝ) / (250 : ℝ) + ∑ j ∈ range 4, (1 / 2 : ℝ) / ((35 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 38 (by omega) 5 1 (1541 / 250 : ℝ) (1027 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((39 : ℝ) - 1) = ((38 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_40 : One 40 (gFun ((40 : ℝ) - 1) - 1 / 2) := by
  refine one_cert40.mono ?_
  have hgb : gFun ((39 : ℕ) : ℝ) ≤ (5901 : ℝ) / (2000 : ℝ) :=
    gFun_ub 39 (by omega) 5 1 (1561 / 250 : ℝ) (26 / 25 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((40 : ℝ) - 1) = ((39 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_41 : One 41 (gFun ((41 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert40 1
  rw [show 40 + 1 = 41 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((40 : ℕ) : ℝ) ≤ (5901 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((40 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 40 (by omega) 5 1 (1581 / 250 : ℝ) (527 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((41 : ℝ) - 1) = ((40 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_42 : One 42 (gFun ((42 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert40 2
  rw [show 40 + 2 = 42 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((41 : ℕ) : ℝ) ≤ (5901 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 2, (1 / 2 : ℝ) / ((40 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 41 (by omega) 5 2 (6403 / 1000 : ℝ) (503 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((42 : ℝ) - 1) = ((41 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_43 : One 43 (gFun ((43 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert40 3
  rw [show 40 + 3 = 43 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((42 : ℕ) : ℝ) ≤ (5901 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 3, (1 / 2 : ℝ) / ((40 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 42 (by omega) 5 2 (162 / 25 : ℝ) (509 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((43 : ℝ) - 1) = ((42 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_44 : One 44 (gFun ((44 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert40 4
  rw [show 40 + 4 = 44 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((43 : ℕ) : ℝ) ≤ (5901 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 4, (1 / 2 : ℝ) / ((40 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 43 (by omega) 5 2 (6557 / 1000 : ℝ) (103 / 100 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((44 : ℝ) - 1) = ((43 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_45 : One 45 (gFun ((45 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert40 5
  rw [show 40 + 5 = 45 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((44 : ℕ) : ℝ) ≤ (5901 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 5, (1 / 2 : ℝ) / ((40 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 44 (by omega) 5 2 (6633 / 1000 : ℝ) (521 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((45 : ℝ) - 1) = ((44 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_46 : One 46 (gFun ((46 : ℝ) - 1) - 1 / 2) := by
  refine one_cert46.mono ?_
  have hgb : gFun ((45 : ℕ) : ℝ) ≤ (6117 : ℝ) / (2000 : ℝ) :=
    gFun_ub 45 (by omega) 5 2 (1677 / 250 : ℝ) (527 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((46 : ℝ) - 1) = ((45 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_47 : One 47 (gFun ((47 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert46 1
  rw [show 46 + 1 = 47 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((46 : ℕ) : ℝ) ≤ (6117 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((46 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 46 (by omega) 5 3 (3391 / 500 : ℝ) (251 / 250 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((47 : ℝ) - 1) = ((46 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_48 : One 48 (gFun ((48 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert46 2
  rw [show 46 + 2 = 48 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((47 : ℕ) : ℝ) ≤ (6117 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 2, (1 / 2 : ℝ) / ((46 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 47 (by omega) 5 3 (1371 / 200 : ℝ) (203 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((48 : ℝ) - 1) = ((47 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_49 : One 49 (gFun ((49 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert46 3
  rw [show 46 + 3 = 49 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((48 : ℕ) : ℝ) ≤ (6117 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 3, (1 / 2 : ℝ) / ((46 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 48 (by omega) 5 3 (866 / 125 : ℝ) (513 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((49 : ℝ) - 1) = ((48 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_50 : One 50 (gFun ((50 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert46 4
  rw [show 46 + 4 = 50 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((49 : ℕ) : ℝ) ≤ (6117 : ℝ) / (2000 : ℝ) + ∑ j ∈ range 4, (1 / 2 : ℝ) / ((46 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 49 (by omega) 5 3 (7 : ℝ) (1037 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((50 : ℝ) - 1) = ((49 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_51 : One 51 (gFun ((51 : ℝ) - 1) - 1 / 2) := by
  refine one_cert51.mono ?_
  have hgb : gFun ((50 : ℕ) : ℝ) ≤ (3191 : ℝ) / (1000 : ℝ) :=
    gFun_ub 50 (by omega) 5 3 (7071 / 1000 : ℝ) (1047 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((51 : ℝ) - 1) = ((50 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_52 : One 52 (gFun ((52 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert51 1
  rw [show 51 + 1 = 52 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((51 : ℕ) : ℝ) ≤ (3191 : ℝ) / (1000 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((51 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 51 (by omega) 5 3 (7141 / 1000 : ℝ) (1057 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((52 : ℝ) - 1) = ((51 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_53 : One 53 (gFun ((53 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert51 2
  rw [show 51 + 2 = 53 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((52 : ℕ) : ℝ) ≤ (3191 : ℝ) / (1000 : ℝ) + ∑ j ∈ range 2, (1 / 2 : ℝ) / ((51 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 52 (by omega) 5 4 (7211 / 1000 : ℝ) (1007 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((53 : ℝ) - 1) = ((52 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_54 : One 54 (gFun ((54 : ℝ) - 1) - 1 / 2) := by
  refine one_cert54.mono ?_
  have hgb : gFun ((53 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) :=
    gFun_ub 53 (by omega) 5 4 (182 / 25 : ℝ) (127 / 125 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((54 : ℝ) - 1) = ((53 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_55 : One 55 (gFun ((55 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 1
  rw [show 54 + 1 = 55 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((54 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 1, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 54 (by omega) 5 4 (1837 / 250 : ℝ) (513 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((55 : ℝ) - 1) = ((54 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_56 : One 56 (gFun ((56 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 2
  rw [show 54 + 2 = 56 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((55 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 2, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 55 (by omega) 5 4 (927 / 125 : ℝ) (207 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((56 : ℝ) - 1) = ((55 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_57 : One 57 (gFun ((57 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 3
  rw [show 54 + 3 = 57 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((56 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 3, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 56 (by omega) 5 4 (7483 / 1000 : ℝ) (209 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((57 : ℝ) - 1) = ((56 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_58 : One 58 (gFun ((58 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 4
  rw [show 54 + 4 = 58 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((57 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 4, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 57 (by omega) 5 4 (7549 / 1000 : ℝ) (527 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((58 : ℝ) - 1) = ((57 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_59 : One 59 (gFun ((59 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 5
  rw [show 54 + 5 = 59 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((58 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 5, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 58 (by omega) 5 5 (1523 / 200 : ℝ) (501 / 500 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((59 : ℝ) - 1) = ((58 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_60 : One 60 (gFun ((60 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 6
  rw [show 54 + 6 = 60 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((59 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 6, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 59 (by omega) 5 5 (7681 / 1000 : ℝ) (1011 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((60 : ℝ) - 1) = ((59 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_61 : One 61 (gFun ((61 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 7
  rw [show 54 + 7 = 61 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((60 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 7, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 60 (by omega) 5 5 (1549 / 200 : ℝ) (51 / 50 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((61 : ℝ) - 1) = ((60 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_62 : One 62 (gFun ((62 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 8
  rw [show 54 + 8 = 62 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((61 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 8, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 61 (by omega) 5 5 (781 / 100 : ℝ) (257 / 250 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((62 : ℝ) - 1) = ((61 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_63 : One 63 (gFun ((63 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 9
  rw [show 54 + 9 = 63 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((62 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 9, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 62 (by omega) 5 5 (3937 / 500 : ℝ) (259 / 250 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((63 : ℝ) - 1) = ((62 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_64 : One 64 (gFun ((64 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 10
  rw [show 54 + 10 = 64 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((63 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 10, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 63 (by omega) 5 5 (7937 / 1000 : ℝ) (209 / 200 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((64 : ℝ) - 1) = ((63 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_65 : One 65 (gFun ((65 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 11
  rw [show 54 + 11 = 65 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((64 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 11, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 64 (by omega) 6 0 (8 : ℝ) (1 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((65 : ℝ) - 1) = ((64 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

private lemma one_small_66 : One 66 (gFun ((66 : ℝ) - 1) - 1 / 2) := by
  have hc := one_coast one_cert54 12
  rw [show 54 + 12 = 66 by omega] at hc
  refine hc.mono ?_
  have hgb : gFun ((65 : ℕ) : ℝ) ≤ (13103 : ℝ) / (4000 : ℝ) + ∑ j ∈ range 12, (1 / 2 : ℝ) / ((54 + j : ℕ) + 1 : ℝ) := by
    refine gFun_ub 65 (by omega) 6 0 (4031 / 500 : ℝ) (1007 / 1000 : ℝ) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have heq : ((66 : ℝ) - 1) = ((65 : ℕ) : ℝ) := by norm_num
  rw [heq]; linarith

/-- Every `N ∈ [12, 66]` admits a balanced single-base stack reaching `gFun (N - 1)`. -/
private lemma one_small_range (N : ℕ) (hlo : 12 ≤ N) (hhi : N ≤ 66) :
    One N (gFun ((N : ℝ) - 1) - 1 / 2) := by
  have h : N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 ∨ N = 30 ∨ N = 31 ∨ N = 32 ∨ N = 33 ∨ N = 34 ∨ N = 35 ∨ N = 36 ∨ N = 37 ∨ N = 38 ∨ N = 39 ∨ N = 40 ∨ N = 41 ∨ N = 42 ∨ N = 43 ∨ N = 44 ∨ N = 45 ∨ N = 46 ∨ N = 47 ∨ N = 48 ∨ N = 49 ∨ N = 50 ∨ N = 51 ∨ N = 52 ∨ N = 53 ∨ N = 54 ∨ N = 55 ∨ N = 56 ∨ N = 57 ∨ N = 58 ∨ N = 59 ∨ N = 60 ∨ N = 61 ∨ N = 62 ∨ N = 63 ∨ N = 64 ∨ N = 65 ∨ N = 66 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_small_12
  · exact one_small_13
  · exact one_small_14
  · exact one_small_15
  · exact one_small_16
  · exact one_small_17
  · exact one_small_18
  · exact one_small_19
  · exact one_small_20
  · exact one_small_21
  · exact one_small_22
  · exact one_small_23
  · exact one_small_24
  · exact one_small_25
  · exact one_small_26
  · exact one_small_27
  · exact one_small_28
  · exact one_small_29
  · exact one_small_30
  · exact one_small_31
  · exact one_small_32
  · exact one_small_33
  · exact one_small_34
  · exact one_small_35
  · exact one_small_36
  · exact one_small_37
  · exact one_small_38
  · exact one_small_39
  · exact one_small_40
  · exact one_small_41
  · exact one_small_42
  · exact one_small_43
  · exact one_small_44
  · exact one_small_45
  · exact one_small_46
  · exact one_small_47
  · exact one_small_48
  · exact one_small_49
  · exact one_small_50
  · exact one_small_51
  · exact one_small_52
  · exact one_small_53
  · exact one_small_54
  · exact one_small_55
  · exact one_small_56
  · exact one_small_57
  · exact one_small_58
  · exact one_small_59
  · exact one_small_60
  · exact one_small_61
  · exact one_small_62
  · exact one_small_63
  · exact one_small_64
  · exact one_small_65
  · exact one_small_66

/-- Every `N ≥ 12` admits a balanced single-base stack reaching `gFun (N - 1)`. -/
private lemma one_all (N : ℕ) (hN : 12 ≤ N) :
    One N (gFun ((N : ℝ) - 1) - 1 / 2) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hle : N ≤ 66
    · exact one_small_range N hN hle
    · have hM50 : 50 ≤ N - 13 := by omega
      have hM12 : 12 ≤ N - 13 := by omega
      have hprev := ih (N - 13) (by omega) hM12
      have hstep := group13 hM50 hprev
      have heq : N - 13 + 13 = N := by omega
      have hdiff := gFun_step13 (N - 13) hM50
      rw [heq] at hstep hdiff
      refine hstep.mono ?_
      linarith

end OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H2

theorem OMA.solution :
    OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H2 := by
  refine ⟨OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H2.gFun,
    OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H2.gFun_lower,
    OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H2.gFun_diff, ?_⟩
  intro N hN h12
  have h1 := OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H2.one_all N h12
  obtain ⟨t, ht, hb, hoh⟩ :=
    OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H2.finish hN h1
  exact ⟨t, ht, hb, by linarith⟩
