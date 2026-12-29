import OMAReductions.R_mo_514194_R2
import Mathlib

/-!
## A five-variable period for the final series of MathOverflow 514194

The two steps are Fourier coefficient extraction on a torus and a single
rational period evaluation. We prove the analytic transfer between them,
including the convergence and norm estimates, and match the cutoff and
special factor in the binomial sum.
-/

namespace OMA.R_mo_514194_R2_H4_R1

open OMA.S_mo_514194 MeasureTheory Filter
open scoped Topology

/-- On expanding the interaction factor, the five circle averages separate.
The last average extracts degree n − 3k in (1+w)/(1−w)^(n+1). -/
def H1 : Prop :=
  let e (j : Fin 5) (a : Fin 5 → ℝ) := Complex.exp ((2 * Real.pi * a j : ℝ) * Complex.I)
  let u a := e 0 a / 4
  let v a := e 1 a / 2
  let w a := e 2 a / 4
  let x a := e 3 a / 3
  let y a := e 4 a / 3
  let D a := (1-u a)*(1-v a)*(1-w a)
  let H a := (1+w a)/D a
  let X a := (1+x a)*(1+y a)/(v a*w a*D a)
  let Y a := w a^3*v a/(u a*x a*y a)
  ∀ n k : ℕ, k ≤ n →
    (∫ a in Set.Icc (0 : Fin 5 → ℝ) 1, H a * X a^n * Y a^k) =
      if k ≤ n / 3 then
        if n = 0 then (1 : ℂ) else
        3 * (n.choose k : ℂ)^2 * (n+k).choose n * (2*n-k).choose n *
          (2*n-3*k).choose n * (n-2*(k : ℂ)) / (2*(n : ℂ)-3*k)
      else 0

/-- The special value problem as an integral of a rational function on
five circles. This is the main open step. -/
def H2 : Prop :=
  let e (j : Fin 5) (a : Fin 5 → ℝ) := Complex.exp ((2 * Real.pi * a j : ℝ) * Complex.I)
  let u a := e 0 a / 4
  let v a := e 1 a / 2
  let w a := e 2 a / 4
  let x a := e 3 a / 3
  let y a := e 4 a / 3
  let D a := (1-u a)*(1-v a)*(1-w a)
  let H a := (1+w a)/D a
  let X a := (1+x a)*(1+y a)/(v a*w a*D a)
  let Y a := w a^3*v a/(u a*x a*y a)
  let t a := X a * (1-Y a) * (-1/243)
  (∫ a in Set.Icc (0 : Fin 5 → ℝ) 1,
    H a * ((1014 + 11277*t a + 4129*t a^2)/(1-t a)^3)) =
      ((13851 / (2 * Real.pi^2) : ℝ) : ℂ)

theorem quadratic_series {K : Type} [NontriviallyNormedField K] [NormSMulClass ℤ K]
    [NormOneClass K] [CharZero K] (t : K) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => (8210 * (n : K)^2 + 5095 * n + 1014) * t^n)
      ((1014 + 11277*t + 4129*t^2) / (1-t)^3) := by
  have hu : 1 - t ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    simp at ht)
  have h := (((hasSum_choose_mul_geometric_of_norm_lt_one 2 ht).mul_left 16420).sub
    ((hasSum_coe_mul_geometric_of_norm_lt_one ht).mul_left 19535)).sub
      ((hasSum_geometric_of_norm_lt_one ht).mul_left 15406)
  convert h.congr_fun (g := fun n : ℕ => (8210 * (n : K)^2 + 5095 * n + 1014) * t^n)
    (by intro n; rw [Nat.cast_choose_two]; push_cast; ring) using 1
  · rfl
  norm_num
  field_simp
  ring

theorem integrate_series {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (H P : E → ℂ) (hm : Measurable H) (pm : Measurable P)
    (bh : ∀ a, ‖H a‖ ≤ 5) (bp : ∀ a, ‖P a‖ ≤ 65) :
    HasSum (fun n : ℕ => (∫ a, H a * (P a)^n ∂μ) *
      (8210 * (n : ℂ)^2 + 5095 * n + 1014) * (-1/243 : ℂ)^n)
      (∫ a, let t := P a * (-1/243)
            H a * ((1014 + 11277*t + 4129*t^2)/(1-t)^3) ∂μ) := by
  let t := fun a => P a * (-1/243)
  let c : ℕ → ℂ := fun n => 8210 * (n : ℂ)^2 + 5095 * n + 1014
  let f := fun n a => H a * (c n * t a ^ n)
  let bound := fun (n : ℕ) (_ : E) =>
    5 * ((8210 * (n : ℝ)^2 + 5095 * n + 1014) * (1/3 : ℝ)^n)
  have ht (a) : ‖t a‖ ≤ 1/3 := by
    unfold t
    rw [norm_mul, norm_div, norm_neg, norm_one]
    norm_num
    linarith [bp a]
  have sf : ∀ a, Summable (fun n => bound n a) := fun _ =>
    (quadratic_series (1/3 : ℝ) (by norm_num)).summable.mul_left 5
  have hf : HasSum (fun n => ∫ a, f n a ∂μ)
      (∫ a, H a * ((1014 + 11277*t a + 4129*t a^2)/(1-t a)^3) ∂μ) := by
    apply hasSum_integral_of_dominated_convergence bound
    · intro n
      exact (hm.mul (measurable_const.mul ((pm.mul measurable_const).pow_const n))).aestronglyMeasurable
    · intro n
      filter_upwards with a
      have hc : ‖c n‖ = 8210 * (n : ℝ)^2 + 5095 * n + 1014 := by
        have eq : c n = ((8210 * (n : ℝ)^2 + 5095 * n + 1014 : ℝ) : ℂ) := by
          unfold c
          push_cast
          rfl
        rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      unfold f bound
      rw [norm_mul, norm_mul, norm_pow, hc]
      gcongr
      · exact bh a
      · exact ht a
    · exact ae_of_all μ sf
    · exact integrable_const (μ := μ) (∑' n : ℕ, 5 * ((8210 * (n : ℝ)^2 + 5095 * n + 1014) * (1/3 : ℝ)^n))
    · filter_upwards with a
      exact (quadratic_series (t a) (lt_of_le_of_lt (ht a) (by norm_num))).mul_left (H a)
  refine hf.congr_fun ?_
  intro n
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all μ ?_)
  intro a
  unfold f t c
  rw [mul_pow]
  ring

theorem binomial_integral (H X Y : (Fin 5 → ℝ) → ℂ)
    (ch : Continuous H) (cx : Continuous X) (cy : Continuous Y) (n : ℕ) :
    (∫ a in Set.Icc (0 : Fin 5 → ℝ) 1, H a * (X a * (1-Y a))^n) =
      ∑ k ∈ Finset.range (n+1), (-1:ℂ)^k * (n.choose k) *
        ∫ a in Set.Icc (0 : Fin 5 → ℝ) 1, H a * X a^n * Y a^k := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with a
    rw [mul_pow, sub_eq_neg_add, add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [neg_pow]
    ring
  · intro k _
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)

theorem moments_to_b (H X Y : (Fin 5 → ℝ) → ℂ)
    (ch : Continuous H) (cx : Continuous X) (cy : Continuous Y)
    (hm : ∀ n k : ℕ, k ≤ n →
      (∫ a in Set.Icc (0 : Fin 5 → ℝ) 1, H a * X a^n * Y a^k) =
        if k ≤ n / 3 then
          if n = 0 then (1 : ℂ) else
          3 * (n.choose k : ℂ)^2 * (n+k).choose n * (2*n-k).choose n *
            (2*n-3*k).choose n * (n-2*(k : ℂ)) / (2*(n : ℂ)-3*k)
        else 0)
    (n : ℕ) :
    (∫ a in Set.Icc (0 : Fin 5 → ℝ) 1, H a * (X a * (1-Y a))^n) = (b n : ℂ) := by
  rw [binomial_integral H X Y ch cx cy]
  by_cases hn : n = 0
  · subst n
    rw [Finset.sum_range_one, hm 0 0 le_rfl]
    simp [b]
  rw [← Finset.sum_range_add_sum_Ico _ (show n / 3 + 1 ≤ n + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _) (by
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    rw [hm n k (by omega), if_neg (by omega), mul_zero])]
  rw [add_zero, b, if_neg hn, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [hm n k (by omega), if_pos (by omega), if_neg hn]
  ring

theorem radius_bound (u v w x y : ℂ)
    (hu : ‖u‖ = 1/4) (hv : ‖v‖ = 1/2) (hw : ‖w‖ = 1/4)
    (hx : ‖x‖ = 1/3) (hy : ‖y‖ = 1/3) :
    let D := (1-u)*(1-v)*(1-w)
    let H := (1+w)/D
    let X := (1+x)*(1+y)/(v*w*D)
    let Y := w^3*v/(u*x*y)
    ‖H‖ ≤ 5 ∧ ‖X * (1-Y)‖ ≤ 65 := by
  have bu : 3/4 ≤ ‖1-u‖ := by
    have h := norm_sub_norm_le (1:ℂ) u
    rw [norm_one, hu] at h
    linarith
  have bv : 1/2 ≤ ‖1-v‖ := by
    have h := norm_sub_norm_le (1:ℂ) v
    rw [norm_one, hv] at h
    linarith
  have bw : 3/4 ≤ ‖1-w‖ := by
    have h := norm_sub_norm_le (1:ℂ) w
    rw [norm_one, hw] at h
    linarith
  have bd : 9/32 ≤ ‖(1-u)*(1-v)*(1-w)‖ := by
    rw [norm_mul, norm_mul]
    calc
      _ = (3/4 : ℝ)*(1/2)*(3/4) := by norm_num
      _ ≤ _ := by gcongr
  have hd : 0 < ‖(1-u)*(1-v)*(1-w)‖ := by linarith
  have cx : ‖1+x‖ ≤ 4/3 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, hx]
    norm_num
  have cy : ‖1+y‖ ≤ 4/3 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, hy]
    norm_num
  have ct : ‖1-w^3*v/(u*x*y)‖ ≤ 41/32 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_div, norm_mul, norm_pow, norm_mul, norm_mul, hu,hv,hw,hx,hy]
    norm_num
  dsimp only
  constructor
  · rw [norm_div, div_le_iff₀ hd]
    apply (norm_add_le _ _).trans
    rw [norm_one,hw]
    linarith
  · rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, hv,hw]
    calc
      _ ≤ ((4/3 : ℝ)*(4/3)/(1/2*(1/4)*(9/32)))*(41/32) := by gcongr
      _ ≤ _ := by norm_num

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_514194_R2.H4 := by
  intro hm hv
  let e (j : Fin 5) (a : Fin 5 → ℝ) := Complex.exp ((2 * Real.pi * a j : ℝ) * Complex.I)
  let u a := e 0 a / 4
  let v a := e 1 a / 2
  let w a := e 2 a / 4
  let x a := e 3 a / 3
  let y a := e 4 a / 3
  let D a := (1-u a)*(1-v a)*(1-w a)
  let H a := (1+w a)/D a
  let X a := (1+x a)*(1+y a)/(v a*w a*D a)
  let Y a := w a^3*v a/(u a*x a*y a)
  have hne (j a) : ‖e j a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu (a) : ‖u a‖ = 1/4 := by unfold u; rw [norm_div, hne]; norm_num
  have vv (a) : ‖v a‖ = 1/2 := by unfold v; rw [norm_div, hne]; norm_num
  have hw (a) : ‖w a‖ = 1/4 := by unfold w; rw [norm_div, hne]; norm_num
  have hx (a) : ‖x a‖ = 1/3 := by unfold x; rw [norm_div, hne]; norm_num
  have hy (a) : ‖y a‖ = 1/3 := by unfold y; rw [norm_div, hne]; norm_num
  have bounds (a) := radius_bound _ _ _ _ _ (hu a) (vv a) (hw a) (hx a) (hy a)
  have nn (z : ℂ) (h : 0 < ‖z‖) : z ≠ 0 := norm_pos_iff.mp h
  have no (z : ℂ) (h : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    simp at h)
  have dn (a) : D a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (no _ (by rw [hu]; norm_num)) (no _ (by rw [vv]; norm_num)))
      (no _ (by rw [hw]; norm_num))
  have ce (i) : Continuous (e i) := by unfold e; fun_prop
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  have cd : Continuous D := by unfold D; fun_prop
  have ch : Continuous H := (continuous_const.add cw).div cd dn
  have cX : Continuous X := by
    refine ((continuous_const.add cx).mul (continuous_const.add cy)).div
      ((cv.mul cw).mul cd) ?_
    intro a
    exact mul_ne_zero (mul_ne_zero (nn _ (by rw [vv]; norm_num))
      (nn _ (by rw [hw]; norm_num))) (dn a)
  have cY : Continuous Y := by
    refine ((cw.pow 3).mul cv).div ((cu.mul cx).mul cy) ?_
    intro a
    exact mul_ne_zero (mul_ne_zero (nn _ (by rw [hu]; norm_num))
      (nn _ (by rw [hx]; norm_num))) (nn _ (by rw [hy]; norm_num))
  have hb := moments_to_b H X Y ch cX cY hm
  let μ := volume.restrict (Set.Icc (0 : Fin 5 → ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hi := integrate_series μ H (fun a => X a * (1-Y a))
    ch.measurable (cX.mul (continuous_const.sub cY)).measurable
    (fun a => (bounds a).1) (fun a => (bounds a).2)
  let T : ℕ → ℝ := fun n =>
    b n * (8210 * (n : ℝ)^2 + 5095 * n + 1014) * (-1/243 : ℝ)^n
  have hsum : HasSum (fun n => (T n : ℂ)) ((13851 / (2 * Real.pi^2) : ℝ) : ℂ) := by
    rw [← show (∫ a in Set.Icc (0 : Fin 5 → ℝ) 1,
      let t := X a * (1-Y a) * (-1/243)
      H a * ((1014 + 11277*t + 4129*t^2)/(1-t)^3)) =
        ((13851 / (2 * Real.pi^2) : ℝ) : ℂ) from hv]
    refine hi.congr_fun ?_
    intro n
    unfold μ T
    rw [hb]
    push_cast
    rfl
  have hs : ∑' n, T n = 13851 / (2 * Real.pi^2) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    exact hsum.tsum_eq
  refine ⟨19, ?_⟩
  change 2 * Real.pi^2 * (∑' n, T n) / 729 = ((19 : ℤ) : ℝ)
  rw [hs]
  norm_num
  field_simp [Real.pi_ne_zero]
  ring

end OMA.R_mo_514194_R2_H4_R1
