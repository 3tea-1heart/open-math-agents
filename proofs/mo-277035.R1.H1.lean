import OMAReductions.R_mo_277035_R1
import Mathlib

section
open OMA.S_mo_277035 MeasureTheory intervalIntegral Set

theorem mo277035_sub (f : ℝ → ℝ) (t n : ℝ) :
    (∫ x in t..n * t, f x) = t * ∫ x in 1..n, f (t * x) := by
  rw [mul_integral_comp_mul_left, mul_one, mul_comm]

noncomputable def mo277035_B (n u v w : ℝ) : ℝ :=
  ∫ a in u..n * u, ∫ b in v..n * v, ∫ c in w..n * w, heron a b c

theorem mo277035_swap (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y :=
  intervalIntegral_intervalIntegral_swap <|
    (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem mo277035_comm12 (n u v w : ℝ) : mo277035_B n u v w = mo277035_B n v u w := by
  unfold mo277035_B
  rw [mo277035_swap]
  · exact integral_congr fun b _ => integral_congr fun a _ => integral_congr fun c _ => by
      unfold heron
      ring_nf
  · unfold heron Function.uncurry
    fun_prop

theorem mo277035_comm23 (n u v w : ℝ) : mo277035_B n u v w = mo277035_B n u w v := by
  refine integral_congr fun a _ => ?_
  rw [mo277035_swap]
  · exact integral_congr fun c _ => integral_congr fun b _ => by
      unfold heron
      ring_nf
  · unfold heron Function.uncurry
    fun_prop

theorem mo277035_step (n : ℝ) (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hu1 : u 1 = 1) (hv1 : v 1 = 1) :
    HasDerivAt (fun t => mo277035_B n t (u t) (v t) - mo277035_B n 1 (u t) (v t))
      (n * (∫ b in 1..n, ∫ c in 1..n, heron n b c) - ∫ b in 1..n, ∫ c in 1..n, heron 1 b c) 1 := by
  let P : ℝ → ℝ → ℝ := fun t a => ∫ b in u t..n * u t, ∫ c in v t..n * v t, heron a b c
  have hP : Continuous P.uncurry := by
    simp only [P, mo277035_sub]
    unfold heron Function.uncurry
    fun_prop
  let K : ℝ → ℝ → ℝ := fun c t => c * ∫ x in 0..1, P t (c + c * (t - 1) * x)
  have hK (c) : Continuous (K c) := by
    unfold K
    fun_prop
  have e (c t : ℝ) : (∫ a in c..c * t, P t a) = (t - 1) * K c t := by
    dsimp only [K]
    rw [← mul_assoc, mul_comm (t - 1), mul_integral_comp_add_mul]
    ring_nf
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((((hK n).sub (hK 1)).tendsto' 1 _ ?_).mono_left nhdsWithin_le_nhds).congr' ?_
  · simp [K, P, hu1, hv1]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, Pi.sub_apply, sub_self, sub_zero]
    rw [eq_div_iff (sub_ne_zero.mpr ht), mul_comm, mul_sub, ← e, ← e, one_mul, mo277035_B,
      mo277035_B, mul_one]
    refine (integral_interval_sub_interval_comm' ?_ ?_ ?_).symm
    all_goals exact (hP.uncurry_left t).intervalIntegrable _ _

theorem OMA.solution : OMA.R_mo_277035_R1.H1 :=
  fun n _ => by
  have h := ((mo277035_step n id id continuous_id continuous_id rfl rfl).add
    (mo277035_step n (fun _ => 1) id continuous_const continuous_id rfl rfl)).add
    (mo277035_step n (fun _ => 1) (fun _ => 1) continuous_const continuous_const rfl rfl)
  have s (t) : mo277035_B n t t t = t ^ 5 * mo277035_B n 1 1 1 := by
    have q (a b c : ℝ) : heron (t * a) (t * b) (t * c) = t ^ 2 * heron a b c := by
      unfold heron
      rw [mul_div, ← Real.sqrt_sq (sq_nonneg t), ← Real.sqrt_mul (sq_nonneg _)]
      ring_nf
    simp only [mo277035_B, mo277035_sub _ t, q, intervalIntegral.integral_const_mul, mul_one]
    ring
  have H := h.unique ((((hasDerivAt_pow 5 1).mul_const (mo277035_B n 1 1 1)).sub_const
    (mo277035_B n 1 1 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [Pi.add_apply, id, mo277035_comm12 n t 1, mo277035_comm23 n 1 t 1, s t]
      ring))
  have c (z a b : ℝ) : heron z a b = heron a b z := by
    unfold heron
    ring_nf
  norm_num [mo277035_B, c n, c 1] at H
  linarith

end
