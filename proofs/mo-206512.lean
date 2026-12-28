import OMAStatements.S_mo_206512
import Mathlib
-- Credit: @pankajarm

namespace OMA.X185w3C

open intervalIntegral Set
open OMA.S_mo_206512

theorem int_abs {a b x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in a..b, |x - y|) = ((x - a) ^ 2 + (b - x) ^ 2) / 2 := by
  have hc : Continuous fun y : ℝ => |x - y| := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable a x) (hc.intervalIntegrable _ b),
    integral_congr (g := (x - ·)) fun y hy => abs_of_nonneg (sub_nonneg.2 (uIcc_of_le hx.1 ▸ hy).2),
    integral_congr (g := (· - x)) fun y hy => (abs_sub_comm _ _).trans
      (abs_of_nonneg (sub_nonneg.2 (uIcc_of_le hx.2 ▸ hy).1)),
    integral_sub intervalIntegrable_const intervalIntegrable_id,
    integral_sub intervalIntegrable_id intervalIntegrable_const]
  simp
  ring

theorem cs_one {g : ℝ → ℝ} (hg : Continuous g) {c d : ℝ} (hcd : c ≤ d) :
    (∫ t in c..d, g t) ^ 2 ≤ (d - c) * ∫ t in c..d, g t ^ 2 := by
  have h : ∀ s : ℝ, 0 ≤ (d - c) * (s * s) + (2 * ∫ t in c..d, g t) * s + ∫ t in c..d, g t ^ 2 := fun s => by
    have h := integral_nonneg (μ := MeasureTheory.volume) hcd fun t _ => sq_nonneg (g t + s)
    simp only [add_sq] at h
    rw [integral_add, integral_add, integral_mul_const, integral_const_mul, integral_const, smul_eq_mul] at h
    · linarith
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have := discrim_le_zero h
  unfold discrim at this
  linarith

theorem cd_iter {u : ℝ → ℝ} {m j : ℕ} (hu : ContDiff ℝ m u) (hj : j < m) :
    ContDiff ℝ 1 (iteratedDeriv j u) := by
  rw [iteratedDeriv_eq_iterate]
  exact (hu.of_le (mod_cast (by omega : 1 + j ≤ m))).iterate_deriv' 1 j

theorem part2 (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ m u) (hz : HasZeroMoments m a b u) :
    ∀ j ≤ m, sobolevL2SeminormSq j a b u ≤
      ((b - a) ^ 2 / 6) ^ (m - j) * sobolevL2SeminormSq m a b u := fun j hj => by
  refine Nat.decreasingInduction (fun j hj ih => ?_) (by simp) hj
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (b - a) ^ 2 / 6)).trans_eq
    (by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ]; ring))
  unfold sobolevL2SeminormSq
  rw [iteratedDeriv_succ]
  have hf := cd_iter hu hj
  have h0 := hz j hj
  generalize iteratedDeriv j u = f at hf h0 ⊢
  have hc := hf.continuous
  have hd := hf.continuous_deriv le_rfl
  have hpt : ∀ x ∈ Icc a b, (b - a) * f x ^ 2 + ∫ y in a..b, f y ^ 2 ≤
      (∫ t in a..b, deriv f t ^ 2) * (((x - a) ^ 2 + (b - x) ^ 2) / 2) := fun x hx => by
    have key : ∀ y ∈ Icc a b, (f x - f y) ^ 2 ≤ (∫ t in a..b, deriv f t ^ 2) * |x - y| := fun y hy => by
      wlog h : y ≤ x generalizing x y
      · rw [← neg_sub, neg_sq, abs_sub_comm]; exact this y hy x hx (le_of_not_ge h)
      rw [← integral_deriv_of_contDiffOn_uIcc hf.contDiffOn, abs_of_nonneg (sub_nonneg.2 h), mul_comm]
      exact (cs_one hd h).trans (mul_le_mul_of_nonneg_left (integral_mono_interval hy.1 h hx.2
        (.of_forall fun _ => sq_nonneg _) ((hd.pow 2).intervalIntegrable _ _)) (sub_nonneg.2 h))
    have h := integral_mono_on (μ := MeasureTheory.volume) hab.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) key
    rw [integral_const_mul, int_abs hx] at h
    refine le_of_eq_of_le ?_ h
    simp only [sub_sq]
    rw [integral_add, integral_sub, integral_const_mul, h0, integral_const, smul_eq_mul]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h := integral_mono_on (μ := MeasureTheory.volume) hab.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [integral_add, integral_const_mul, integral_const, smul_eq_mul, integral_const_mul, integral_div,
    integral_add, integral_comp_sub_right (· ^ 2), integral_comp_sub_left (· ^ 2), integral_pow, integral_pow] at h
  · exact le_of_mul_le_mul_left (by linear_combination h / 2) (sub_pos.2 hab)
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem proj_exists (a b : ℝ) (hab : a < b) : ∀ (m : ℕ) (u : ℝ → ℝ), ContDiff ℝ m u →
    ∃ c : Fin m → ℝ, HasZeroMoments m a b fun x => u x - ∑ i : Fin m, c i * x ^ (i : ℕ) := by
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨0, fun k hk => absurd hk k.not_lt_zero⟩
  | succ m ih =>
    intro u hu
    obtain ⟨c, hz⟩ := ih (deriv u) (.deriv' (mod_cast hu))
    set A : ℝ → ℝ := fun x => ∑ i : Fin m, c i / ((i : ℕ) + 1) * x ^ ((i : ℕ) + 1) with hA
    have hAd : ∀ x, HasDerivAt A (∑ i : Fin m, c i * x ^ (i : ℕ)) x := fun x => by
      refine .fun_sum fun i _ => ((hasDerivAt_pow _ x).const_mul _).congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; field_simp
    set κ := (∫ x in a..b, (u x - A x)) / (b - a) with hκ
    refine ⟨Fin.cons κ fun i => c i / ((i : ℕ) + 1), fun k hk => ?_⟩
    have e : (fun x => u x - ∑ i : Fin (m + 1), (Fin.cons κ fun i => c i / ((i : ℕ) + 1) : Fin (m + 1) → ℝ) i
        * x ^ (i : ℕ)) = fun x => u x - A x - κ := by
      funext x
      simp [Fin.sum_univ_succ, A]; ring
    rw [e]
    cases k with
    | zero =>
      have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hAd x).continuousAt
      rw [iteratedDeriv_zero, integral_sub (f := fun x => u x - A x) ((hu.continuous.sub hAc).intervalIntegrable _ _) intervalIntegrable_const,
        integral_const, smul_eq_mul, hκ, mul_div_cancel₀ _ (sub_ne_zero.2 hab.ne'), sub_self]
    | succ k =>
      have : deriv (fun x => u x - A x - κ) = fun x => deriv u x - ∑ i : Fin m, c i * x ^ (i : ℕ) :=
        funext fun x => (((hu.differentiable (by simp) x).hasDerivAt.sub (hAd x)).sub_const κ).deriv
      rw [iteratedDeriv_succ', this]
      exact hz k (by omega)

end OMA.X185w3C

open intervalIntegral Set OMA.S_mo_206512 OMA.X185w3C in
theorem OMA.solution : type_of% @OMA.S_mo_206512.main := by
  refine ⟨⟨fun a b hab m u M hu hz _ hM j hj => ?_, fun a b hab => ?_⟩, part2,
    fun a b hab m u hu hz j hj => ?_, fun d m hm R M hR _ G hG u hu x hx y hy => ?_, fun a b hab m u hu => ?_⟩
  · refine Nat.decreasingInduction (fun j hj ih x hx => ?_) (by simpa using hM) hj
    rw [show m - j = m - (j + 1) + 1 by omega, pow_succ]
    rw [iteratedDeriv_succ] at ih
    have hf := cd_iter hu hj
    have h0 := hz j hj
    generalize iteratedDeriv j u = f at hf h0 ih ⊢
    have hc := hf.continuous
    have e : (∫ y in a..b, (f x - f y)) = (b - a) * f x := by
      rw [integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), h0, sub_zero, integral_const, smul_eq_mul]
    have h : ‖∫ y in a..b, (f x - f y)‖ ≤ ∫ y in a..b, _ * |x - y| :=
      norm_integral_le_of_norm_le hab.le (.of_forall fun y hy => (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hf.differentiable one_ne_zero t) ih (Ioc_subset_Icc_self hy) hx)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [e, integral_const_mul, int_abs hx, norm_mul, Real.norm_of_nonneg (sub_pos.2 hab).le] at h
    refine le_of_mul_le_mul_left (h.trans ?_) (sub_pos.2 hab)
    nlinarith [mul_nonneg ((abs_nonneg _).trans (ih x hx)) (mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2))]
  · intro v
    refine ⟨by fun_prop, fun k hk => ?_, fun x _ => by simp [v], ?_⟩
    · obtain rfl : k = 0 := by omega
      simp [v]; ring
    · simp [v]
      rw [abs_of_nonneg (by linarith)]; ring
  · refine Nat.decreasingInduction (fun j hj ih => ?_) (by simp) hj
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih (sub_pos.2 hab).le).trans_eq
      (by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ]; ring))
    unfold sobolevL1Seminorm
    rw [iteratedDeriv_succ]
    have hf := cd_iter hu hj
    have h0 := hz j hj
    generalize iteratedDeriv j u = f at hf h0 ⊢
    have hc := hf.continuous
    have hd := hf.continuous_deriv le_rfl
    obtain ⟨z, hz', e⟩ := exists_eq_interval_average hab.ne hc.continuousOn
    rw [interval_average_eq, h0, smul_zero] at e
    rw [uIoo_of_le hab.le] at hz'
    have hpt : ∀ x ∈ Icc a b, |f x| ≤ ∫ t in a..b, |deriv f t| := fun x hx => by
      have hz1 := Ioo_subset_Icc_self hz'
      have : |f x - f z| ≤ ∫ t in a..b, |deriv f t| := by
        rw [← integral_deriv_of_contDiffOn_uIcc hf.contDiffOn, integral_of_le hab.le]
        exact norm_integral_le_integral_norm_uIoc.trans (MeasureTheory.setIntegral_mono_set hd.norm.integrableOn_Ioc
          (.of_forall fun _ => norm_nonneg _) (Ioc_subset_Ioc (le_min hz1.1 hx.1) (max_le hz1.2 hx.2)).eventuallyLE)
      rwa [e, sub_zero] at this
    refine (integral_mono_on hab.le (hc.abs.intervalIntegrable _ _) intervalIntegrable_const hpt).trans_eq ?_
    rw [integral_const, smul_eq_mul]
  · obtain ⟨hcd, hbd⟩ := hu x hx y hy
    have g1 : u (lineSegment y x 1) = u x := congrArg u (funext fun i => by simp [lineSegment])
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨ξ, hξ, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x := 1) (n := n)
      (f := fun t => u (lineSegment y x t)) zero_ne_one (by simpa using hcd)
    simp only [zero_le_one, uIcc_of_le, uIoo_of_le, g1, sub_zero, one_pow, mul_one] at he hξ
    rw [Nat.add_sub_cancel, he, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ((hbd ξ (Ioo_subset_Icc_self hξ)).trans ?_) (Nat.cast_nonneg _)
    gcongr
    exact (Real.sqrt_le_sqrt (hG x hx y hy)).trans_eq (Real.sqrt_sq hR)
  · obtain ⟨c, hz⟩ := proj_exists a b hab m u hu
    set q : ℝ → ℝ := fun x => ∑ i : Fin m, c i * x ^ (i : ℕ) with hq'
    have hq : ContDiff ℝ m q := by rw [hq']; fun_prop
    have hd : ∀ x : ℝ, iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x := fun x => by
      rw [iteratedDeriv_fun_sub hu.contDiffAt hq.contDiffAt, hq', iteratedDeriv_fun_sum fun i _ => by fun_prop]
      simp [Nat.descFactorial_eq_zero_iff_lt.2 (Fin.is_lt _)]
    refine ⟨⟨q, ⟨c, fun _ => rfl⟩, hu.sub hq, hz, hd⟩, fun F K hK hF hB => ?_⟩
    rw [← hF u q ⟨c, fun _ => rfl⟩, mul_assoc, Finset.sum_mul]
    refine (hB _ (hu.sub hq)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hK)
    have e : sobolevL2SeminormSq m a b (fun x => u x - q x) = sobolevL2SeminormSq m a b u := by
      simp only [sobolevL2SeminormSq, hd]
    rw [← e, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (part2 a b hab m _ (hu.sub hq) hz j (Finset.mem_range_succ_iff.1 hj))
