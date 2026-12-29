import OMAStatements.S_mo_492041
import Mathlib

namespace OMA_mo_492041

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private noncomputable abbrev μY : Measure Bool := uniformOn .univ

private noncomputable abbrev νX : Measure (ℕ × Bool) := (poissonMeasure 1).prod μY

private noncomputable def k (y : Bool) (x : ℕ × Bool) : ℝ :=
  if x.2 = y then 2⁻¹ ^ (x.1 + 1) else 1 - 2⁻¹ ^ (x.1 + 1)

private lemma k_mem (y : Bool) (x : ℕ × Bool) : 0 < k y x ∧ k y x < 1 := by
  have h0 : (0 : ℝ) < 2⁻¹ ^ (x.1 + 1) := by positivity
  have h1 : (2⁻¹ : ℝ) ^ (x.1 + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  unfold k
  split_ifs <;> constructor <;> linarith

private lemma k_bd (y : Bool) (x : ℕ × Bool) : ‖k y x‖ ≤ 1 :=
  (Real.norm_of_nonneg (k_mem y x).1.le).trans_le (k_mem y x).2.le

private lemma k_memLp (y : Bool) : MemLp (k y) ∞ νX :=
  memLp_top_of_bound .of_discrete 1 (.of_forall (k_bd y))

private lemma k_mul (y : Bool) {g : ℕ × Bool → ℝ} (hg : Integrable g νX) :
    Integrable (fun x => k y x * g x) νX :=
  hg.bdd_mul .of_discrete (.of_forall (k_bd y))

private lemma split (g : ℕ × Bool → ℝ) (hg : Integrable g νX) :
    ∫ x, g x ∂νX = (∫ x, k true x * g x ∂νX) + ∫ x, k false x * g x ∂νX := by
  rw [← integral_add (k_mul _ hg) (k_mul _ hg)]
  congr 1; ext x
  rw [← add_mul]
  cases h : x.2 <;> simp [k, h]

private noncomputable def φ (y : Bool) : Lp ℝ 1 νX →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing νX ∞ 1 ((k_memLp y).toLp _)

private lemma φ_apply (y : Bool) (f : Lp ℝ 1 νX) : φ y f = ∫ x, k y x * f x ∂νX := by
  refine (ContinuousLinearMap.lpPairing_eq_integral _ _ _).trans (integral_congr_ae ?_)
  filter_upwards [(k_memLp y).coeFn_toLp] with x hx
  rw [hx]; rfl

private noncomputable def T : Lp ℝ 1 νX →L[ℝ] Lp ℝ 1 μY :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun g => (MemLp.of_discrete : MemLp g 1 μY).toLp g
       map_add' := fun _ _ => MemLp.toLp_add _ _
       map_smul' := fun _ _ => MemLp.toLp_const_smul _ _ } : (Bool → ℝ) →ₗ[ℝ] Lp ℝ 1 μY) ∘L
    .pi fun y => (2 : ℝ) • φ y

private lemma coeY (g : Bool → ℝ) (h : MemLp g 1 μY) (y : Bool) : h.toLp g y = g y :=
  ae_iff_of_countable.mp h.coeFn_toLp y (by simp [uniformOn_univ])

private lemma T_apply (f : Lp ℝ 1 νX) (y : Bool) : T f y = 2 * ∫ x, k y x * f x ∂νX := by
  rw [← φ_apply]; exact coeY _ .of_discrete y

private lemma integral_μY (g : Bool → ℝ) : ∫ y, g y ∂μY = (g true + g false) / 2 := by
  rw [integral_fintype .of_finite]
  simp [measureReal_def, uniformOn_univ]; ring

private lemma normY (g : Lp ℝ 1 μY) : ‖g‖ = (|g true| + |g false|) / 2 :=
  (L1.norm_eq_integral_norm g).trans (integral_μY _)

private lemma T_markov : OMA.S_mo_492041.IsMarkovOperator T := by
  refine ⟨fun f hf => ?_, Lp.ext ?_, fun f => ?_⟩
  · rw [← Lp.coeFn_nonneg] at hf ⊢
    refine .of_forall fun y => ?_
    rw [T_apply]
    refine mul_nonneg zero_le_two (integral_nonneg_of_ae ?_)
    filter_upwards [hf] with x hx
    exact mul_nonneg (k_mem y x).1.le hx
  · filter_upwards [Lp.coeFn_const 1 μY (1 : ℝ)] with y hy
    have h : ∫ x, k y x * (Lp.const 1 νX (1 : ℝ) : ℕ × Bool → ℝ) x ∂νX = ∫ x, k y x ∂νX := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 1 νX (1 : ℝ)] with x hx
      rw [hx]; exact mul_one _
    rw [hy, T_apply, h, integral_prod _ ((k_memLp y).integrable le_top)]
    cases y <;> simp [integral_μY, k]
  · rw [integral_μY, T_apply, T_apply, split _ (L1.integrable_coeFn f)]; ring

private lemma T_le (f : Lp ℝ 1 νX) : ‖T f‖ ≤ ‖f‖ := by
  have h : ∀ y, |T f y| ≤ 2 * ∫ x, k y x * |f x| ∂νX := fun y => by
    rw [T_apply, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq ?_) zero_le_two
    simp [abs_mul, abs_of_pos (k_mem _ _).1]
  have h2 : ‖f‖ = _ := (L1.norm_eq_integral_norm f).trans (split _ (L1.integrable_coeFn f).abs)
  simp only [Real.norm_eq_abs] at h2
  rw [normY]; linarith [h true, h false]

private lemma hw (z : ℕ × Bool) : νX.real {z} ≠ 0 := by
  rw [← Prod.mk.eta (p := z), ← Set.singleton_prod_singleton, measureReal_prod_prod]
  exact mul_ne_zero (poissonMeasure_real_singleton_pos _ one_pos).ne'
    (by simp [measureReal_def, uniformOn_univ])

private noncomputable def e (z : ℕ × Bool) : Lp ℝ 1 νX :=
  indicatorConstLp 1 (measurableSet_singleton z) (measure_ne_top _ _) (νX.real {z})⁻¹

private lemma e_norm (z : ℕ × Bool) : ‖e z‖ = 1 := by
  simp [e, norm_indicatorConstLp, Real.norm_of_nonneg measureReal_nonneg, hw]

private lemma φ_e (y : Bool) (z : ℕ × Bool) : φ y (e z) = k y z := by
  rw [φ_apply, integral_congr_ae (g := Set.indicator {z} fun _ => k y z * (νX.real {z})⁻¹),
    integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_comm,
    inv_mul_cancel_right₀ (hw z)]
  filter_upwards [show e z =ᵐ[νX] _ from indicatorConstLp_coeFn] with x hx
  rw [hx]; by_cases h : x = z <;> simp [h]

private lemma T_ball : T '' Metric.ball 0 1 = Metric.ball 0 1 := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun f hf => ?_) fun g hg => ?_
  · exact mem_ball_zero_iff.mpr ((T_le f).trans_lt (mem_ball_zero_iff.mp hf))
  rw [mem_ball_zero_iff, normY] at hg
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hg) (show (2⁻¹ : ℝ) < 1 by norm_num)
  set ε : ℝ := 2⁻¹ ^ (m + 1) with hε
  have hk : ∀ y c, k y (m, c) = if c = y then ε else 1 - ε := fun _ _ => rfl
  have h0 : 0 < ε := by positivity
  have h2 : 2 * ε < 1 - (|g true| + |g false|) / 2 := by
    rwa [hε, pow_succ', mul_inv_cancel_left₀ two_ne_zero]
  have h1 : 2 * ε < 1 := by linarith [abs_nonneg (g true), abs_nonneg (g false)]
  have hd : 0 < 2 * (1 - 2 * ε) := by linarith
  have h3 : ∀ p q : ℝ, |(p * (1 - ε) - q * ε) / (2 * (1 - 2 * ε))| ≤
      (|p| * (1 - ε) + |q| * ε) / (2 * (1 - 2 * ε)) := fun p q => by
    rw [abs_div, abs_of_pos hd]
    gcongr
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg (show 0 ≤ 1 - ε by linarith)]
  refine ⟨((g false * (1 - ε) - g true * ε) / (2 * (1 - 2 * ε))) • e (m, true) +
    ((g true * (1 - ε) - g false * ε) / (2 * (1 - 2 * ε))) • e (m, false), ?_,
    Lp.ext (.of_forall fun y => ?_)⟩
  · rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, e_norm, e_norm, mul_one, mul_one]
    refine (add_le_add (h3 _ _) (h3 _ _)).trans_lt ?_
    rw [← add_div, div_lt_one hd]; linarith
  · rw [T_apply, ← φ_apply, map_add, map_smul, map_smul, φ_e, φ_e]
    have : 1 - 2 * ε ≠ 0 := by linarith
    cases y <;> simp [hk] <;> field_simp <;> ring

private lemma counterexample
    (heq : T '' closure (Metric.ball 0 1) = closure (Metric.ball 0 1)) : False := by
  simp only [closure_ball _ one_ne_zero] at heq
  have hg : (MemLp.of_discrete : MemLp (fun y => if y then (2 : ℝ) else 0) 1 μY).toLp _ ∈
      Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, normY, coeY, coeY]; norm_num
  rw [← heq] at hg
  obtain ⟨f, hf, hfg⟩ := hg
  rw [mem_closedBall_zero_iff, L1.norm_eq_integral_norm] at hf
  have hi := L1.integrable_coeFn f
  have h1 : ∫ x, f x ∂νX = 1 := by
    rw [← T_markov.2.2 f, hfg, integral_μY]; simp [coeY]
  have h0 : ∫ x, k false x * f x ∂νX = 0 := by
    have h := T_apply f false
    rw [hfg, coeY] at h
    simpa using h.symm
  have hle : ∀ x, k true x * f x ≤ k true x * |f x| := fun x =>
    mul_le_mul_of_nonneg_left (le_abs_self _) (k_mem _ _).1.le
  have hnn : ∀ x, 0 ≤ |f x| - k true x * f x := fun x => sub_nonneg.mpr
    ((hle x).trans (mul_le_of_le_one_left (abs_nonneg _) (k_mem _ _).2.le))
  have h3 : (fun x => |f x| - k true x * f x) =ᵐ[νX] 0 := by
    refine (integral_eq_zero_iff_of_nonneg hnn (hi.abs.sub (k_mul _ hi))).mp
      (le_antisymm ?_ (integral_nonneg hnn))
    rw [integral_sub hi.abs (k_mul _ hi)]
    simp only [Real.norm_eq_abs] at hf
    linarith [split _ hi]
  have h4 : f =ᵐ[νX] 0 := by
    filter_upwards [h3] with x hx
    have hx : |f x| - k true x * f x = 0 := hx
    exact abs_eq_zero.mp (le_antisymm (by nlinarith [hle x, (k_mem true x).2]) (abs_nonneg _))
  rw [integral_eq_zero_of_ae h4] at h1
  exact zero_ne_one h1

end OMA_mo_492041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492041.main) := by
  intro h
  exact OMA_mo_492041.counterexample
    (h _ _ _ _ _ OMA_mo_492041.T_markov OMA_mo_492041.T_ball)
