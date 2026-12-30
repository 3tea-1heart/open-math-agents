import OMAStatements.S_mo_303892

-- Expectations of products under mu are products of one-dimensional Gaussian lower integrals. Summability over pairs comes
-- from lam (a, b) ≥ |a + 1/2| |b + 1/2|, divergence from lam (unpair n) ≤ 1 + 2 n, and E exp (- ∑_F x_k^2) → 0.
open MeasureTheory ProbabilityTheory OMA.S_mo_303892 Finset

lemma pos (k) : 0 < lam k := by unfold lam; positivity

lemma sv (k) : (stationaryVar k : ℝ) = 1 / (2 * lam k) :=
  Real.coe_toNNReal _ (by have := pos k; positivity)

lemma ev {f : ℝ → ENNReal} (h : Measurable f) (k) : ∫⁻ x, f (x k) ∂mu = ∫⁻ y, f y ∂gaussianReal 0 (stationaryVar k) :=
  (measurePreserving_eval_infinitePi _ k).lintegral_comp h

lemma div : ¬ Summable fun k => 1 / lam k := fun h => by
  have : Summable fun n : ℕ => 1 / 2 * (1 / ((n + 1 : ℕ) : ℝ)) :=
    (h.comp_injective (i := fun n : ℕ => ((n.unpair.1 : ℤ), (n.unpair.2 : ℤ))) fun m n h => by
      simp at h
      rw [← m.pair_unpair, h.1, h.2, n.pair_unpair]).of_nonneg_of_le (fun _ => by positivity) fun n => by
      have := Nat.max_sq_add_min_le_pair n.unpair.1 n.unpair.2
      rw [n.pair_unpair] at this
      have a : (n.unpair.1 : ℝ) ^ 2 ≤ n := mod_cast (Nat.pow_le_pow_left (le_max_left _ _) 2).trans (Nat.le_of_add_right_le this)
      have b : (n.unpair.2 : ℝ) ^ 2 ≤ n := mod_cast (Nat.pow_le_pow_left (le_max_right _ _) 2).trans (Nat.le_of_add_right_le this)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (pos _) (by simp [lam]; linarith)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ((summable_mul_left_iff (by simp)).1 this))

lemma gexp (k) : ∫⁻ y, ENNReal.ofReal (Real.exp (-y ^ 2)) ∂gaussianReal 0 (stationaryVar k) = ENNReal.ofReal √(1 / (1 + 1 / lam k)) := by
  have l := pos k
  have e : ∫ y, Real.exp (-y ^ 2) ∂gaussianReal 0 (stationaryVar k) = √(1 / (1 + 1 / lam k)) := by
    rw [integral_gaussianReal_eq_integral_smul fun h => by have := sv k; simp [h, l.ne'] at this]
    have (x : ℝ) : gaussianPDFReal 0 (stationaryVar k) x • Real.exp (-x ^ 2) =
        (√(2 * Real.pi * (1 / (2 * lam k))))⁻¹ * Real.exp (-(lam k + 1) * x ^ 2) := by
      rw [gaussianPDFReal, sv, smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    simp_rw [this]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [← e, ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (by rw [e]; positivity)) (ae_of_all _ fun _ => (Real.exp_pos _).le)]

theorem OMA.solution : type_of% @OMA.S_mo_303892.main := by
  refine ⟨fun t h => ?_, fun a h => ?_, ?_⟩
  · rw [Measure.infinitePi_map_pi (f := fun k (p : ℝ × ℝ) => Real.exp (-(lam k * t)) * p.1 + p.2) _ fun k => by fun_prop, mu]
    congr with k : 1
    rw [show (fun p : ℝ × ℝ => Real.exp (-(lam k * t)) * p.1 + p.2) =
        (fun p => p.1 + p.2) ∘ Prod.map (Real.exp (-(lam k * t)) * ·) id from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, Measure.map_id]
    refine (gaussianReal_conv_gaussianReal ..).trans ?_
    congr 1
    · simp
    · have l := pos k
      have e : Real.exp (-(2 * lam k * t)) = Real.exp (-(lam k * t)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have u : Real.exp (-(lam k * t)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
      have : (noiseVar t k : ℝ) = (1 - Real.exp (-(lam k * t)) ^ 2) / (2 * lam k) := by
        rw [← e]
        exact Real.coe_toNNReal _ (div_nonneg (by rw [e]; nlinarith [Real.exp_pos (-(lam k * t))]) (by positivity))
      apply NNReal.eq
      simp [this, sv]
      field_simp
      ring
  · have s := (Real.summable_one_div_int_add_rpow (1 / 2) (1 + a)).2 (by linarith)
    have S : Summable fun k => lam k ^ (-a) * (1 / (2 * lam k)) := by
      refine (s.mul_of_nonneg s (fun _ => by positivity) fun _ => by positivity).of_nonneg_of_le
        (fun k => by have := pos k; positivity) fun k => ?_
      have o (n : ℤ) : 0 < |(n : ℝ) + 1 / 2| := abs_pos.2 fun h => by
        have : 2 * n + 1 = 0 := mod_cast (by linarith : 2 * (n : ℝ) + 1 = 0)
        omega
      have l := pos k
      have := mul_pos (o k.1) (o k.2)
      trans 1 / lam k ^ (1 + a)
      · rw [Real.rpow_add l, Real.rpow_one, Real.rpow_neg l.le]
        field_simp
        norm_num
      · rw [one_div_mul_one_div, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        gcongr
        have := two_mul_le_add_sq |(k.1 : ℝ) + 1 / 2| |(k.2 : ℝ) + 1 / 2|
        rw [sq_abs, sq_abs] at this
        unfold lam
        nlinarith [sq_nonneg (k.1 - 1 : ℝ), sq_nonneg (k.2 - 1 : ℝ)]
    have n k (y : ℝ) : 0 ≤ lam k ^ (-a) * y ^ 2 := by have := pos k; positivity
    have : ∫⁻ x, ∑' k, ENNReal.ofReal (lam k ^ (-a) * x k ^ 2) ∂mu ≠ ⊤ := by
      have m k : Measurable fun x : ℤ × ℤ → ℝ => ENNReal.ofReal (lam k ^ (-a) * x k ^ 2) := by fun_prop
      rw [lintegral_tsum fun k => (m k).aemeasurable]
      convert S.tsum_ofReal_ne_top with k
      rw [ev (f := fun y => ENNReal.ofReal (lam k ^ (-a) * y ^ 2)) (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (f := fun y => lam k ^ (-a) * y ^ 2)
        ((memLp_id_gaussianReal 2).integrable_sq.const_mul _) (ae_of_all _ (n k)), integral_const_mul, ← sv]
      congr
      have := variance_of_integral_eq_zero (μ := gaussianReal 0 (stationaryVar k)) (X := fun x => x) (by fun_prop) (by simp)
      rw [variance_fun_id_gaussianReal] at this
      exact this.symm
    filter_upwards [ae_lt_top (by fun_prop) this] with x h
    simpa [ENNReal.toReal_ofReal (n _ _)] using ENNReal.summable_toReal h.ne
  · have H (n : ℕ) : ∃ F, (n : ℝ) < ∑ k ∈ F, 1 / lam k := by
      by_contra! c
      exact div (summable_of_sum_le (fun k => (one_div_pos.2 (pos k)).le) c)
    choose F H using H
    have z : ∫⁻ x, ⨅ n, ∏ k ∈ F n, ENNReal.ofReal (Real.exp (-x k ^ 2)) ∂mu = 0 := by
      refine le_antisymm (ge_of_tendsto' (x := .atTop) (f := fun n : ℕ => ENNReal.ofReal √(1 / (n + 1))) ?_ fun n => (lintegral_mono fun x => iInf_le _ n).trans ?_) bot_le
      · simpa using ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      · have e k := (ev (f := fun y => ENNReal.ofReal (Real.exp (-y ^ 2))) (by fun_prop) k).trans (gexp k)
        unfold mu at e ⊢
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_infinitePi (X := fun _ y => ENNReal.ofReal (Real.exp (-y ^ 2))) fun _ => by fun_prop)
          fun _ => by fun_prop]
        simp only [e]
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.sqrt_nonneg _, ← Real.sqrt_prod _ fun k _ => by have := pos k; positivity]
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
        have (F : Finset (ℤ × ℤ)) : 1 + ∑ k ∈ F, 1 / lam k ≤ ∏ k ∈ F, (1 + 1 / lam k) := by
          have q k := (one_div_pos.2 (pos k)).le
          induction F using Finset.cons_induction with
          | empty => simp
          | cons a s _ i =>
            rw [sum_cons, prod_cons]
            nlinarith [mul_nonneg (q a) (sum_nonneg fun k (_ : k ∈ s) => q k), mul_le_mul_of_nonneg_left i (q a)]
        rw [prod_div_distrib, prod_const_one]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [H n, this (F n)])
    rw [lintegral_eq_zero_iff (by fun_prop)] at z
    filter_upwards [z] with x h s
    have : ENNReal.ofReal (Real.exp (-∑' k, x k ^ 2)) ≤ 0 := (le_iInf fun n => by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, sum_neg_distrib]
      gcongr
      exact s.sum_le_tsum _ fun _ _ => sq_nonneg _).trans_eq h
    exact absurd this (by simp [Real.exp_pos])
