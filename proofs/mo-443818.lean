import OMAStatements.S_mo_443818

section
open OMA.S_mo_443818
open MeasureTheory Set Filter

private lemma stair_bound (x : ℝ) (hx : 0 < x) : |stair x - (2 * x - 2)| ≤ 2 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rw [stair, abs_le]
  rcases max_cases 0 ((⌊x⌋ : ℝ) - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> constructor <;> linarith

private lemma energy {lam : ℝ} {u du : ℝ → ℝ} (hu : Mode lam u du)
    (hU : IntegrableOn (fun x => u x ^ 2) (Ioi 0)) (nU : (∫ x in Ioi (0:ℝ), u x ^ 2) = 1) :
    du 0 ^ 2 + lam * u 0 ^ 2 = 1 := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => by
    have h1 := hu.first x hx
    have h2 := hu.second x hx
    exact ((h2.mul h2).sub ((((hasDerivAt_id' x).mul h1).mul h1).sub ((h1.mul h1).const_mul lam))).congr_deriv
      (by simp only [Pi.mul_apply]; ring)) hU.fun_neg
    ((hu.derivDecay.mul hu.derivDecay).sub ((hu.linearDecay.mul hu.decay).sub ((hu.decay.mul hu.decay).const_mul lam)))
  rw [integral_neg, nU] at this
  linear_combination this

theorem OMA.solution : type_of% @OMA.S_mo_443818.main := by
  refine ⟨fun A _ hA => ?_, fun lam μ u du v dv hu hv hμ hne hz hd hi hj hU hV nU nV => ?_⟩
  · obtain ⟨c, hc, hcw⟩ := hA.isBigO.exists_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 hcw.bound
    refine ⟨2 * c^2, by positivity, max N 9, fun lam hlam μ hμ => ?_⟩
    have hA' : ∀ y ≥ max N 9, |A y| ≤ c * Real.exp (-2*y) := fun y hy => by
      obtain ⟨h1, h9⟩ := max_le_iff.1 hy
      refine (hN y h1).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      have hs : 3 ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
      have hden : 1 ≤ 2 * √Real.pi * √(√y) := by
        nlinarith [Real.one_le_sqrt.2 (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]),
          Real.one_le_sqrt.2 (show 1 ≤ √y by linarith)]
      rw [positiveTail, Real.norm_of_nonneg (by positivity)]
      exact (div_le_self (Real.exp_pos _).le hden).trans (Real.exp_le_exp.2 (by nlinarith))
    rw [literalNumerator, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul (2 * c^2 * Real.exp (-lam-μ)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)).trans_eq
      (by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one])
    have hs2 : stair x ≤ 2 * Real.exp x := by
      linarith [(abs_le.1 (stair_bound x hx)).2, Real.add_one_le_exp x]
    have hs0 : 0 ≤ stair x := by unfold stair; positivity
    have hexp : Real.exp x * Real.exp (-2*(x+lam)) * Real.exp (-2*(x+μ)) ≤ Real.exp (-lam-μ) * Real.exp (-x) := by
      simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [le_max_right N 9])
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hs0]
    calc _ ≤ (2 * Real.exp x) * (c * Real.exp (-2*(x+lam))) * (c * Real.exp (-2*(x+μ))) := by
          gcongr <;> exact hA' _ (by linarith)
      _ ≤ _ := by linear_combination (2 * c^2) * hexp
  · have a : du 0 ^ 2 = 1 := by simpa [hz] using energy hu hU nU
    have b : μ * v 0 ^ 2 = 1 := by simpa [hd] using energy hv hV nV
    have hW : |du 0 * v 0| = (√μ)⁻¹ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_inv, mul_pow, a, one_mul, eq_inv_of_mul_eq_one_right b]
    have hD : lam - μ ≠ 0 := sub_ne_zero.2 hne
    have h0 : (lam - μ) * (∫ x in Ioi (0:ℝ), u x * v x) = du 0 * v 0 := by
      have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => (((hu.second x hx).mul (hv.first x hx)).sub
          ((hu.first x hx).mul (hv.second x hx))).congr_deriv (by ring))
        (hi.const_mul (-(lam - μ))) ((hu.derivDecay.mul hv.decay).sub (hu.decay.mul hv.derivDecay))
      simp only [Pi.sub_apply, Pi.mul_apply, integral_const_mul, hz] at this
      linear_combination -this
    have h1 : (lam - μ) ^ 2 * (∫ x in Ioi (0:ℝ), x * u x * v x) = 2 * ∫ x in Ioi (0:ℝ), u x * v x := by
      have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => by
          have h1 := hu.first x hx
          have h2 := hu.second x hx
          have g1 := hv.first x hx
          have g2 := hv.second x hx
          exact ((((h2.mul g2).const_mul 2).sub ((((hasDerivAt_id' x).mul h1).mul g1).const_mul 2)).add
            ((h1.mul g1).const_mul (lam + μ))).sub (((((hasDerivAt_id' x).mul h2).mul g1).sub
            (((hasDerivAt_id' x).mul h1).mul g2)).const_mul (lam - μ)) |>.congr_deriv
            (by simp only [Pi.mul_apply]; ring))
        ((hj.const_mul ((lam - μ) ^ 2)).sub' (hi.const_mul 2))
        (((((hu.derivDecay.mul hv.derivDecay).const_mul 2).sub ((hu.linearDecay.mul hv.decay).const_mul 2)).add
          ((hu.decay.mul hv.decay).const_mul (lam + μ))).sub (((hu.linearDerivDecay.mul hv.decay).sub
          (hu.linearDecay.mul hv.derivDecay)).const_mul (lam - μ)))
      rw [integral_sub (hj.const_mul _) (hi.const_mul 2), integral_const_mul, integral_const_mul, hz, hd] at this
      linear_combination this
    have e0 : (∫ x in Ioi (0:ℝ), u x * v x) = du 0 * v 0 / (lam - μ) :=
      (eq_div_iff hD).2 (by linear_combination h0)
    have e1 : (∫ x in Ioi (0:ℝ), x * u x * v x) = 2 * (du 0 * v 0) / (lam - μ) ^ 3 :=
      (eq_div_iff (pow_ne_zero 3 hD)).2 (by linear_combination (lam - μ) * h1 + 2 * h0)
    have key : ∀ k c T : ℝ, (∀ x > 0, |stair x - (2 * x - k)| ≤ c) →
        |2 * (2 * (du 0 * v 0) / (lam - μ) ^ 3) - k * (du 0 * v 0 / (lam - μ))| = T → |entry u v - T| ≤ c := by
      rintro k c T h rfl
      have hm : Measurable stair := by unfold stair; fun_prop
      have hr : IntegrableOn (fun x => (stair x - (2 * x - k)) * (u x * v x)) (Ioi 0) :=
        hi.bdd_mul (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi h)
      have hb := norm_integral_le_of_norm_le (f := fun x => (stair x - (2 * x - k)) * (u x * v x))
        (g := fun x => c / 2 * (u x ^ 2 + v x ^ 2)) ((hU.add hV).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          rw [norm_mul, norm_mul]
          exact (mul_le_mul (h x hx) (show |u x| * |v x| ≤ (u x ^ 2 + v x ^ 2) / 2 by
            linarith [two_mul_le_add_sq |u x| |v x|, sq_abs (u x), sq_abs (v x)])
            (by positivity) ((abs_nonneg _).trans (h x hx))).trans_eq (by ring))
      rw [integral_const_mul, integral_add hU hV, nU, nV] at hb
      have e : (fun x => stair x * u x * v x) = fun x => (stair x - (2 * x - k)) * (u x * v x)
          + (2 * (x * u x * v x) - k * (u x * v x)) := by funext x; ring
      have hg := (hj.const_mul 2).sub' (hi.const_mul k)
      rw [entry, e, integral_add hr hg, integral_sub (hj.const_mul 2) (hi.const_mul k), integral_const_mul,
        integral_const_mul, e0, e1]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [add_sub_cancel_right]; exact hb.trans_eq (by ring))
    constructor
    · refine key 0 4 _ (fun x hx => ?_) ?_
      · have := abs_le.1 (stair_bound x hx)
        rw [abs_le]; constructor <;> linarith
      · rw [zero_mul, sub_zero, abs_mul, abs_div, abs_mul, abs_pow, hW, abs_two]; ring
    · refine key 2 2 _ stair_bound ?_
      generalize lam - μ = d
      rw [show 2 * (2 * (du 0 * v 0) / d ^ 3) - 2 * (du 0 * v 0 / d)
          = du 0 * v 0 * (4 / d ^ 2 - 2) / d by ring, abs_div, abs_mul, hW]
      ring
end
