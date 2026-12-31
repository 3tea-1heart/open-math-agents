import OMAStatements.S_mo_147322
import Mathlib

/-! A ball seen from a point close to its boundary. Let `K` be the ball of center `(0, 0, 100)` and radius `√10121`. A plane through
the origin with unit normal `(a, 0, b)` cuts its boundary in a circle of radius `r`, `r ^ 2 = 10121 - 10000 b ^ 2`. Its length lies
between `2 r` (project to the second coordinate, a 1-Lipschitz map) and `2 π r` (parametrize by the angle, an `r`-Lipschitz map);
this is theorem `P`, and no exact length is needed. For `(±3 / 5, 0, 4 / 5)` we get `r = 61`, so the points `120 (±3 / 5, 0, 4 / 5)`
belong to the radial body. For `(0, 0, 1)` we get `r = 11`, and their midpoint `(0, 0, 96)` does not belong to it, because
`96 > 8 * 11 ≥ 2 π * 11`. The previous proof used boxes and the exact perimeter of three rectangular sections. -/

open MeasureTheory Measure Metric Real ENNReal OMA.S_mo_147322

abbrev K := closedBall (!₂[0, 0, 100] : E) √10121

abbrev T (a b : ℝ) : Set E := {p | p 0 ^ 2 + p 1 ^ 2 + (p 2 - 100) ^ 2 = 10121 ∧ a * p 0 + b * p 2 = 0}

theorem P {a b N r : ℝ} (hN : 0 < N) (e : a ^ 2 + b ^ 2 = 1) (h : r ^ 2 + 10000 * b ^ 2 = 10121) (h0 : 0 < r) :
    2 * r ≤ perimeter K !₂[N * a, 0, N * b] ∧ perimeter K !₂[N * a, 0, N * b] ≤ 2 * π * r := by
  have U : μH[1] (T a b) ≤ .ofReal (2 * π * r) := by
    let g t : E := !₂[-b * (100 * a + r * cos t), r * sin t, a * (100 * a + r * cos t)]
    have L : LipschitzWith r.toNNReal g := .of_dist_le_mul fun t u => by
      rw [EuclideanSpace.dist_eq, coe_toNNReal _ h0.le]
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := one_sub_sq_div_two_le_cos (x := t - u)
      rw [cos_sub] at this
      simp [Fin.sum_univ_three, dist_eq, g, mul_pow]
      linear_combination (r ^ 2 * (cos t - cos u) ^ 2) * e + r ^ 2 * sin_sq_add_cos_sq t + r ^ 2 * sin_sq_add_cos_sq u + 2 * r ^ 2 * this
    calc _ ≤ μH[1] (g '' Set.Icc (-π) π) := measure_mono <| by
          rintro p ⟨q, k⟩
          have x : p 0 = -b * (-b * p 0 + a * p 2) := by linear_combination a * k - p 0 * e
          have y : p 2 = a * (-b * p 0 + a * p 2) := by linear_combination b * k - p 2 * e
          generalize -b * p 0 + a * p 2 = u at *
          rw [x, y] at q
          let c : ℂ := ⟨u - 100 * a, p 1⟩
          have n : ‖c‖ = r := by
            rw [Complex.norm_def, Complex.normSq_mk, ← sqrt_sq h0.le]
            congr 1
            linear_combination q + (10000 - u ^ 2) * e - h
          have z := c.norm_mul_cos_arg
          have w := c.norm_mul_sin_arg
          rw [n] at z w
          refine ⟨_, ⟨c.neg_pi_lt_arg.le, c.arg_le_pi⟩, ?_⟩
          ext i
          fin_cases i <;> simp [g, z, w, x, y, c]
      _ ≤ _ := L.hausdorffMeasure_image_le zero_le_one _
      _ = _ := by
        simp [hausdorffMeasure_real]
        rw [← ENNReal.ofReal, ← ofReal_mul h0.le]
        ring_nf
  have V : .ofReal (2 * r) ≤ μH[1] (T a b) := by
    calc _ = μH[1] (Set.Icc (-r) r) := by simp [hausdorffMeasure_real, two_mul]
      _ ≤ μH[1] ((fun p : E => p 1) '' T a b) := measure_mono fun t i => by
        obtain ⟨w, k⟩ : ∃ w, w ^ 2 = r ^ 2 - t ^ 2 := ⟨_, sq_sqrt (by nlinarith [i.1, i.2])⟩
        refine ⟨!₂[-b * (100 * a + w), t, a * (100 * a + w)], ?_, rfl⟩
        simp
        exact ⟨by linear_combination ((100 * a + w) ^ 2 - 10000) * e + k + h, by ring⟩
      _ ≤ _ := by simpa using ((LipschitzWith.eval (α := fun _ : Fin 3 => ℝ) 1).comp (PiLp.lipschitzWith_ofLp 2 _)).hausdorffMeasure_image_le zero_le_one _
  rw [perimeter, show frontier K ∩ _ = T a b by
    ext p
    rw [K, frontier_closedBall _ (by positivity)]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, PiLp.inner_apply, mul_left_comm _ N, ← mul_add, mul_comm (p _), hN.ne']
    exact fun _ => sqrt_inj (by positivity) (by norm_num)]
  exact ⟨(ofReal_le_iff_le_toReal (U.trans_lt ofReal_lt_top).ne).1 V, toReal_le_of_le_ofReal (by positivity) U⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_147322.main) := by
  intro h
  have h := h K (isCompact_closedBall _ _) (convex_closedBall _ _) (by
    rw [interior_closedBall _ (by positivity)]
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    exact lt_sqrt_of_sq_lt (by norm_num))
  have A (a : ℝ) (i : a ^ 2 + (4 / 5) ^ 2 = 1) : (!₂[120 * a, 0, 120 * (4 / 5)] : E) ∈ radialBody K := .inr <| (P (r := 61) (by norm_num) i (by norm_num) (by norm_num)).1.trans' <| by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, sqrt_le_iff]
    nlinarith
  have := h (A (3 / 5) (by norm_num)) (A (-3 / 5) (by norm_num)) one_half_pos.le one_half_pos.le (by norm_num)
  rw [show _ • _ + _ = (!₂[96 * 0, 0, 96 * 1] : E) by ext i; fin_cases i <;> norm_num] at this
  obtain k | k := this
  · simpa using congr($k 2)
  · have := k.trans (P (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] at this
    linarith [pi_le_four]
