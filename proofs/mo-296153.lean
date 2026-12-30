import OMAStatements.S_mo_296153
import Mathlib

/-! Same steps as the previous proof (circle of visible ratios, angle, one tangent per side, a numerical triangle), with new arguments for the first three.
`T` is the tangent from the origin to a circle with centre `(A, B)`, radius `r` and tangent length `t`. With `m = r² + t²`, minimality is an exact identity:
`2rm` times the gap is the sum of the squares of the coordinates of `m • ((X, Y) - contact point)`. The angle formula is `arccos` on both sides, through
`arctan_eq_arcsin`, and the weak angle comes from `min (π/2 - x) (π/2 - y) = π/2 - max x y`. -/

open OMA.S_mo_296153 Real
open Complex (normSq normSq_apply normSq_pos)

theorem T {A B r t : ℝ} (a : 0 < A) (R : 0 < r) (t0 : 0 < t) (s : 0 < r ^ 2 - B ^ 2) (h : A ^ 2 + B ^ 2 = r ^ 2 + t ^ 2) :
    IsLeast {c | ∃ X Y : ℝ, (X - A) ^ 2 + (Y - B) ^ 2 = r ^ 2 ∧ 0 < Y ∧ c = X / Y} ((r * t - A * B) / (r ^ 2 - B ^ 2)) := by
  have y : 0 < A * r + B * t := by
    by_contra
    nlinarith [mul_pos a R, mul_pos s (by positivity : 0 < A ^ 2 + B ^ 2)]
  rw [show (r * t - A * B) / (r ^ 2 - B ^ 2) = (A * t - B * r) / (A * r + B * t) by
    rw [div_eq_div_iff s.ne' y.ne']
    linear_combination -(B * r) * h]
  refine ⟨⟨t * (A * t - B * r) / (r ^ 2 + t ^ 2), t * (A * r + B * t) / (r ^ 2 + t ^ 2), by field_simp; linear_combination r ^ 2 * (r ^ 2 + t ^ 2) * h, by positivity, by field_simp⟩, ?_⟩
  · rintro _ ⟨X, Y, f, g, rfl⟩
    rw [div_le_div_iff₀ y g]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * r * (r ^ 2 + t ^ 2))
    linear_combination sq_nonneg ((r ^ 2 + t ^ 2) * X - t * (A * t - B * r)) + sq_nonneg ((r ^ 2 + t ^ 2) * Y - t * (A * r + B * t)) + (r ^ 2 + t ^ 2) ^ 2 * f - (r ^ 2 + t ^ 2) * r ^ 2 * h

theorem OMA.solution : type_of% @OMA.S_mo_296153.main := by
  refine ⟨fun p q hp hq n ↦ ?_, by norm_num, by norm_num [corner, normSq_apply], by norm_num, ?_⟩
  · have S := sub_pos.2 hq
    have H := sub_pos.2 hp
    have d : 0 < radiusSq p q := normSq_pos.2 (sub_ne_zero.2 n)
    set k := 1 - normSq q with K
    set l := 1 - normSq p with L
    set C := center p q with c
    set D := radiusSq p q with e
    have V w : visible p q w ↔ normSq (w - C) = D := by
      have I : normSq (w - k) - normSq (w * q - k * p) = k * (normSq (w - C) - D) := by
        simp [center, radiusSq, normSq_apply, *]; ring
      refine ⟨fun ⟨z, y, e⟩ ↦ ?_, fun e ↦ ?_⟩
      · have := congrArg normSq (show (w - k) * z = w * q - k * p by linear_combination e)
        grind [map_mul]
      · have y : w - k ≠ 0 := by grind [Complex.normSq_eq_zero, Complex.ofReal_ne_zero.2 S.ne']
        exact ⟨(w * q - k * p) / (w - k), by simp; grind [Complex.normSq_eq_zero], by grind⟩
    refine ⟨V, fun z w hz hw i ↦ ?_, ?_⟩
    · have y : q - z ≠ 0 := by grind
      rw [← InnerProductGeometry.angle_smul_left_of_pos _ _ S, Complex.real_smul, show k * (p - z) = w * (q - z) by linear_combination hw]
      nth_rw 2 [← one_mul (q - z)]
      rw [Complex.angle_mul_right y, arctan_eq_arcsin]
      refine congrArg arccos ?_
      rw [show 1 + (w.re / |w.im|) ^ 2 = (‖w‖ / |w.im|) ^ 2 by field_simp; grind [Complex.sq_norm_sub_sq_re]]
      simp [field]
    have ⟨v, b, h⟩ : C.re * 2 = l + k + D ∧ D - C.im ^ 2 = D * k + ((p.re - q.re) * q.re + (p.im - q.im) * q.im) ^ 2 ∧ C.re ^ 2 + C.im ^ 2 = D + l * k := by
      simp [center, radiusSq, normSq_apply, *]; grind
    have b : 0 < D - C.im ^ 2 := by rw [b]; positivity
    have W {x : ℝ} (h : 0 < x) : ∃ r, 0 < r ∧ r ^ 2 = x := ⟨√x, sqrt_pos.2 h, sq_sqrt h.le⟩
    have a : 0 < C.re := by linarith
    have ⟨t, o, j⟩ := W (mul_pos H S)
    rw [← j] at h
    simp only [sideCots, weakAngle, weakTan, edgeCot, V, normSq_apply, ← sq, Complex.sub_re, Complex.sub_im, ← c, ← e]
    clear_value D C
    obtain ⟨r, R, rfl⟩ := W d
    have q : √(r ^ 2 * (C.re ^ 2 + C.im ^ 2 - r ^ 2)) = r * t := by
      rw [h, add_sub_cancel_left, ← mul_pow, sqrt_sq (by positivity)]
    simp only [neg_sq, q]
    refine ⟨fun s hs ↦ ?_, by positivity, ?_⟩
    · have u : (s * C.im) ^ 2 = C.im ^ 2 := by grind
      have ⟨⟨X, Y, f, g, e⟩, l⟩ := T (B := s * C.im) a R o (by rwa [u]) (by rwa [u])
      rw [u] at e l ⊢
      rw [q]
      have v : s * (s * Y) = Y := by grind
      exact ⟨⟨⟨X, s * Y⟩, by grind, by simpa [v], by simpa [v]⟩, fun _ ⟨w, v, i, j⟩ ↦ l ⟨w.re, s * w.im, by grind, i, j⟩⟩
    · rw [min_sub_sub_left, ← arctan_strictMono.monotone.map_max, max_div_div_right b.le, ← inv_div, arctan_inv_of_pos (by positivity)]
      simp [abs, mul_max_of_nonneg, a.le, ← max_add_add_left, max_comm, sub_eq_add_neg]
  · have ⟨x, y, z⟩ : 0.27 < √(165 / 2048) ∧ 0.19 < √(77 / 2048) ∧ √(105 / 1024) < 0.325 := by
      rw [lt_sqrt, lt_sqrt, sqrt_lt'] <;> norm_num
    refine ((add_lt_add (arctan_strictMono (b := 3 / 8) ?_) (arctan_strictMono (b := 0.3) ?_)).trans_eq (arctan_add (by norm_num))).trans (arctan_strictMono ?_) <;>
    norm_num [weakTan, center, corner, radiusSq, normSq_apply, Complex.conj_ofNat] at * <;>
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;>
    linarith
