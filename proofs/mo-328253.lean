import OMAStatements.S_mo_328253
open OMA.S_mo_328253 Real

-- Laplacian of a radial function f(c + x^2 + y^2) with f' = k r^m; every potential in the statement has this form.
theorem L {G : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {k m c x y : ℝ} (h : 0 < c + x ^ 2 + y ^ 2)
    (e : ∀ a b, 0 < c + a ^ 2 + b ^ 2 → G a b = f (c + a ^ 2 + b ^ 2))
    (p : ∀ r > 0, HasDerivAt f (k * r ^ m) r) :
    lap2 G x y = 4 * k * ((c + x ^ 2 + y ^ 2) ^ m + (x ^ 2 + y ^ 2) * m * (c + x ^ 2 + y ^ 2) ^ (m - 1)) := by
  have D {g : ℝ → ℝ} {c x} (h : 0 < c + x ^ 2) (e : ∀ a, 0 < c + a ^ 2 → g a = f (c + a ^ 2)) :
      deriv (deriv g) x = 2 * k * ((c + x ^ 2) ^ m + 2 * x ^ 2 * m * (c + x ^ 2) ^ (m - 1)) := by
    have d s : HasDerivAt (fun s => c + s ^ 2) (2 * s) s := by simpa using (hasDerivAt_pow 2 s).const_add c
    rw [Filter.EventuallyEq.deriv_eq ((continuousAt_const.eventually_lt (d x).continuousAt h).eventually_nhds.mono fun s u => (((p _ u.self_of_nhds).comp s (d s)).congr_of_eventuallyEq (u.mono e)).deriv)]
    exact ((((d x).rpow_const (p := m) (.inl h.ne')).const_mul k).mul ((hasDerivAt_id' x).const_mul 2)).deriv.trans (by ring)
  have := add_right_comm c (y ^ 2)
  rw [lap2, D h (e x), D (c := c + y ^ 2) (by rwa [this]) fun a => by simpa [this] using e a y, this]
  ring

theorem M {G : ℝ → ℝ → ℝ} {c x y : ℝ} (n b : ℝ) (h : 0 < c + x ^ 2 + y ^ 2)
    (e : ∀ x y, 0 < c + x ^ 2 + y ^ 2 → G x y = n * log (c + x ^ 2 + y ^ 2) + b) :
    lap2 G x y = 4 * n * c / (c + x ^ 2 + y ^ 2) ^ 2 := by
  rw [L (f := (n * log · + b)) (m := -1) h e fun r h => by simpa [rpow_neg_one] using ((hasDerivAt_log h.ne').const_mul n).add_const b, rpow_sub_one h.ne', rpow_neg_one]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_328253.main := by
  refine ⟨fun x y h => ?_, fun a x y p h => ?_, fun x y => ?_, fun m O S d t p h => ?_⟩
  · simpa using M (c := 0) 1 0 (by simpa using lt_of_le_of_ne (by positivity) h.symm) fun a b _ => by simp
  · have g x y (h : 0 < x ^ 2 + y ^ 2) : lap2 (conePot a) x y / 4 = (x ^ 2 + y ^ 2) ^ (a - 1) / 4 := by
      rw [L (c := 0) (f := (· ^ a / (4 * a ^ 2))) (k := 1 / (4 * a)) (by simpa) (by simp [conePot]) fun r h => ((hasDerivAt_rpow_const (.inl h.ne')).div_const _).congr_deriv (by field_simp), zero_add, rpow_sub_one h.ne' (a - 1)]
      field_simp
      ring
    use g x y h
    simpa using M (c := 0) (a - 1) (-log 4) (by simpa) fun a b h => by
      simp at *
      rw [g _ _ h, log_div (by positivity) (by simp), log_rpow h, sub_eq_add_neg]
  · have g x y : lap2 fsPot x y / 4 = 1 / (1 + x ^ 2 + y ^ 2) ^ 2 := by
      rw [M (c := 1) 1 0 (by positivity) (by simp [fsPot])]
      ring
    simp only [g]
    rw [M (c := 1) (-2) 0 (by positivity) (by simp)]
    exact ⟨trivial, by ring, by positivity⟩
  have : 0 < ∑ i, exp (-S t i) := Finset.sum_pos (fun i _ => exp_pos _) ⟨⟨0, p⟩, Finset.mem_univ _⟩
  refine ((HasDerivAt.fun_sum fun i _ => (h i).neg.exp.const_mul (O i)).div (.fun_sum fun i _ => (h i).neg.exp) this.ne').congr_deriv ?_
  simp [boltzExp, mul_comm]
  field_simp
  ring
