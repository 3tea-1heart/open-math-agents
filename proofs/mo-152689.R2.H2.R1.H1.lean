import OMAReductions.R_mo_152689_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! With both endpoints zero, a middle term is simultaneously a
square and twice a square. Irrationality of √2 forces it to vanish. -/

private lemma squareAndDouble (a u v : ℤ) (hu : a = u^2) (hv : a = 2*v^2) : a = 0 := by
  by_cases h : v = 0
  · simp [h] at hv
    exact hv
  have vn : (v : ℝ) ≠ 0 := by exact_mod_cast h
  have e : (u : ℝ)^2 = 2 * (v : ℝ)^2 := by exact_mod_cast hu.symm.trans hv
  have eq : (Real.sqrt 2)^2 = ((u : ℝ) / v)^2 := by
    rw [Real.sq_sqrt (by norm_num), div_pow, e, mul_div_cancel_right₀ _ (pow_ne_zero _ vn)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with hp | hn
  · exact (irrational_sqrt_two.ne_rational u v hp).elim
  · exact (irrational_sqrt_two.ne_rational (-u) v (by rw [Int.cast_neg, neg_div]; exact hn)).elim

theorem OMA.solution : OMA.R_mo_152689_R2_H2_R1.H1 := by
  intro b h0 h h3
  obtain ⟨x, hx⟩ := h 1 1 (by decide) (by decide)
  obtain ⟨y, hy⟩ := h 2 1 (by decide) (by decide)
  obtain ⟨u, hu⟩ := h 0 2 (by decide) (by decide)
  obtain ⟨v, hv⟩ := h 2 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h0] at hx hy hu hv
  exact (squareAndDouble _ y v hy hv).trans (squareAndDouble _ x u hx hu).symm
