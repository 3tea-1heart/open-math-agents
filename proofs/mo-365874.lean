import OMAStatements.S_mo_365874
import Mathlib

open OMA.S_mo_365874 in

theorem OMA.solution : type_of% @OMA.S_mo_365874.main := by
  have hpos : ∀ t x : ℝ, 0 < t → 0 < heatK1 t x := fun t x ht => by
    unfold heatK1; positivity
  refine ⟨fun t x ht => ⟨hpos t x ht, by simp [heatK1], ?_⟩, fun t x y ht => ?_⟩
  · -- (1) 1D heat equation d_t K = d_x^2 K
    have h4pt : 0 < 4 * Real.pi * t := by positivity
    have hdx : ∀ s : ℝ, HasDerivAt (heatK1 t) (-(s / (2 * t)) * heatK1 t s) s := fun s => by
      refine (((hasDerivAt_pow 2 s).fun_neg.div_const (4 * t)).exp.const_mul _).congr_deriv ?_
      unfold heatK1
      field_simp
      ring
    have hdt := (((hasDerivAt_id' t).const_mul (4 * Real.pi)).rpow_const (p := -(1 / 2 : ℝ))
      (.inl h4pt.ne')).fun_mul ((hasDerivAt_const t (-(x ^ 2))).fun_div
      ((hasDerivAt_id' t).const_mul 4) (by positivity)).exp
    rw [funext fun s => (hdx s).deriv,
      (((hasDerivAt_id' x).div_const (2 * t)).fun_neg.fun_mul (hdx x)).deriv]
    refine hdt.deriv.trans ?_
    unfold heatK1
    rw [Real.rpow_sub h4pt, Real.rpow_one]
    field_simp
    ring
  · -- (2) Dirichlet half-line heat kernel properties
    have hfac : dirichletHK t x y = heatK1 t (x - y) * (1 - Real.exp (-(x * y) / t)) := by
      unfold dirichletHK heatK1
      rw [mul_one_sub]
      simp only [mul_assoc, ← Real.exp_add]
      ring_nf
    refine ⟨by simp [dirichletHK, heatK1], by simp [dirichletHK, heatK1],
      by unfold dirichletHK heatK1; ring_nf, by ring, hfac, fun hx hy => ?_⟩
    rw [hfac]
    exact mul_pos (hpos _ _ ht) (sub_pos.2 (Real.exp_lt_one_iff.2
      (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hx hy)) ht)))
