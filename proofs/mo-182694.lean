import OMAStatements.S_mo_182694

-- N: positivity of the squared norm; F: energy along the flow; D, L: calculus of exponentials; W: the width bound.
open OMA.S_mo_182694 Filter Real
theorem OMA.solution : type_of% @OMA.S_mo_182694.main := by
  have N {d} (v : Fin d → ℝ) : 0 ≤ nsq d v ∧ (v ≠ 0 → 0 < nsq d v) :=
    ⟨by unfold nsq; positivity, fun h ↦ Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) (by simpa [Function.ne_iff, sq_pos_iff] using h)⟩
  have F k m a t x y : morseF k m a (negGradFlow k m t x y).1 (negGradFlow k m t x y).2 = exp (-4 * t) * nsq m y + a - exp (4 * t) * nsq k x := by
    simp [morseF, negGradFlow, nsq, mul_pow, Finset.mul_sum, ← exp_nat_mul]
    ring_nf
  have D (b c t : ℝ) : HasDerivAt (fun s ↦ exp (b * s) * c) (b * (exp (b * t) * c)) t := by
    simpa [mul_comm, mul_left_comm] using ((hasDerivAt_id t).const_mul b).exp.mul_const c
  have L e : Tendsto (fun T ↦ e / (exp (4 * T) - exp (-4 * T))) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono' _ ?_ tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with T h
    have := add_one_le_exp (4 * T)
    have : exp (-4 * T) ≤ 1 := by simpa
    linarith [id_eq T]
  have W {k m a ε c T x y} (_ : a < c) (_ : 0 < T) (h : salamonNbr k m a ε c T x y) : (exp (4 * T) - exp (-4 * T)) * nsq k x ≤ ε + exp (-4 * T) * (c - a) ∧ nsq k x ≤ (ε + c - a) / (exp (4 * T) - exp (-4 * T)) := by
    simp only [salamonNbr, F] at h
    rw [morseF] at h
    have := exp_pos (-4 * T)
    have : exp (-4 * T) < 1 := by simpa
    have : 1 < exp (4 * T) := by simpa
    rw [le_div_iff₀ (by linarith)]
    constructor <;> nlinarith
  refine ⟨fun k m a t x y ↦ ⟨fun i ↦ D .., fun i ↦ D .., ?_, fun h ↦ ?_⟩, fun k m a ε c T y h _ _ g ↦ ?_, fun _ _ _ _ _ _ _ _ _ ↦ W, fun _ _ _ _ _ ↦ L _, fun k m a ε c x y e g h ↦ ?_⟩
  · simp only [F]
    exact (((D (-4) _ t).add_const a).sub (D 4 _ t)).congr_deriv (by ring)
  · have ⟨p, r⟩ := N x
    have ⟨q, s⟩ := N y
    rw [neg_mul, neg_lt_zero]
    rcases h with h | h <;> [have := r h; have := s h] <;> positivity
  · simp only [salamonNbr, F]
    rw [morseF, show nsq k 0 = 0 by simp [nsq]]
    have := mul_nonneg (exp_pos (-4 * T)).le (N y).1
    constructor <;> linarith
  · have : x = 0 := by
      by_contra r
      exact ((N x).2 r).not_ge (ge_of_tendsto (L _) (by filter_upwards [eventually_gt_atTop 0] with T l using (W g l (h T l)).2))
    have := (h 1 one_pos).2
    simp_all [morseF, nsq]
    linarith
