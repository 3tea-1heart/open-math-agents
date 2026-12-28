import OMAStatements.S_mo_245487

-- One HasDerivAt lemma for 2 arcosh f and its derivative; the summands' first derivatives are differentiable because their
-- second derivatives are positive, hence nonzero.

open OMA.S_mo_245487 Real Filter
theorem P {f v t} (h : HasDerivAt f v t) (g : 1 < f t) : HasDerivAt (hypLen f) (2 * ((√(f t ^ 2 - 1))⁻¹ * v)) t := ((hasDerivAt_arcosh g).comp t h).const_mul 2
theorem P2 {f t} (h : ContDiffAt ℝ 2 f t) (g : 1 < f t) : deriv (deriv (hypLen f)) t = 2 * (deriv (deriv f) t * (f t ^ 2 - 1) - f t * deriv f t ^ 2) / (f t ^ 2 - 1) ^ ((3 : ℝ) / 2) := by
  have d := (h.differentiableAt two_ne_zero).hasDerivAt
  have e := ((h.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have p : 0 < f t ^ 2 - 1 := by nlinarith
  have q := sqrt_pos.2 p
  have : deriv (hypLen f) =ᶠ[nhds t] fun x => 2 * ((√(f x ^ 2 - 1))⁻¹ * deriv f x) := by
    filter_upwards [h.eventually (by simp), d.continuousAt.eventually_const_lt g] with x a b
    exact (P (a.differentiableAt two_ne_zero).hasDerivAt b).deriv
  refine (this.deriv_eq.trans (((((d.pow 2).sub_const 1).sqrt p.ne').inv q.ne').mul e |>.const_mul 2).deriv).trans ?_
  rw [rpow_div_two_eq_sqrt _ p.le, rpow_ofNat]
  have := sq_sqrt p.le
  simp only [Pi.pow_apply, Pi.inv_apply]
  field_simp
  rw [this]
  ring
theorem P3 (A s t) : HasDerivAt (eqTrace A s) (A * sinh (t - s)) t := by
  unfold eqTrace
  simpa using ((hasDerivAt_id t).sub_const s).cosh.const_mul A
theorem P4 {A} (h : 1 < A) s t : A ≤ eqTrace A s t := le_mul_of_one_le_right (by linarith) (one_le_cosh _)
theorem P5 {A} (h : 1 < A) s t : deriv (deriv (hypLen (eqTrace A s))) t = 2 * (A ^ 2 - 1) * eqTrace A s t / (eqTrace A s t ^ 2 - 1) ^ ((3 : ℝ) / 2) := by
  rw [P2 (by unfold eqTrace; fun_prop) (h.trans_le (P4 h s t)), funext fun t => (P3 A s t).deriv, (((hasDerivAt_id' t).sub_const s).sinh.const_mul A).deriv]
  congr 1
  simp [eqTrace]
  linear_combination 2 * A ^ 3 * cosh (t - s) * cosh_sq (t - s)
theorem P6 {A} (h : 1 < A) s t : 0 < deriv (deriv (hypLen (eqTrace A s))) t := by
  have := P4 h s t
  rw [P5 h]
  have : 0 < A ^ 2 - 1 := by nlinarith
  have : 0 < eqTrace A s t ^ 2 - 1 := by nlinarith
  have : 0 < eqTrace A s t := by linarith
  positivity
theorem OMA.solution : type_of% @OMA.S_mo_245487.main := by
  refine ⟨fun f t h g => ⟨?_, P2 h g, fun i => ?_⟩, fun A s t h => ?_, fun m A s t k h => ?_⟩
  · rw [(P (h.differentiableAt two_ne_zero).hasDerivAt g).deriv]
    ring
  · rw [P2 h g]
    have : 0 < f t ^ 2 - 1 := by nlinarith
    positivity
  · have a := P4 h s t
    have b : eqTrace A s s = A := by simp [eqTrace]
    refine ⟨h.trans_le a, P5 h s t, P6 h s t, ?_, fun e => ?_, fun e => e ▸ rfl⟩
    · rw [hypLen, hypLen, b]
      gcongr
      exact (arcosh_le_arcosh (by linarith) (by linarith)).2 a
    · rw [hypLen, hypLen, b] at e
      have := arcosh_injOn (h.le.trans a) h.le (mul_left_cancel₀ two_ne_zero e)
      by_contra c
      nlinarith [one_lt_cosh.2 (sub_ne_zero.2 c), this.symm.trans (eqTrace.eq_1 ..)]
  · have : deriv (fun x => ∑ i, hypLen (eqTrace (A i) (s i)) x) = _ := funext fun x => deriv_fun_sum fun i _ => (P (P3 _ (s i) x) ((h i).trans_le (P4 (h i) _ _))).differentiableAt
    rw [this, deriv_fun_sum fun i _ => differentiableAt_of_deriv_ne_zero (P6 (h i) _ _).ne']
    exact Finset.sum_pos (fun i _ => P6 (h i) _ _) ⟨⟨0, k⟩, by simp⟩
