import OMAStatements.S_mo_413865

-- one complex lemma: z t = z 0 * exp (c t), used for the real and the complex flow
open Complex in
lemma L {z : ℝ → ℂ} {c : ℂ} (h : ∀ t, HasDerivAt z (c * z t) t) (t : ℝ) : z t = z 0 * exp (c * t) := by
  have k s := (h s).mul ((ofRealCLM.hasDerivAt (x := s)).const_mul (-c)).cexp
  have := is_const_of_deriv_eq_zero (fun s => (k s).differentiableAt) (fun s => (k s).deriv.trans (by simp; ring)) t 0
  simpa [exp_neg, mul_inv_eq_iff_eq_mul₀] using this

open OMA.S_mo_413865 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_413865.main := by
  refine ⟨fun n f g k => ⟨?_, ?_, ?_⟩, ⟨![1], ![-2], 1, by norm_num [rDot], by norm_num [rDot]⟩, fun l m k b a h i => ?_, fun l k z z h i t => ?_⟩
  · exact neg_nonpos.2 (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · simp [rDot, Finset.sum_eq_zero_iff_of_nonneg, mul_self_nonneg]
  · simp [rDot, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    ring
  · generalize l + k * m = c at *
    have e t : a t = b * Real.exp (-c * t) := by
      have := L (z := fun t => a t) (c := -c) (fun t => by simpa using (h t).ofReal_comp) t
      rw [← i]
      exact_mod_cast this
    refine ⟨e, fun h => ?_, fun h => by simp [e, h], fun h j => ?_⟩
    · simpa [funext e] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos h))).const_mul b
    · simpa [e, abs_mul] using (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (neg_pos.2 h))).const_mul_atTop (abs_pos.2 j)
  · have := L h t
    rw [i] at this
    exact ⟨this, by simp [this, Complex.norm_exp]⟩
