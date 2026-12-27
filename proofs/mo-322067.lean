import OMAStatements.S_mo_322067

-- The converse uses z = a/2 + i sqrt(w - a^2/4) and its conjugate, so that everything reduces to normSq z = w.
theorem OMA.solution : type_of% @OMA.S_mo_322067.main := by
  refine ⟨?q, fun w a _ _ => ?_, fun w a i h ⟨α, β, r, s, t, u⟩ => (?q w a i α β r s t u).1.not_gt h,
    fun p a => ?_, by norm_num⟩
  · intro w a i α β h _ j k
    have h : |a| ≤ 2 * √w := by simpa [h, j, k, two_mul] using norm_add_le α β
    exact ⟨by nlinarith [Real.sq_sqrt i.le, abs_le.1 h], h⟩
  · let z : ℂ := ⟨a / 2, √(w - a ^ 2 / 4)⟩
    have h : Complex.normSq z = w := by
      rw [Complex.normSq_mk, Real.mul_self_sqrt (by linarith)]
      ring
    exact ⟨z, star z, by simp [Complex.ext_iff, z], by simp [Complex.mul_conj, h],
      by simp [Complex.norm_def, h]⟩
  · rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * (p : ℝ) ^ 5 * √p), ← sq_le_sq, mul_pow,
      Real.sq_sqrt p.cast_nonneg]
    ring_nf
