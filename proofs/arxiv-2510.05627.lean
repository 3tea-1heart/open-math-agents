import OMAStatements.S_arxiv_2510_05627

-- Both Legendre-transform claims share one product-rule step; the Lipschitz bound is the mean value inequality.
open OMA.S_arxiv_2510_05627 Matrix Real Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05627.main := by
  refine ⟨?_, ?_, fun a _ => by
      simp [traceless, frob, trace, mul_apply]
      have := sq_nonneg (a 0 0 - a 1 1)
      grind [sq_nonneg], fun g h => by
      have : (2 : ℝ) ≤ g := mod_cast h
      simp [wpGradConst, mul_div_assoc, show |2 - 2 * (g : ℝ)| / 2 = g - 1 by grind, pi_pos]
      linarith,
    fun _ _ _ b _ h _ d c => norm_image_sub_le_of_norm_deriv_le_segment'
      (d · · |>.hasDerivWithinAt) (fun t h => c t ⟨h.1, h.2.le⟩) b ⟨h, le_rfl⟩⟩ <;>
  · intro _ _ _ _ _ _ _ a b h
    have := HasDerivAt.const_mul (1/2) (.fun_sum fun i (_ : i ∈ univ) => (a i).mul (b i))
    first | apply (h.sub this).congr_deriv | apply (h.add this).congr_deriv
    simp [sum_add_distrib]; ring
