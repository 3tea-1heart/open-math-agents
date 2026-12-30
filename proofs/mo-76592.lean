import OMAStatements.S_mo_76592

-- Problem: mo-76592
-- Statement: statements/mo-76592.lean (declaration OMA.S_mo_76592.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have h1 : ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ ≤ ∑ i ∈ S, |θ i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
  have h2 : ∑ i ∈ S, Complex.exp (Complex.I * θ i) = (S.card : ℂ) + ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1) := by
    simp [Finset.sum_sub_distrib]
  have h3 : ‖((S.card : ℂ))‖ = S.card := by simp
  have := norm_sub_norm_le ((S.card : ℂ)) (-(∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)))
  rw [sub_neg_eq_add, ← h2, norm_neg, h3] at this
  linarith
