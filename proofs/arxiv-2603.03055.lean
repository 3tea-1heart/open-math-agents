import OMAStatements.S_arxiv_2603_03055

-- Problem: arxiv-2603.03055
-- Statement: statements/arxiv-2603.03055.lean (declaration OMA.S_arxiv_2603_03055.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2603_03055 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  intro p hp h5
  have hd : (legendreHW p).natDegree = (p - 1) / 2 := by
    apply le_antisymm
    · unfold legendreHW
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j hj
      exact (Polynomial.natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hj)
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [legendreHW, Polynomial.coeff_monomial]
  have hq : (parameter p).natDegree = 3 := by
    unfold parameter
    have : (X + X^3 : Polynomial (ZMod p)) = X^3 + X := add_comm _ _
    rw [this]
    compute_degree!
  have hc : ((legendreHW p).comp (parameter p)).natDegree = (p - 1) / 2 * 3 := by
    rw [Polynomial.natDegree_comp, hd, hq]
  have ht : (truncatedPeriod p).natDegree ≤ p - 1 := by
    unfold truncatedPeriod
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans (by simp at hj; omega)
  have hp2 := hp.out.eq_one_or_self_of_dvd 2
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have hlt : p - 1 < (p - 1) / 2 * 3 := by omega
  constructor
  · intro h
    have := congrArg Polynomial.natDegree h
    omega
  · intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_neg] at this
    omega
