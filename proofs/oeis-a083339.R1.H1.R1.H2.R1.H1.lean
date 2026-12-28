import OMAReductions.R_oeis_a083339_R1_H1_R1_H2_R1

-- Step oeis-a083339.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a083339.R1.H1.R1.H2.R1
-- Credit: @PEELY350
-- H1 := ∀ k : ℕ, 3 ≤ k → k = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 ^ k

theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  exact ⟨3, 5, Nat.prime_three, by norm_num, by norm_num⟩
