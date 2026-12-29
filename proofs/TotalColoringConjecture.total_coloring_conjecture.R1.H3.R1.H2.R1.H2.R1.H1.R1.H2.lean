import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0b43ff788e40d965079fb40d6bb2073f032327f/reductions/TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn _ G _ hdeg
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hz : n % 2 = 0 := by
    have e := congrArg (fun x : ℕ => x % 2) h
    change (n * 7) % 2 = (2 * G.edgeFinset.card) % 2 at e
    rw [Nat.mul_mod, Nat.mul_mod 2 G.edgeFinset.card] at e
    simpa using e
  exact (hn hz).elim
