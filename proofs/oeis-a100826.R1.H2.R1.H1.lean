import OMAReductions.R_oeis_a100826_R1_H2_R1

-- Step oeis-a100826.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a100826.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ M : ℕ, ∀ n ≥ M, (1 ≤ n ∧ n.gcd (a n) = 1) → dist (((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) (6 / Real.pi^2) < ε

theorem OMA.solution : OMA.R_oeis_a100826_R1_H2_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
