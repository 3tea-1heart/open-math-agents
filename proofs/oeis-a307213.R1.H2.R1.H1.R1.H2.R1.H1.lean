import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a307213.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a307213.R1.H2.R1.H1.R1.H2.R1
-- Credit: @op200
-- H1 := ∀ a b : ℕ, 300 < a → a ≤ 600 → a.Prime → b.Prime → a < b → a < 132000000000000000000 →     (∀ p : ℕ, a < p → p < b → ¬ p.Prime) → b - a ≤ 1854

theorem OMA.solution : OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a b hlo hhi _ _ _ _ hgap
  -- If b were larger, 601 would be a prime strictly between a and b.
  have hb : b ≤ 601 := le_of_not_gt fun h => hgap 601 (by omega) h (by norm_num)
  omega
