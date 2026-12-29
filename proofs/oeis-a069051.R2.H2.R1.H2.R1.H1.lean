import OMAReductions.R_oeis_a069051_R2_H2_R1_H2_R1

-- Step oeis-a069051.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a069051.R2.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ p n : ℕ, 300 < p → p ≤ 600 → 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →     1 < n → ¬ n.Prime → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1

theorem OMA.solution : OMA.R_oeis_a069051_R2_H2_R1_H2_R1.H1 := by
  intro p n _ h2 h3
  exact absurd h3 (by omega)

