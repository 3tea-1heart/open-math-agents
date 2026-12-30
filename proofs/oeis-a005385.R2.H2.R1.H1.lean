import OMAReductions.R_oeis_a005385_R2_H2_R1

-- Step oeis-a005385.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a005385.R2.H2.R1
-- Credit: @yidakra
-- H1 := ∀ p r : ℕ, p ≤ 300 → 2 ^ 128 ≤ p → IsSafePrime p → p < r → IsSafePrime r →     (∀ t : ℕ, p < t → t < r → ¬ IsSafePrime t) → r < 2 * p

theorem OMA.solution : OMA.R_oeis_a005385_R2_H2_R1.H1 := by
  intro p
  intros
  omega
