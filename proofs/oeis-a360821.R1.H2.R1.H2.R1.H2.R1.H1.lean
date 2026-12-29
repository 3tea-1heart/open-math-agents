import OMAReductions.R_oeis_a360821_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a360821.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a360821.R1.H2.R1.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ a b : ℕ, 300 < a → a ≤ 600 → 887 ≤ a → a < b →     Nat.Prime (a ^ 2 + 1) → Nat.Prime (b ^ 2 + 1) →     (∀ j : ℕ, a < j → j < b → ¬ Nat.Prime (j ^ 2 + 1)) →     b ^ 2 + 1 < 2 * (a + 1) ^ 2

theorem OMA.solution : OMA.R_oeis_a360821_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b _ hle hge
  omega

