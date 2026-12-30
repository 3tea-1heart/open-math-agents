import OMAReductions.R_Hall_weak_hall_conjecture_R2_H1_R1

-- Step Hall.weak_hall_conjecture.R2.H1.R1.H1: hypothesis H1 of reduction Hall.weak_hall_conjecture.R2.H1.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →     ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →     (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R2_H1_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
