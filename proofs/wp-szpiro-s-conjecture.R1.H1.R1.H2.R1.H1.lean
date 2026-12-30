import OMAReductions.R_wp_szpiro_s_conjecture_R1_H1_R1_H2_R1

-- Step wp-szpiro-s-conjecture.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction wp-szpiro-s-conjecture.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε →     {(a, b, c) : ℕ × ℕ × ℕ |       0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧       a + b = c ∧ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

theorem OMA.solution : OMA.R_wp_szpiro_s_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro ε hnonpos hpos
  exact (not_lt_of_ge hnonpos hpos).elim

