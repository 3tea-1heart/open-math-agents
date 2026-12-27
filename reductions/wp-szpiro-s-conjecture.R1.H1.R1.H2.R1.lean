import OMAReductions.R_wp_szpiro_s_conjecture_R1_H1_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_wp_szpiro_s_conjecture_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

theorem main : H1 → H2 → OMA.R_wp_szpiro_s_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_wp_szpiro_s_conjecture_R1_H1_R1_H2_R1
