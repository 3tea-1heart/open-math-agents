import OMAReductions.R_OeisA135508_conjecture_R2_H2_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA135508_conjecture_R2_H2_R2_H1_R1

open OeisA135508
open OMA.R_OeisA135508_conjecture_R2 (divides_later target_of_noncoprime x_succ_mul_a)

def H1 : Prop :=
  ∀ (m b : ℕ), m ≤ 300 → 3 < m → b.Coprime m →
    ∃ s : ℕ, s.Prime ∧ s ≡ b [MOD m] ∧
      (s : ℝ) ≤ ((m.totient : ℝ) * Real.log m) ^ 2

def H2 : Prop :=
  ∀ (m b : ℕ), 300 < m → 3 < m → b.Coprime m →
    ∃ s : ℕ, s.Prime ∧ s ≡ b [MOD m] ∧
      (s : ℝ) ≤ ((m.totient : ℝ) * Real.log m) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2_H2_R2.H1 := by
  intro h1 h2 m b
  by_cases h : m ≤ 300
  · exact h1 m b h
  · exact h2 m b (Nat.lt_of_not_ge h)

end OMA.R_OeisA135508_conjecture_R2_H2_R2_H1_R1
