import OMAReductions.R_oeis_a064097_R2

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a064097_R2_H1_R1

open Real

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
    ∀ p : ℕ, p.Prime → (∀ m : ℕ, 1 < m → m < p → (a m : ℝ) < 5 / 2 * log m) →
      (a p : ℝ) < 5 / 2 * log p

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
    ∀ p : ℕ, p.Prime → (∀ m : ℕ, 1 < m → m < p → (a m : ℝ) < 5 / 2 * log m) →
      (a p : ℝ) < 5 / 2 * log p

theorem main : H1 → H2 → OMA.R_oeis_a064097_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064097_R2_H1_R1
