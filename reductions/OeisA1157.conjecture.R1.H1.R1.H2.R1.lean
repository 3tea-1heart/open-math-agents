import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r.Prime → r ≠ 2 → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) → (∃ p ∈ s, u p ≠ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * u p))) ≠
      ∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * v p))

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r.Prime → r ≠ 2 → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) → (∃ p ∈ s, u p ≠ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * u p))) ≠
      ∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * v p))

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1
