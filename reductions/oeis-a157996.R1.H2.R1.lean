import OMAReductions.R_oeis_a157996_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a157996_R1_H2_R1

open OMA.S_oeis_a157996

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧
      (∃ r : ℕ, r.Prime ∧ p₁ < r ∧ r < p₂) ∧ q = 1 + p₁ + p₂

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧
      (∃ r : ℕ, r.Prime ∧ p₁ < r ∧ r < p₂) ∧ q = 1 + p₁ + p₂

theorem main : H1 → H2 → OMA.R_oeis_a157996_R1.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_oeis_a157996_R1_H2_R1
