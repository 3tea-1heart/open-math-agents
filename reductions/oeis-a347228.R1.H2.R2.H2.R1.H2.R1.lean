import OMAReductions.R_oeis_a347228_R1_H2_R2_H2_R1

/-!
Split H2 by a 0 = 0 vs a 0 ≠ 0.
-/

namespace OMA.R_oeis_a347228_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a347228

def H1 : Prop :=
  ∀ (a : ℕ → ℤ), a 0 = 0 → IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Odd n →
    (¬ ∃ r : ℕ, Squarefree r ∧ n = r ^ 2) →
    4 ≤ n.primeFactors.card → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

def H2 : Prop :=
  ∀ (a : ℕ → ℤ), a 0 ≠ 0 → IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Odd n →
    (¬ ∃ r : ℕ, Squarefree r ∧ n = r ^ 2) →
    4 ≤ n.primeFactors.card → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 = 0
  · exact h1 a h
  · exact h2 a (h)

end OMA.R_oeis_a347228_R1_H2_R2_H2_R1_H2_R1
