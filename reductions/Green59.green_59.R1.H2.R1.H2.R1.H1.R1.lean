import OMAReductions.R_Green59_green_59_R1_H2_R1_H2_R1

/-!
Split H1 at y = 300.
-/

namespace OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ {y j N n : ℕ}, y ≤ 300 → 2 ≤ y → y^j ≤ N → 2 ≤ n → 800*n^2 ≤ y^5 →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      ∀ q : ℕ, q ∈ a.primeFactors ∨ q ∈ b.primeFactors → q ^ j ≤ N

def H2 : Prop :=
  ∀ {y j N n : ℕ}, 300 < y → 2 ≤ y → y^j ≤ N → 2 ≤ n → 800*n^2 ≤ y^5 →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      ∀ q : ℕ, q ∈ a.primeFactors ∨ q ∈ b.primeFactors → q ^ j ≤ N

theorem main : H1 → H2 → OMA.R_Green59_green_59_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 y j N n
  by_cases h : y ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H1_R1
