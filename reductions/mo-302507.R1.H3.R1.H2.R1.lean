import OMAReductions.R_mo_302507_R1_H3_R1

/-!
Split H2 by m ≤ 500000 vs 500000 < m.
-/

namespace OMA.R_mo_302507_R1_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 500000 → 393216 ≤ m → Squarefree m → m%8 = 7 →
    (∃ p ∈ m.primeFactors, p%3 = 2) → 3 ∣ m →
    (∀ q ∈ m.primeFactors, q ≠ 3 → ∃ t : ℕ, q ∣ t^2+22) →
    ∃ x y z w : ℕ, m = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (x^4 + 1680*y^3*z)

def H2 : Prop :=
  ∀ (m : ℕ), 500000 < m → 393216 ≤ m → Squarefree m → m%8 = 7 →
    (∃ p ∈ m.primeFactors, p%3 = 2) → 3 ∣ m →
    (∀ q ∈ m.primeFactors, q ≠ 3 → ∃ t : ℕ, q ∣ t^2+22) →
    ∃ x y z w : ℕ, m = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (x^4 + 1680*y^3*z)

theorem main : H1 → H2 → OMA.R_mo_302507_R1_H3_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 500000
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_302507_R1_H3_R1_H2_R1
