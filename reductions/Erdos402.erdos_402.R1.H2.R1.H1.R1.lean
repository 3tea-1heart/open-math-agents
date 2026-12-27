import OMAReductions.R_Erdos402_erdos_402_R1_H2_R1

/-!
Split H1 at A.card = 10.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ), A.card ≤ 10 → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, (a.gcd a : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ), 10 < A.card → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, (a.gcd a : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H2_R1.H1 := by
  intro h1 h2 A
  by_cases h : A.card ≤ 10
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_Erdos402_erdos_402_R1_H2_R1_H1_R1
