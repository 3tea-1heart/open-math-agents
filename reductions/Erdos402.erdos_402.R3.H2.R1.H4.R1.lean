import OMAReductions.R_Erdos402_erdos_402_R3_H2_R1

/-!
Split H4 by 1 ∈ A vs 1 ∉ A.
-/

namespace OMA.R_Erdos402_erdos_402_R3_H2_R1_H4_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ), 1 ∈ A → 0 ∉ A → A.gcd id = 1 →
    7001 ≤ A.card → ¬ A.card.Prime → ¬ (A.card - 1).Prime →
    (¬ ∀ a ∈ A, Squarefree a) →
    (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

def H2 : Prop :=
  ∀ (A : Finset ℕ), 1 ∉ A → 0 ∉ A → A.gcd id = 1 →
    7001 ≤ A.card → ¬ A.card.Prime → ¬ (A.card - 1).Prime →
    (¬ ∀ a ∈ A, Squarefree a) →
    (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R3_H2_R1.H4 := by
  intro h1 h2 A
  by_cases h : 1 ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_Erdos402_erdos_402_R3_H2_R1_H4_R1
