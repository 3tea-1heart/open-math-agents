import OMAReductions.R_Erdos200_erdos_200_R2_H2_R1

-- Reduction Erdos200.erdos_200.R2.H2.R1.H2.R1 of step Erdos200.erdos_200.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos200_erdos_200_R2_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (C : ℕ), C % 2 = 0 → 0 < C → ∃ K : ℕ, ∀ k a d : ℕ, K ≤ k →
    2 ^ k < a → a ≤ 2 ^ (C * k) → 0 < d → d ≤ 2 ^ (C * k) →
    (∀ p : ℕ, p.Prime → p ≤ k → p ∣ d ∧ ¬ p ∣ a) →
    ∃ i p : ℕ, i < k ∧ p.Prime ∧ k < p ∧ p ≤ 2 ^ k ∧ p ∣ a + i * d

/-- Second half. -/
def H2 : Prop :=
  ∀ (C : ℕ), C % 2 ≠ 0 → 0 < C → ∃ K : ℕ, ∀ k a d : ℕ, K ≤ k →
    2 ^ k < a → a ≤ 2 ^ (C * k) → 0 < d → d ≤ 2 ^ (C * k) →
    (∀ p : ℕ, p.Prime → p ≤ k → p ∣ d ∧ ¬ p ∣ a) →
    ∃ i p : ℕ, i < k ∧ p.Prime ∧ k < p ∧ p ≤ 2 ^ k ∧ p ∣ a + i * d

theorem main : H1 → H2 →
    OMA.R_Erdos200_erdos_200_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro C
  by_cases hc : C % 2 = 0
  · exact @h1 C hc
  · exact @h2 C hc

end OMA.R_Erdos200_erdos_200_R2_H2_R1_H2_R1
