import OMAReductions.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1

-- Reduction PartitionParity.ono.polynomial.R2.H2.R1.H1.R1.H2.R1 of step PartitionParity.ono.polynomial.R2.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (b c₀ : ℕ), b % 2 = 0 → b ≤ 300 → 0 < b → Nat.partitionNumber b % 2 = 0 → 0 < c₀ →
    ∃ n : ℕ, Nat.partitionNumber (b * (1 + c₀ * n)) % 2 = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (b c₀ : ℕ), b % 2 ≠ 0 → b ≤ 300 → 0 < b → Nat.partitionNumber b % 2 = 0 → 0 < c₀ →
    ∃ n : ℕ, Nat.partitionNumber (b * (1 + c₀ * n)) % 2 = 1

theorem main : H1 → H2 →
    OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b c₀
  by_cases hc : b % 2 = 0
  · exact @h1 b c₀ hc
  · exact @h2 b c₀ hc

end OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1_H2_R1
