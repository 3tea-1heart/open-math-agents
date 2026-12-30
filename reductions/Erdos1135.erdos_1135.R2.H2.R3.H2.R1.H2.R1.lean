import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1

-- Reduction Erdos1135.erdos_1135.R2.H2.R3.H2.R1.H2.R1 of step Erdos1135.erdos_1135.R2.H2.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1_H2_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), k % 2 = 0 → 2048 < n → S ⊆ range k →
    (S.card = 94 ∨ S.card = 135 ∨ S.card = 147 ∨ 188 ≤ S.card) →
    3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card →
    2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), k % 2 ≠ 0 → 2048 < n → S ⊆ range k →
    (S.card = 94 ∨ S.card = 135 ∨ S.card = 147 ∨ 188 ≤ S.card) →
    3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card →
    2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

theorem main : H1 → H2 →
    OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k n S
  by_cases hc : k % 2 = 0
  · exact @h1 k n S hc
  · exact @h2 k n S hc

end OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1_H2_R1
