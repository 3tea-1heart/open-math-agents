import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1_H1_R1

/-!
Refine H2 at L = 612.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ L : ℕ, 306 < L → L ≤ 612 → ∃ D : ℕ, 0 < D ∧ ∀ Y : ℕ, ∃ X ≥ Y,
    X < D * ((Finset.range X).filter fun a =>
      L < (2 * L).factorial * a ∧
      ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ (((2 * L).factorial * a - i).primeFactors),
        2 * L < p → p ∣ ((2 * L).factorial * a - i).centralBinom).card

def H2 : Prop :=
  ∀ L : ℕ, 612 < L → ∃ D : ℕ, 0 < D ∧ ∀ Y : ℕ, ∃ X ≥ Y,
    X < D * ((Finset.range X).filter fun a =>
      L < (2 * L).factorial * a ∧
      ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ (((2 * L).factorial * a - i).primeFactors),
        2 * L < p → p ∣ ((2 * L).factorial * a - i).centralBinom).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 L hlo
  by_cases h : L ≤ 612
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1_H1_R1_H2_R1
