import OMAReductions.R_Erdos28_erdos_28_R2_H1_R1_H2_R1

-- Reduction Erdos28.erdos_28.R2.H1.R1.H2.R1.H3.R1 of step Erdos28.erdos_28.R2.H1.R1.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos28_erdos_28_R2_H1_R1_H2_R1_H3_R1

open AdditiveCombinatorics Finset
open scoped Classical
open OMA.R_Erdos28_erdos_28_R2
open OMA.R_Erdos28_erdos_28_R2_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (L M : ℕ), L % 2 = 0 → ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset ℕ, S ⊆ Iic N →
    S.card ^ 2 < 4*N → (∀ n ≤ N, 1 ≤ sumRep (S : Set ℕ) n) →
    N ≤ L * ((range (N+1)).filter fun n => sumRep (S : Set ℕ) n < 4).card → ∃ n : ℕ, M < sumRep (S : Set ℕ) n

/-- Second half. -/
def H2 : Prop :=
  ∀ (L M : ℕ), L % 2 ≠ 0 → ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset ℕ, S ⊆ Iic N →
    S.card ^ 2 < 4*N → (∀ n ≤ N, 1 ≤ sumRep (S : Set ℕ) n) →
    N ≤ L * ((range (N+1)).filter fun n => sumRep (S : Set ℕ) n < 4).card → ∃ n : ℕ, M < sumRep (S : Set ℕ) n

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L M
  by_cases hc : L % 2 = 0
  · exact @h1 L M hc
  · exact @h2 L M hc

end OMA.R_Erdos28_erdos_28_R2_H1_R1_H2_R1_H3_R1
