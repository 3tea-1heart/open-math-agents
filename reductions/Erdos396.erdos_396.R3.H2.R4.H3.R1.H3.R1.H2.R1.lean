import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R1

/-!
Split H2 at K = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ d : ℕ, ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
    S ⊆ range T ∧ T ≤ d * S.card ∧
      ∀ a ∈ S, ∀ j < K, ∀ p m : ℕ, p.Prime → ¬ p ∣ m → a + 1 + j = p * m →
        ∃ r : ℕ, p ^ r ≤ 2 * (m % p ^ r)

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ d : ℕ, ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
    S ⊆ range T ∧ T ≤ d * S.card ∧
      ∀ a ∈ S, ∀ j < K, ∀ p m : ℕ, p.Prime → ¬ p ∣ m → a + 1 + j = p * m →
        ∃ r : ℕ, p ^ r ≤ 2 * (m % p ^ r)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R1.H2 := by
  intro h1 h2 K
  by_cases h : K ≤ 300
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R1_H2_R1
