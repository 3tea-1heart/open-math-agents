import OMAReductions.R_oeis_a088251_R1

/-!
Split H2 by S.card ≤ 10 vs 10 < S.card.
-/

namespace OMA.R_oeis_a088251_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (S : Finset ℕ), S.card ≤ 10 → (∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ S, s % p ≠ u) →
    ∃ x : ℕ, ∀ s ∈ S, (x+s).Prime

def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → (∀ p : ℕ, p.Prime → ∃ u < p, ∀ s ∈ S, s % p ≠ u) →
    ∃ x : ℕ, ∀ s ∈ S, (x+s).Prime

theorem main : H1 → H2 → OMA.R_oeis_a088251_R1.H2 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_oeis_a088251_R1_H2_R1
