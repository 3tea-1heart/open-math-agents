import OMAReductions.R_oeis_a350072_R1_H2_R2

/-!
Split H2 by 2 ∈ S vs 2 ∉ S.
-/

namespace OMA.R_oeis_a350072_R1_H2_R2_H2_R1

open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le)
open OMA.R_oeis_a350072_R1 (successor_injective next_value shift_exponent)

def H1 : Prop :=
  ∀ (S : Finset ℕ), 2 ∈ S → 17 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) →
    (∀ T : Finset ℕ, T ⊂ S → T.Nonempty →
      ∃ p ∈ T, ∃ u ∈ S, u ∉ T ∧ nextPrime u ∣ p^2+p+1) →
    ∀ M ∈ S, 4624 ≤ nextPrime M → (∀ p ∈ S, p ≠ M → 4 * nextPrime p ≤ M) →
      ¬ (∏ p ∈ S, (p^2+p+1)) ∣ (∏ p ∈ S, nextPrime p ^ 2)

def H2 : Prop :=
  ∀ (S : Finset ℕ), 2 ∉ S → 17 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) →
    (∀ T : Finset ℕ, T ⊂ S → T.Nonempty →
      ∃ p ∈ T, ∃ u ∈ S, u ∉ T ∧ nextPrime u ∣ p^2+p+1) →
    ∀ M ∈ S, 4624 ≤ nextPrime M → (∀ p ∈ S, p ≠ M → 4 * nextPrime p ≤ M) →
      ¬ (∏ p ∈ S, (p^2+p+1)) ∣ (∏ p ∈ S, nextPrime p ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1_H2_R2.H2 := by
  intro h1 h2 S
  by_cases h : 2 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_oeis_a350072_R1_H2_R2_H2_R1
