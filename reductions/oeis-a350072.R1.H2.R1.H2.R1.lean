import OMAReductions.R_oeis_a350072_R1_H2_R1

/-!
Split H2 at S.card = 10.
-/

namespace OMA.R_oeis_a350072_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le successor_injective shift_exponent next_value least_cubic)

def H1 : Prop :=
  ∀ (S : Finset ℕ), S.card ≤ 10 → ∀ (m M c : ℕ), m ∈ S → M ∈ S → 17 ≤ m → 7 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → m < c → nextPrime M*c ≤ 4^S.card →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * (nextPrime M*c)

open OMA.R_oeis_a350072_R1 (next_spec next_le successor_injective shift_exponent next_value least_cubic)

def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (m M c : ℕ), m ∈ S → M ∈ S → 17 ≤ m → 7 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → m < c → nextPrime M*c ≤ 4^S.card →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * (nextPrime M*c)

open OMA.R_oeis_a350072_R1 (next_spec next_le successor_injective shift_exponent next_value least_cubic)

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1_H2_R1.H2 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350072_R1_H2_R1_H2_R1
