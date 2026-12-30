import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n k b : ℕ, n ≤ 300 → 8 ≤ n → n < k → 6 ≤ k → Even k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) →
    (Finset.univ : Finset (Fin n)).gcd a = 1 →
    1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card →
    ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card % 8 = b % 2 →
    ∑ i, (a i) ^ k ≠ b ^ k

def H2 : Prop :=
  ∀ n k b : ℕ, 300 < n → 8 ≤ n → n < k → 6 ≤ k → Even k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) →
    (Finset.univ : Finset (Fin n)).gcd a = 1 →
    1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card →
    ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card % 8 = b % 2 →
    ∑ i, (a i) ^ k ≠ b ^ k

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 n k b
  by_cases h : n ≤ 300
  · exact h1 n k b h
  · exact h2 n k b (Nat.lt_of_not_ge h)

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H2_R1
