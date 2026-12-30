import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Polynomial Finset
open Finset
open Real

def H1 : Prop :=
  ∀ n m p : ℕ, n ≤ 150 → 8 < n → n + 2 ≤ m → m < 2 * n →
    ¬ m.Prime →
    (∀ r : ℕ, r.Prime → m ≠ 2 * r) →
    (p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d) →
    5 < p →
    ¬ p ∣ Nat.fib n →
    (p - 1) ∣ (Nat.fib n).totient →
    (p % 5 = 1 ∨ p % 5 = 4 → m ∣ (p - 1) ∧ m ∣ (Nat.fib n).totient) →
    (p % 5 = 2 ∨ p % 5 = 3 → m ∣ (p + 1)) →
    m ≤ p + 1 →
    Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m →
    (Nat.fib (m - n + 1) : ℝ) < 4 * (1 + 2 * Real.log (2 * (m : ℝ))) →
    2 ≤ (Nat.fib m).primeFactors.card →
    (¬ 3 ∣ m ∧ 15 ≤ m → 3 ≤ (Nat.fib m).primeFactors.card) →
    (¬ 3 ∣ m ∧ ¬ 4 ∣ m → 4 ≤ (Nat.fib m).primeFactors.card) →
    (Nat.fib n).totient ≠ (Nat.fib m).totient

def H2 : Prop :=
  ∀ n m p : ℕ, 150 < n → n ≤ 300 → 8 < n → n + 2 ≤ m → m < 2 * n →
    ¬ m.Prime →
    (∀ r : ℕ, r.Prime → m ≠ 2 * r) →
    (p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d) →
    5 < p →
    ¬ p ∣ Nat.fib n →
    (p - 1) ∣ (Nat.fib n).totient →
    (p % 5 = 1 ∨ p % 5 = 4 → m ∣ (p - 1) ∧ m ∣ (Nat.fib n).totient) →
    (p % 5 = 2 ∨ p % 5 = 3 → m ∣ (p + 1)) →
    m ≤ p + 1 →
    Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m →
    (Nat.fib (m - n + 1) : ℝ) < 4 * (1 + 2 * Real.log (2 * (m : ℝ))) →
    2 ≤ (Nat.fib m).primeFactors.card →
    (¬ 3 ∣ m ∧ 15 ≤ m → 3 ≤ (Nat.fib m).primeFactors.card) →
    (¬ 3 ∣ m ∧ ¬ 4 ∣ m → 4 ≤ (Nat.fib m).primeFactors.card) →
    (Nat.fib n).totient ≠ (Nat.fib m).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n m p hhi
  by_cases h : n ≤ 150
  · exact h1 n m p h
  · exact h2 n m p (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
