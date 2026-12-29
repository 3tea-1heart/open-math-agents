import OMAReductions.R_oeis_a067992_R2_H2_R1_H2_R1

/-!
Split H1 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_oeis_a067992_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical
open Finset OMA.R_oeis_a067992_R2
open Finset
open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2 OMA.R_oeis_a067992_R2_H2_R1
open Finset

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 1 ≤ 1 → a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.gcd (a n) (a (n+1)) ∉ ({2, 3} : Finset ℕ)

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 1 < a 1 → a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.gcd (a n) (a (n+1)) ∉ ({2, 3} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a067992_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 a n
  by_cases h : a 1 ≤ 1
  · exact h1 a n h
  · exact h2 a n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067992_R2_H2_R1_H2_R1_H1_R1
