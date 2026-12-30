import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → 1 < n → ¬ n.Prime → Odd n → 3 ≤ k →
    2 ^ k ∣ n ^ 2 - 1 →
    (2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1) →
    ((X : Polynomial (ZMod n)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    2 ^ (k + 1) ∣ n ^ 2 - 1

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → 1 < n → ¬ n.Prime → Odd n → 3 ≤ k →
    2 ^ k ∣ n ^ 2 - 1 →
    (2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1) →
    ((X : Polynomial (ZMod n)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    2 ^ (k + 1) ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1_H2_R1
