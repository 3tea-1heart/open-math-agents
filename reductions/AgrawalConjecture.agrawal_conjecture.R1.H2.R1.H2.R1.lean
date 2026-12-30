import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n p k : ℕ, n ≤ 300 → 1 < n → ¬ n.Prime → p.Prime → 3 ≤ p → n.Coprime p → 0 < k →
    p ^ k ∣ n - 1 →
    ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    p ^ (k + 1) ∣ n - 1

def H2 : Prop :=
  ∀ n p k : ℕ, 300 < n → 1 < n → ¬ n.Prime → p.Prime → 3 ≤ p → n.Coprime p → 0 < k →
    p ^ k ∣ n - 1 →
    ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    p ^ (k + 1) ∣ n - 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n p k
  by_cases h : n ≤ 300
  · exact h1 n p k h
  · exact h2 n p k (Nat.lt_of_not_ge h)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H2_R1
