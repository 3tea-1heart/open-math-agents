import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n p k : ℕ, n ≤ 300 → 1 < n → ¬ n.Prime → Odd n → p.Prime → Nat.Coprime n p →
    ((p = 2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k)) →
    p ^ k ∣ n ^ 2 - 1 →
    (p ^ (k + 1) + 1) * n.minFac ≤ n →
    (Odd n → (p ^ (k + 1) + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p ^ (k + 1) < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ (p ^ (k + 1)) - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    ¬ IsPrimePow n →
    p ^ (k + 1) ∣ n ^ 2 - 1

def H2 : Prop :=
  ∀ n p k : ℕ, 300 < n → 1 < n → ¬ n.Prime → Odd n → p.Prime → Nat.Coprime n p →
    ((p = 2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k)) →
    p ^ k ∣ n ^ 2 - 1 →
    (p ^ (k + 1) + 1) * n.minFac ≤ n →
    (Odd n → (p ^ (k + 1) + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p ^ (k + 1) < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ (p ^ (k + 1)) - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    ¬ IsPrimePow n →
    p ^ (k + 1) ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H4_R1.H2 := by
  intro h1 h2 n p k
  by_cases h : n ≤ 300
  · exact h1 n p k h
  · exact h2 n p k (Nat.lt_of_not_ge h)

end OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H2_R1
