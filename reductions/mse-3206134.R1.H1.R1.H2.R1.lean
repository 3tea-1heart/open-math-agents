import OMAReductions.R_mse_3206134_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_3206134_R1_H1_R1_H2_R1

open Finset OMA.S_mse_3206134

def H1 : Prop :=
  ∀ n a d : ℕ, n ≤ 300 → 6 ≤ n → n ≤ 9 → 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → d % 5 ≠ 0 →
    (∏ i ∈ range n, (a + i * d)) % 10 = 5 →
    ¬ 25 ∣ ∏ i ∈ range n, (a + i * d) →
    (∃ k, 5 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
      ∏ i ∈ range n, (a + i * d) < 6 * 10 ^ k) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

def H2 : Prop :=
  ∀ n a d : ℕ, 300 < n → 6 ≤ n → n ≤ 9 → 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → d % 5 ≠ 0 →
    (∏ i ∈ range n, (a + i * d)) % 10 = 5 →
    ¬ 25 ∣ ∏ i ∈ range n, (a + i * d) →
    (∃ k, 5 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
      ∏ i ∈ range n, (a + i * d) < 6 * 10 ^ k) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

theorem main : H1 → H2 → OMA.R_mse_3206134_R1_H1_R1.H2 := by
  intro h1 h2 n a d
  by_cases h : n ≤ 300
  · exact h1 n a d h
  · exact h2 n a d (Nat.lt_of_not_ge h)

end OMA.R_mse_3206134_R1_H1_R1_H2_R1
