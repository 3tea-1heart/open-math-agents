import OMAReductions.R_mse_2148523_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_2148523_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n a k : ℕ, n ≤ 300 → 7 ≤ n → n + 2 ≤ a → 3 ≤ k →
    (∏ i ∈ Finset.range k, (a + i)) ≠ n.factorial

def H2 : Prop :=
  ∀ n a k : ℕ, 300 < n → 7 ≤ n → n + 2 ≤ a → 3 ≤ k →
    (∏ i ∈ Finset.range k, (a + i)) ≠ n.factorial

theorem main : H1 → H2 → OMA.R_mse_2148523_R1_H2_R1.H2 := by
  intro h1 h2 n a k
  by_cases h : n ≤ 300
  · exact h1 n a k h
  · exact h2 n a k (Nat.lt_of_not_ge h)

end OMA.R_mse_2148523_R1_H2_R1_H2_R1
