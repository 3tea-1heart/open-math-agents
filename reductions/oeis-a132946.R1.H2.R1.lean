import OMAReductions.R_oeis_a132946_R1

/-!
Split H2 at g 0 = 300.
-/

namespace OMA.R_oeis_a132946_R1_H2_R1

open OMA.S_oeis_a132946 Finset Function

def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 ≤ 300 → (∀ k : ℕ, 0 < k →
    IsLeast {j : ℕ | 0 < j ∧ k ∣ Nat.nth Nat.Prime (j-1) - 1 ∧
      ∀ l : ℕ, 0 < l → l < k → g l ≠ j} (g k)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≤ 2 * (∑ i ∈ range n,
      if g^[i] 13 < g^[i+1] 13 then (1 : ℕ) else 0)

def H2 : Prop :=
  ∀ g : ℕ → ℕ, 300 < g 0 → (∀ k : ℕ, 0 < k →
    IsLeast {j : ℕ | 0 < j ∧ k ∣ Nat.nth Nat.Prime (j-1) - 1 ∧
      ∀ l : ℕ, 0 < l → l < k → g l ≠ j} (g k)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≤ 2 * (∑ i ∈ range n,
      if g^[i] 13 < g^[i+1] 13 then (1 : ℕ) else 0)

theorem main : H1 → H2 → OMA.R_oeis_a132946_R1.H2 := by
  intro h1 h2 g
  by_cases h : g 0 ≤ 300
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_oeis_a132946_R1_H2_R1
