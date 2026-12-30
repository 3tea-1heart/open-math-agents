import OMAReductions.R_oeis_a356379_R1_H1_R1

/-!
Split H1 at s = 300.
-/

namespace OMA.R_oeis_a356379_R1_H1_R1_H1_R1

open OMA.S_oeis_a356379 Finset

def H1 : Prop :=
  ∀ (s : ℕ), s ≤ 300 → ∀ (x : ℕ → ℕ),
    (∀ n ≥ s, 0 < x n ∧ x n ≤ 2*n ∧ x n ≠ n ∧
      x (n+1) = if x n < n then 2*x n else 2*x n - (2*n+1)) →
    (∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ n ≥ N, ¬ (x (n+p) < n+p ↔ x n < n)) →
    ∀ L : ℕ, ∃ n ≥ s, ∀ i < L, x (n+i) < n+i

def H2 : Prop :=
  ∀ (s : ℕ), 300 < s → ∀ (x : ℕ → ℕ),
    (∀ n ≥ s, 0 < x n ∧ x n ≤ 2*n ∧ x n ≠ n ∧
      x (n+1) = if x n < n then 2*x n else 2*x n - (2*n+1)) →
    (∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ n ≥ N, ¬ (x (n+p) < n+p ↔ x n < n)) →
    ∀ L : ℕ, ∃ n ≥ s, ∀ i < L, x (n+i) < n+i

theorem main : H1 → H2 → OMA.R_oeis_a356379_R1_H1_R1.H1 := by
  intro h1 h2 s
  by_cases h : s ≤ 300
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a356379_R1_H1_R1_H1_R1
