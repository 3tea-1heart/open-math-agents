import OMAReductions.R_oeis_a027833_R2

/-!
Split H2 at s.card = 10.
-/

namespace OMA.R_oeis_a027833_R2_H2_R1

open OMA.S_oeis_a027833

def H1 : Prop :=
  ∀ (s : Finset ℕ), s.card ≤ 10 → ∀ (A B : ℕ), 0 < A →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i ∈ s, ¬p ∣ A * n + B + i) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ i ∈ s, (A * n + B + i).Prime

def H2 : Prop :=
  ∀ (s : Finset ℕ), 10 < s.card → ∀ (A B : ℕ), 0 < A →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i ∈ s, ¬p ∣ A * n + B + i) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ i ∈ s, (A * n + B + i).Prime

theorem main : H1 → H2 → OMA.R_oeis_a027833_R2.H2 := by
  intro h1 h2 s
  by_cases h : s.card ≤ 10
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a027833_R2_H2_R1
