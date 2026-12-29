import OMAReductions.R_oeis_a162180_R1_H2_R1

/-!
Split H1 by m 1 ≤ 1 vs 1 < m 1.
-/

namespace OMA.R_oeis_a162180_R1_H2_R1_H1_R1

open OMA.S_oeis_a162180 OMA.R_oeis_a162180_R1

def H1 : Prop :=
  ∀ (m a : ℕ → ℕ), m 1 ≤ 1 → (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
  ∀ n : ℕ, a n = 1 → Even (m n) → ¬ (m n + 1).Prime → (m n + 1).minFac = 3 →
    a (n + 1) = 3 ∧ a (n + 2) = 2 ∧ Even (m (n + 2)) ∧ m (n + 3) = m n + 6 →
    ∃ j : ℕ, n < j ∧ a j = 1

def H2 : Prop :=
  ∀ (m a : ℕ → ℕ), 1 < m 1 → (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
  ∀ n : ℕ, a n = 1 → Even (m n) → ¬ (m n + 1).Prime → (m n + 1).minFac = 3 →
    a (n + 1) = 3 ∧ a (n + 2) = 2 ∧ Even (m (n + 2)) ∧ m (n + 3) = m n + 6 →
    ∃ j : ℕ, n < j ∧ a j = 1

theorem main : H1 → H2 → OMA.R_oeis_a162180_R1_H2_R1.H1 := by
  intro h1 h2 m a
  by_cases h : m 1 ≤ 1
  · exact h1 m a h
  · exact h2 m a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a162180_R1_H2_R1_H1_R1
