import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1

/-!
Split H2 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_Erdos243_erdos_243_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (a c d : ℕ → ℕ), a 1 ≤ 1 → StrictMono a →
    (∀ n, 0 < c n) →
    (∀ n, 0 < d n) →
    (∀ n, c (n + 1) + d n = a n * c n) →
    (∀ n, d (n + 1) = a n * d n) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N,
      k * (c (n + 1) - c n) < c n ∧ k * (c n - c (n + 1)) < c n) →
    (∀ N, ∃ n ≥ N, a (n + 1) < a n * a n - a n + 1) →
    (∀ N, ∃ n ≥ N, a n * a n - a n + 1 < a (n + 1)) →
    ¬ (∀ B, ∃ N, ∀ n ≥ N, B < c n)

def H2 : Prop :=
  ∀ (a c d : ℕ → ℕ), 1 < a 1 → StrictMono a →
    (∀ n, 0 < c n) →
    (∀ n, 0 < d n) →
    (∀ n, c (n + 1) + d n = a n * c n) →
    (∀ n, d (n + 1) = a n * d n) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N,
      k * (c (n + 1) - c n) < c n ∧ k * (c n - c (n + 1)) < c n) →
    (∀ N, ∃ n ≥ N, a (n + 1) < a n * a n - a n + 1) →
    (∀ N, ∃ n ≥ N, a n * a n - a n + 1 < a (n + 1)) →
    ¬ (∀ B, ∃ N, ∀ n ≥ N, B < c n)

theorem main : H1 → H2 → OMA.R_Erdos243_erdos_243_R1_H2_R1.H2 := by
  intro h1 h2 a c d
  by_cases h : a 1 ≤ 1
  · exact h1 a c d h
  · exact h2 a c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos243_erdos_243_R1_H2_R1_H2_R1
