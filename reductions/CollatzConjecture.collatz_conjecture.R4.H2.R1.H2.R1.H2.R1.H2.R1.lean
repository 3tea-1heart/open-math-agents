import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open scoped Classical

def H1 : Prop :=
  ∀ m N : ℕ, 300 < m → m ≤ 600 → 2 ≤ m → 2 ≤ N → ∃ Y a : ℕ, N ≤ Y ∧ 0 < a ∧
    ((2 ^ m : ℕ) : ℚ) * ∑ r ∈ (Finset.Ico 1 Y).filter
      (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ ¬ ∃ t k : ℕ, collatzStep^[t] r = 2 ^ k * a),
      (1 : ℚ) / r < ∑ n ∈ Finset.Ico 1 Y, (1 : ℚ) / n

def H2 : Prop :=
  ∀ m N : ℕ, 600 < m → 2 ≤ m → 2 ≤ N → ∃ Y a : ℕ, N ≤ Y ∧ 0 < a ∧
    ((2 ^ m : ℕ) : ℚ) * ∑ r ∈ (Finset.Ico 1 Y).filter
      (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ ¬ ∃ t k : ℕ, collatzStep^[t] r = 2 ^ k * a),
      (1 : ℚ) / r < ∑ n ∈ Finset.Ico 1 Y, (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m N hlo
  by_cases h : m ≤ 600
  · exact h1 m N hlo h
  · exact h2 m N (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1
