import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2

/-!
Split H2 at d = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
open Classical

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      (∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card ≤ Z

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      (∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card ≤ Z

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2.H2 := by
  intro h1 h2 d hn
  by_cases h : d ≤ 300
  · exact h1 d hn h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2_H2_R1
