import OMAReductions.R_mo_501356_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (1000000, 1001000] at n = 1000500.
-/

namespace OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_501356

def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 1000500 → ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

def H2 : Prop :=
  ∀ n : ℕ, 1000500 < n → n ≤ 1001000 → ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

theorem main : H1 → H2 → OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1000500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1_H1_R1
