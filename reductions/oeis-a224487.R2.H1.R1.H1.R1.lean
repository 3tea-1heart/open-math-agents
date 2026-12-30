import OMAReductions.R_oeis_a224487_R2_H1_R1

/-!
Bisect H1 band (1, 301] at n = 151.
-/

namespace OMA.R_oeis_a224487_R2_H1_R1_H1_R1

open OMA.S_oeis_a224487

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → Even n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 301 → Even n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a224487_R2_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 151
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a224487_R2_H1_R1_H1_R1
