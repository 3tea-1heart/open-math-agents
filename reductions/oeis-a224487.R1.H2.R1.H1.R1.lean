import OMAReductions.R_oeis_a224487_R1_H2_R1

/-!
Bisect H1 band (6, 306] at n = 156.
-/

namespace OMA.R_oeis_a224487_R1_H2_R1_H1_R1

open OMA.S_oeis_a224487

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 156 → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

def H2 : Prop :=
  ∀ n : ℕ, 156 < n → n ≤ 306 → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

theorem main : H1 → H2 → OMA.R_oeis_a224487_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 156
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a224487_R1_H2_R1_H1_R1
