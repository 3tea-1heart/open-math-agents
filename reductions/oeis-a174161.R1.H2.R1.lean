import OMAReductions.R_oeis_a174161_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a174161_R1_H2_R1

open OMA.S_oeis_a174161

def H1 : Prop :=
  ∀ n j : ℕ, n ≤ 300 → 2 ≤ n → 1 ≤ j → j ≤ k n → ∃ m : ℕ, 2 ≤ m ∧ k m = j

def H2 : Prop :=
  ∀ n j : ℕ, 300 < n → 2 ≤ n → 1 ≤ j → j ≤ k n → ∃ m : ℕ, 2 ≤ m ∧ k m = j

theorem main : H1 → H2 → OMA.R_oeis_a174161_R1.H2 := by
  intro h1 h2 n j
  by_cases h : n ≤ 300
  · exact h1 n j h
  · exact h2 n j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a174161_R1_H2_R1
