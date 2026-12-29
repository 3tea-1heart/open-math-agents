import OMAReductions.R_oeis_a033093_R1_H1_R1_H2_R1

/-!
Bisect H1 band (0, 20] at r = 10.
-/

namespace OMA.R_oeis_a033093_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a033093 Filter

def H1 : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ 10 → ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Nat.digits 2 n).filter (· = 0)).length = r → T ≤ a n

def H2 : Prop :=
  ∀ r : ℕ, 10 < r → r ≤ 20 → ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Nat.digits 2 n).filter (· = 0)).length = r → T ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 10
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a033093_R1_H1_R1_H2_R1_H1_R1
