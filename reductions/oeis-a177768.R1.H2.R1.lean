import OMAReductions.R_oeis_a177768_R1

/-!
Split H2 at k = 303.
-/

namespace OMA.R_oeis_a177768_R1_H2_R1

open OMA.S_oeis_a177768

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 2

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 2

theorem main : H1 → H2 → OMA.R_oeis_a177768_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 303
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177768_R1_H2_R1
