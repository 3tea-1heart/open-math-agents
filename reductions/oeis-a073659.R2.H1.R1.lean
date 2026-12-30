import OMAReductions.R_oeis_a073659_R2

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a073659_R2_H1_R1

open OMA.S_oeis_a073659

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsGreedy a → ∀ k : ℕ, Even k → 0 < k → k % 4 = 0 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = k

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsGreedy a → ∀ k : ℕ, Even k → 0 < k → k % 4 = 0 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → OMA.R_oeis_a073659_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a073659_R2_H1_R1
