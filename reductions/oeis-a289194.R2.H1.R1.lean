import OMAReductions.R_oeis_a289194_R2

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a289194_R2_H1_R1

open OMA.S_oeis_a289194

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsSeq a → ∀ N : ℕ, ∃ n s : ℕ, N ≤ n ∧ a n = 2 ^ s

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsSeq a → ∀ N : ℕ, ∃ n s : ℕ, N ≤ n ∧ a n = 2 ^ s

theorem main : H1 → H2 → OMA.R_oeis_a289194_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a289194_R2_H1_R1
