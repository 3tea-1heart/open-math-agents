import OMAReductions.R_oeis_a214926_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a214926_R1_H2_R1

open OMA.S_oeis_a214926

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → IsRecordGap p → ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → IsRecordGap p → ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1

theorem main : H1 → H2 → OMA.R_oeis_a214926_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a214926_R1_H2_R1
