import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3
-- Credit: @ordinarybob
-- Splits the inward 46-pair regime {0, 46, 47} on whether w 2 >= 45 or w 45 >= 45.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1

/-- Inward regime with w 2 >= 45. -/
def H1 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 2 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Inward regime with w 45 >= 45. -/
def H2 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 45 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Inward regime with w 2 < 45 and w 45 < 45. -/
def H3 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → w 2 < 45 → w 45 < 45 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → H3 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1.H3 := by
  intro h1 h2 h3 w hw0 hw47 hw46 hw
  by_cases h2le : 45 ≤ w 2
  · exact h1 w hw0 hw47 hw46 h2le hw
  by_cases h45le : 45 ≤ w 45
  · exact h2 w hw0 hw47 hw46 h45le hw
  exact h3 w hw0 hw47 hw46 (by omega) (by omega) hw

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1
