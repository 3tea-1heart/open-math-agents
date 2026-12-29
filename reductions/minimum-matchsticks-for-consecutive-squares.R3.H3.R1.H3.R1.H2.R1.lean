import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3.R1.H2.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3.R1.H2
-- Credit: @ordinarybob
-- Splits {0, 45, 46, 47} on the 3 dominant distance-44 halo points 3, 44, 89.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1_H2_R1

/-- Halo branch w 3 >= 44. -/
def H1 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 45 → 44 ≤ w 3 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Halo branch w 44 >= 44. -/
def H2 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 45 → 44 ≤ w 44 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Halo branch w 89 >= 44. -/
def H3 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 45 → 44 ≤ w 89 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Remaining distance-44 regime with w 3, w 44, w 89 < 44. -/
def H4 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 45 →
    w 3 < 44 → w 44 < 44 → w 89 < 44 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → H3 → H4 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 w hw0 hw47 hw46 hw45 hw
  by_cases c3 : 44 ≤ w 3
  · exact h1 w hw0 hw47 hw46 hw45 c3 hw
  by_cases c44 : 44 ≤ w 44
  · exact h2 w hw0 hw47 hw46 hw45 c44 hw
  by_cases c89 : 44 ≤ w 89
  · exact h3 w hw0 hw47 hw46 hw45 c89 hw
  exact h4 w hw0 hw47 hw46 hw45 (by omega) (by omega) (by omega) hw

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1_H2_R1
