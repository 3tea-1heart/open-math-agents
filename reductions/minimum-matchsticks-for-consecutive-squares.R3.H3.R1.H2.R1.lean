import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H2.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H2
-- Credit: @ordinarybob
-- Splits the 69 disjoint 46-pair positions into two balanced halves.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1

open Finset

private lemma split_domain : ∀ a : ZMod 142,
    a.val ≤ (1 - a : ZMod 142).val →
    ({0, 47, a, a + 46} : Finset (ZMod 142)).card = 4 →
    a ∈ ({2, 6, 7, 9, 10, 13, 16, 18, 20, 22, 24, 26, 27, 29, 31, 35, 41, 43, 45, 48, 52, 53, 56, 58, 59, 62, 63, 64, 67, 69, 71} : Finset (ZMod 142)) ∨
    a ∈ ({3, 4, 5, 8, 11, 12, 14, 15, 17, 19, 21, 23, 25, 28, 30, 32, 33, 34, 36, 37, 38, 39, 40, 42, 44, 46, 49, 50, 51, 54, 55, 57, 60, 61, 65, 66, 68, 70} : Finset (ZMod 142)) := by
  decide +kernel

/-- First half of disjoint 46-pair positions (31 cases). -/
def H1 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({2, 6, 7, 9, 10, 13, 16, 18, 20, 22, 24, 26, 27, 29, 31, 35, 41, 43, 45, 48, 52, 53, 56, 58, 59, 62, 63, 64, 67, 69, 71} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Second half of disjoint 46-pair positions (38 cases). -/
def H2 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({3, 4, 5, 8, 11, 12, 14, 15, 17, 19, 21, 23, 25, 28, 30, 32, 33, 34, 36, 37, 38, 39, 40, 42, 44, 46, 49, 50, 51, 54, 55, 57, 60, 61, 65, 66, 68, 70} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1.H2 := by
  intro h1 h2 a w hle hcard hw0 hw47 hwa hwa46 hw
  rcases split_domain a hle hcard with ha | ha
  · exact h1 a w ha hw0 hw47 hwa hwa46 hw
  · exact h2 a w ha hw0 hw47 hwa hwa46 hw

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1
