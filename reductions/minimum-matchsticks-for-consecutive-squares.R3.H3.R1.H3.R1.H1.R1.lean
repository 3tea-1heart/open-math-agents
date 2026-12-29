import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3.R1.H1.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3.R1.H1
-- Credit: @ordinarybob
-- Splits {0, 2, 46, 47} by the 8 halo positions at distance 43.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1_H1_R1

/-- Halo branch w 4 >= 43. -/
def H1 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 2 → 43 ≤ w 4 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Halo branch w 43 >= 43. -/
def H2 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 2 → 43 ≤ w 43 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Remaining 6 halo positions at distance 43. -/
def H3 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 2 →
    (43 ≤ w 3 ∨ 43 ≤ w 45 ∨ 43 ≤ w 89 ∨ 43 ≤ w 90 ∨ 43 ≤ w 99 ∨ 43 ≤ w 101) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Non-halo (holes) branch at distance 43. -/
def H4 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 → 45 ≤ w 2 →
    w 4 < 43 → w 43 < 43 → w 3 < 43 → w 45 < 43 → w 89 < 43 → w 90 < 43 → w 99 < 43 → w 101 < 43 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → H3 → H4 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 w hw0 hw47 hw46 hw2 hw
  by_cases c4 : 43 ≤ w 4
  · exact h1 w hw0 hw47 hw46 hw2 c4 hw
  by_cases c43 : 43 ≤ w 43
  · exact h2 w hw0 hw47 hw46 hw2 c43 hw
  by_cases c3 : 43 ≤ w 3
  · exact h3 w hw0 hw47 hw46 hw2 (Or.inl c3) hw
  by_cases c45 : 43 ≤ w 45
  · exact h3 w hw0 hw47 hw46 hw2 (Or.inr (Or.inl c45)) hw
  by_cases c89 : 43 ≤ w 89
  · exact h3 w hw0 hw47 hw46 hw2 (Or.inr (Or.inr (Or.inl c89))) hw
  by_cases c90 : 43 ≤ w 90
  · exact h3 w hw0 hw47 hw46 hw2 (Or.inr (Or.inr (Or.inr (Or.inl c90)))) hw
  by_cases c99 : 43 ≤ w 99
  · exact h3 w hw0 hw47 hw46 hw2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c99))))) hw
  by_cases c101 : 43 ≤ w 101
  · exact h3 w hw0 hw47 hw46 hw2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c101))))) hw
  exact h4 w hw0 hw47 hw46 hw2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1_H1_R1
