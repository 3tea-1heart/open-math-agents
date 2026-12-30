import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3.R1.H3.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H3.R1.H3
-- Credit: @ordinarybob
-- Splits the remaining inward regime into the 4 halo positions and 3 balanced hole subsets.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1_H3_R1

open Finset

private lemma cover_univ : ∀ x : ZMod 142,
    x ∈ ({1, 2, 3, 8, 14, 16, 18, 19, 27, 28, 32, 35, 36, 40, 41, 45, 50, 51, 55, 56, 58, 60, 64, 66, 68, 70, 73, 74, 75, 76, 80, 88, 89, 91, 92, 95, 96, 97, 105, 107, 108, 109, 111, 116, 119, 122, 127, 130, 134, 136, 141} : Finset (ZMod 142)) ∨
    x ∈ ({5, 6, 9, 11, 15, 21, 24, 29, 43, 44, 46, 47, 53, 57, 62, 65, 67, 69, 72, 78, 79, 82, 84, 85, 87, 90, 99, 100, 101, 102, 104, 110, 120, 123, 124, 125, 126, 128, 131, 132, 133, 137, 139} : Finset (ZMod 142)) ∨
    x ∈ ({0, 4, 7, 10, 12, 13, 17, 20, 22, 23, 25, 26, 30, 31, 33, 34, 37, 38, 39, 42, 48, 49, 52, 54, 59, 61, 63, 71, 77, 81, 83, 86, 93, 94, 98, 103, 106, 112, 113, 114, 115, 117, 118, 121, 129, 135, 138, 140} : Finset (ZMod 142)) := by
  decide +kernel

/-- Remaining 4 distance-45 halo positions (1, 91, 92, 97). -/
def H1 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 →
    (45 ≤ w 1 ∨ 45 ≤ w 91 ∨ 45 ≤ w 92 ∨ 45 ≤ w 97) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Distance-45 witness in balanced subset 1 with all 6 halo weights < 45. -/
def H2 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 →
    w 2 < 45 → w 45 < 45 → w 1 < 45 → w 91 < 45 → w 92 < 45 → w 97 < 45 →
    (∃ x ∈ ({1, 2, 3, 8, 14, 16, 18, 19, 27, 28, 32, 35, 36, 40, 41, 45, 50, 51, 55, 56, 58, 60, 64, 66, 68, 70, 73, 74, 75, 76, 80, 88, 89, 91, 92, 95, 96, 97, 105, 107, 108, 109, 111, 116, 119, 122, 127, 130, 134, 136, 141} : Finset (ZMod 142)), 45 ≤ w x ∧ 45 ≤ w (x + 45)) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Distance-45 witness in balanced subset 2 with all 6 halo weights < 45. -/
def H3 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 →
    w 2 < 45 → w 45 < 45 → w 1 < 45 → w 91 < 45 → w 92 < 45 → w 97 < 45 →
    (∃ x ∈ ({5, 6, 9, 11, 15, 21, 24, 29, 43, 44, 46, 47, 53, 57, 62, 65, 67, 69, 72, 78, 79, 82, 84, 85, 87, 90, 99, 100, 101, 102, 104, 110, 120, 123, 124, 125, 126, 128, 131, 132, 133, 137, 139} : Finset (ZMod 142)), 45 ≤ w x ∧ 45 ≤ w (x + 45)) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Distance-45 witness in balanced subset 3 with all 6 halo weights < 45. -/
def H4 : Prop :=
  ∀ w : ZMod 142 → ℕ, 47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w 46 →
    w 2 < 45 → w 45 < 45 → w 1 < 45 → w 91 < 45 → w 92 < 45 → w 97 < 45 →
    (∃ x ∈ ({0, 4, 7, 10, 12, 13, 17, 20, 22, 23, 25, 26, 30, 31, 33, 34, 37, 38, 39, 42, 48, 49, 52, 54, 59, 61, 63, 71, 77, 81, 83, 86, 93, 94, 98, 103, 106, 112, 113, 114, 115, 117, 118, 121, 129, 135, 138, 140} : Finset (ZMod 142)), 45 ≤ w x ∧ 45 ≤ w (x + 45)) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → H3 → H4 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 w hw0 hw47 hw46 hlt2 hlt45 hw
  by_cases c1 : 45 ≤ w 1
  · exact h1 w hw0 hw47 hw46 (Or.inl c1) hw
  by_cases c91 : 45 ≤ w 91
  · exact h1 w hw0 hw47 hw46 (Or.inr (Or.inl c91)) hw
  by_cases c92 : 45 ≤ w 92
  · exact h1 w hw0 hw47 hw46 (Or.inr (Or.inr (Or.inl c92))) hw
  by_cases c97 : 45 ≤ w 97
  · exact h1 w hw0 hw47 hw46 (Or.inr (Or.inr (Or.inr c97))) hw
  obtain ⟨x, hx1, hx2⟩ := hw 45 (by omega) (by omega)
  have hx2' : 45 ≤ w (x + 45) := by simpa using hx2
  rcases cover_univ x with hs | hs | hs
  · exact h2 w hw0 hw47 hw46 hlt2 hlt45 (by omega) (by omega) (by omega) (by omega) ⟨x, hs, hx1, hx2'⟩ hw
  · exact h3 w hw0 hw47 hw46 hlt2 hlt45 (by omega) (by omega) (by omega) (by omega) ⟨x, hs, hx1, hx2'⟩ hw
  · exact h4 w hw0 hw47 hw46 hlt2 hlt45 (by omega) (by omega) (by omega) (by omega) ⟨x, hs, hx1, hx2'⟩ hw

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H3_R1_H3_R1
