import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H2.R1.H1.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H2.R1.H1
-- Credit: @ordinarybob
-- Partitions half 1 of disjoint 46-pair positions into 4 balanced buckets.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1_H1_R1

open Finset

private lemma split_half : ∀ a : ZMod 142,
    a ∈ ({2, 6, 7, 9, 10, 13, 16, 18, 20, 22, 24, 26, 27, 29, 31, 35, 41, 43, 45, 48, 52, 53, 56, 58, 59, 62, 63, 64, 67, 69, 71} : Finset (ZMod 142)) →
    a ∈ ({9, 13, 27, 29, 43, 64} : Finset (ZMod 142)) ∨
    a ∈ ({10, 20, 22, 45, 53, 58, 63, 69} : Finset (ZMod 142)) ∨
    a ∈ ({6, 24, 31, 41, 52, 56, 59, 71} : Finset (ZMod 142)) ∨
    a ∈ ({2, 7, 16, 18, 26, 35, 48, 62, 67} : Finset (ZMod 142)) := by
  decide +kernel

/-- Bucket 1 of half 1. -/
def H1 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({9, 13, 27, 29, 43, 64} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Bucket 2 of half 1. -/
def H2 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({10, 20, 22, 45, 53, 58, 63, 69} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Bucket 3 of half 1. -/
def H3 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({6, 24, 31, 41, 52, 56, 59, 71} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Bucket 4 of half 1. -/
def H4 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({2, 7, 16, 18, 26, 35, 48, 62, 67} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → H3 → H4 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 a w ha hw0 hw47 hwa hwa46 hw
  rcases split_half a ha with hb | hb | hb | hb
  · exact h1 a w hb hw0 hw47 hwa hwa46 hw
  · exact h2 a w hb hw0 hw47 hwa hwa46 hw
  · exact h3 a w hb hw0 hw47 hwa hwa46 hw
  · exact h4 a w hb hw0 hw47 hwa hwa46 hw

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1_H1_R1
