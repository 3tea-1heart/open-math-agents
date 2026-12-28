import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H2.R1.H2.R1 of step minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H2.R1.H2
-- Credit: @ordinarybob
-- Partitions half 2 of disjoint 46-pair positions into 4 balanced buckets.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1_H2_R1

open Finset

private lemma split_half : ∀ a : ZMod 142,
    a ∈ ({3, 4, 5, 8, 11, 12, 14, 15, 17, 19, 21, 23, 25, 28, 30, 32, 33, 34, 36, 37, 38, 39, 40, 42, 44, 46, 49, 50, 51, 54, 55, 57, 60, 61, 65, 66, 68, 70} : Finset (ZMod 142)) →
    a ∈ ({3, 5, 15, 17, 34, 37, 46, 54, 60} : Finset (ZMod 142)) ∨
    a ∈ ({4, 11, 12, 25, 28, 32, 39, 49, 50, 65} : Finset (ZMod 142)) ∨
    a ∈ ({8, 14, 19, 33, 38, 42, 51, 55, 66, 70} : Finset (ZMod 142)) ∨
    a ∈ ({21, 23, 30, 36, 40, 44, 57, 61, 68} : Finset (ZMod 142)) := by
  decide +kernel

/-- Bucket 1 of half 2. -/
def H1 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({3, 5, 15, 17, 34, 37, 46, 54, 60} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Bucket 2 of half 2. -/
def H2 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({4, 11, 12, 25, 28, 32, 39, 49, 50, 65} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Bucket 3 of half 2. -/
def H3 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({8, 14, 19, 33, 38, 42, 51, 55, 66, 70} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- Bucket 4 of half 2. -/
def H4 : Prop :=
  ∀ (a : ZMod 142) (w : ZMod 142 → ℕ),
    a ∈ ({21, 23, 30, 36, 40, 44, 57, 61, 68} : Finset (ZMod 142)) →
    47 ≤ w 0 → 47 ≤ w 47 → 46 ≤ w a → 46 ≤ w (a + 46) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

theorem main : H1 → H2 → H3 → H4 → OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 a w ha hw0 hw47 hwa hwa46 hw
  rcases split_half a ha with hb | hb | hb | hb
  · exact h1 a w hb hw0 hw47 hwa hwa46 hw
  · exact h2 a w hb hw0 hw47 hwa hwa46 hw
  · exact h3 a w hb hw0 hw47 hwa hwa46 hw
  · exact h4 a w hb hw0 hw47 hwa hwa46 hw

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1_H2_R1
