import OMAStatements.S_arxiv_2603_18802

-- Reduction arxiv-2603.18802.R3 of Simplest cubic fields with small class number
-- Credit: @adavidzh

namespace OMA.R_arxiv_2603_18802_R3
open OMA.S_arxiv_2603_18802
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℤ), m < 0 → -1 ≤ m →
    (NumberField.classNumber (L m) = 1 ↔
      m ∈ ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911, 1259, 1283, 1598,
        2389, 7837, 12745, 263135, 506370} : Finset ℤ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℤ), ¬ (m < 0) → -1 ≤ m →
    (NumberField.classNumber (L m) = 1 ↔
      m ∈ ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911, 1259, 1283, 1598,
        2389, 7837, 12745, 263135, 506370} : Finset ℤ))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2603_18802.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m < 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_arxiv_2603_18802_R3
