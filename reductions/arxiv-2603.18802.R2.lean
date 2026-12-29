import OMAStatements.S_arxiv_2603_18802

-- Reduction arxiv-2603.18802.R2 of Simplest cubic fields with small class number
-- Credit: @adavidzh

namespace OMA.R_arxiv_2603_18802_R2

open OMA.S_arxiv_2603_18802

/-- Nonpositive parameters. -/
def H1 : Prop :=
  ∀ m : ℤ, m ≤ 0 → -1 ≤ m →
    (NumberField.classNumber (L m) = 1 ↔
      m ∈ ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911, 1259, 1283, 1598,
        2389, 7837, 12745, 263135, 506370} : Finset ℤ))

/-- Positive parameters. -/
def H2 : Prop :=
  ∀ m : ℤ, 0 < m → -1 ≤ m →
    (NumberField.classNumber (L m) = 1 ↔
      m ∈ ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911, 1259, 1283, 1598,
        2389, 7837, 12745, 263135, 506370} : Finset ℤ))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2603_18802.main := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 0
  · exact h1 m hle hm
  · exact h2 m (lt_of_not_ge hle) hm

end OMA.R_arxiv_2603_18802_R2
