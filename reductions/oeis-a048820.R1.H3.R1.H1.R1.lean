import OMAReductions.R_oeis_a048820_R1_H3_R1

/-!
Split H1 by f 1 ≤ 1 vs 1 < f 1.
-/

namespace OMA.R_oeis_a048820_R1_H3_R1_H1_R1

open Set OMA.S_oeis_a048820

def H1 : Prop :=
  ∀ (f : ℝ → ℝ), f 1 ≤ 1 → IsMinkowskiQuestionMark f →
    ∀ x ∈ Ioo (5 / 12 : ℝ) (3 / 7), ∀ y ∈ Ioo (5 / 12 : ℝ) (3 / 7),
      x < y → f x - x < f y - y

def H2 : Prop :=
  ∀ (f : ℝ → ℝ), 1 < f 1 → IsMinkowskiQuestionMark f →
    ∀ x ∈ Ioo (5 / 12 : ℝ) (3 / 7), ∀ y ∈ Ioo (5 / 12 : ℝ) (3 / 7),
      x < y → f x - x < f y - y

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R1.H1 := by
  intro h1 h2 f
  by_cases h : f 1 ≤ 1
  · exact h1 f h
  · exact h2 f (lt_of_not_ge h)

end OMA.R_oeis_a048820_R1_H3_R1_H1_R1
