import OMAReductions.R_oeis_a243700_R1

/-!
Split H4 at a 0 = 300.
-/

namespace OMA.R_oeis_a243700_R1_H4_R1

open OMA.S_oeis_a243700 Filter
open scoped Topology

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA243700 a → ∀ᶠ n : ℕ in atTop,
    9/10 ≤ (a n : ℝ)/n ∧ (a n : ℝ)/n ≤ 37/10

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA243700 a → ∀ᶠ n : ℕ in atTop,
    9/10 ≤ (a n : ℝ)/n ∧ (a n : ℝ)/n ≤ 37/10

theorem main : H1 → H2 → OMA.R_oeis_a243700_R1.H4 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a243700_R1_H4_R1
