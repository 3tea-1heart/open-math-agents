import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R2_H1_R1

open PoincareConjecture OpenPartialHomeomorph
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n > 4 → n ∉ SmoothTrueValues → n % 4 = 3 → ¬ SmoothConjectureFor.{0} n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n > 4 → n ∉ SmoothTrueValues → n % 4 = 3 → ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R2.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R2_H1_R1
