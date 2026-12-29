import OMAReductions.R_oeis_a343480_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a343480_R1_H1_R1

open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    OMA.S_oeis_a343480.normalizedCount OMA.S_oeis_a343480.GoodDistinct x ≤
      OMA.S_oeis_a343480.singularSeries / 2 + 1 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    OMA.S_oeis_a343480.normalizedCount OMA.S_oeis_a343480.GoodDistinct x ≤
      OMA.S_oeis_a343480.singularSeries / 2 + 1 / ((k + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a343480_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a343480_R1_H1_R1
