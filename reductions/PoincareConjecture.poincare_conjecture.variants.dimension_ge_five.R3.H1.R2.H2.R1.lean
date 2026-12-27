import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2_H2_R1

open Set Metric Topology MeasureTheory
open scoped ContinuousMap

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
    ∃ p : M, ∀ v : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ↥(({p} : Set M)ᶜ)),
      v.Nullhomotopic

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
    ∃ p : M, ∀ v : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ↥(({p} : Set M)ᶜ)),
      v.Nullhomotopic

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2_H2_R1
