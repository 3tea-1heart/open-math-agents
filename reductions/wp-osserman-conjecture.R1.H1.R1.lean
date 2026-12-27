import OMAReductions.R_wp_osserman_conjecture_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_wp_osserman_conjecture_R1_H1_R1

open Manifold OMA.S_wp_osserman_conjecture
open scoped Manifold ContDiff BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    2 ≤ n →
    n ≠ 16 →
    ∀ g : SmoothMetric n M,
      ¬ IsFlat g →
      (¬ ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ i j b : Fin n,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) →
      (∃ P : Polynomial ℝ,
        P.Monic ∧
        P.natDegree = n ∧
        P.eval 0 = 0 ∧
        ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ u : Model n,
          (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
            (jacobi (chartMetric g p) x u).charpoly = P) →
      LocallyRankOneSymmetric g

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    2 ≤ n →
    n ≠ 16 →
    ∀ g : SmoothMetric n M,
      ¬ IsFlat g →
      (¬ ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ i j b : Fin n,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) →
      (∃ P : Polynomial ℝ,
        P.Monic ∧
        P.natDegree = n ∧
        P.eval 0 = 0 ∧
        ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ u : Model n,
          (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
            (jacobi (chartMetric g p) x u).charpoly = P) →
      LocallyRankOneSymmetric g

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_osserman_conjecture_R1_H1_R1
