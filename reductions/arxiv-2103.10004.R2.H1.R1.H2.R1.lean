import OMAReductions.R_arxiv_2103_10004_R2_H1_R1

/-!
Split H2 by 0 ∈ K vs 0 ∉ K.
-/

namespace OMA.R_arxiv_2103_10004_R2_H1_R1_H2_R1

open scoped Pointwise
open Set Metric

def H1 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 3))), 0 ∈ K → Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ K →
    (¬ ∀ x ∈ K, -x ∈ K) →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin 3)),
      V.card ≤ 8 ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin 3)), D.card ≤ 8 ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

def H2 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 3))), 0 ∉ K → Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ K →
    (¬ ∀ x ∈ K, -x ∈ K) →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin 3)),
      V.card ≤ 8 ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin 3)), D.card ≤ 8 ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

theorem main : H1 → H2 → OMA.R_arxiv_2103_10004_R2_H1_R1.H2 := by
  intro h1 h2 K
  by_cases h : 0 ∈ K
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_arxiv_2103_10004_R2_H1_R1_H2_R1
