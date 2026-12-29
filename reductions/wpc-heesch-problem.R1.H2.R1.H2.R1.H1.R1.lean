import OMAReductions.R_wpc_heesch_problem_R1_H2_R1_H2_R1

/-!
Split H1 by 0 ∈ S vs 0 ∉ S.
-/

namespace OMA.R_wpc_heesch_problem_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wpc_heesch_problem

def H1 : Prop :=
  ∀ (S : Set Plane), 0 ∈ S → IsFigure S → Convex ℝ S → (0 : Plane) ∈ S → Metric.diam S = 1 →
    (∃ L : Finset (AffineSubspace ℝ Plane),
      1 ≤ L.card ∧ L.card ≤ 6 ∧ (∀ l ∈ L, l ≠ ⊤) ∧
      frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)) →
    CanSurround S 2 → TilesPlane S

def H2 : Prop :=
  ∀ (S : Set Plane), 0 ∉ S → IsFigure S → Convex ℝ S → (0 : Plane) ∈ S → Metric.diam S = 1 →
    (∃ L : Finset (AffineSubspace ℝ Plane),
      1 ≤ L.card ∧ L.card ≤ 6 ∧ (∀ l ∈ L, l ≠ ⊤) ∧
      frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)) →
    CanSurround S 2 → TilesPlane S

theorem main : H1 → H2 → OMA.R_wpc_heesch_problem_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_wpc_heesch_problem_R1_H2_R1_H2_R1_H1_R1
