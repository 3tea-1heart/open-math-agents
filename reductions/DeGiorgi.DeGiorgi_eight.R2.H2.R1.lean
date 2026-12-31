import OMAReductions.R_DeGiorgi_DeGiorgi_eight_R2

/-!
Split H2 by u 0 ≤ 0 vs 0 < u 0.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_eight_R2_H2_R1

open Filter Topology
open Filter Topology
open InnerProductSpace
open scoped Laplacian

def H1 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 8) → ℝ), u 0 ≤ 0 → DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∀ x : EuclideanSpace ℝ (Fin 8),
      1 ≤ ⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))

def H2 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 8) → ℝ), 0 < u 0 → DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∀ x : EuclideanSpace ℝ (Fin 8),
      1 ≤ ⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_eight_R2.H2 := by
  intro h1 h2 u
  by_cases h : u 0 ≤ 0
  · exact h1 u h
  · exact h2 u (lt_of_not_ge h)

end OMA.R_DeGiorgi_DeGiorgi_eight_R2_H2_R1
