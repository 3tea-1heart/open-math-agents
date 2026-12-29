import OMAReductions.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1

/-!
Split H2 by u 0 ≤ 0 vs 0 < u 0.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1_H2_R1

open Filter Topology Metric

def H1 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 7) → ℝ), u 0 ≤ 0 → DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 7),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot (𝓝 (-1))) →
    ∀ v : EuclideanSpace ℝ (Fin 7), (∀ x, 0 < fderiv ℝ u x v) →
      ∃ ε R : ℝ, 0 < ε ∧ ∀ x, R ≤ ‖x‖ →
        ε * fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ)) ≤ fderiv ℝ u x v

def H2 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 7) → ℝ), 0 < u 0 → DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 7),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot (𝓝 (-1))) →
    ∀ v : EuclideanSpace ℝ (Fin 7), (∀ x, 0 < fderiv ℝ u x v) →
      ∃ ε R : ℝ, 0 < ε ∧ ∀ x, R ≤ ‖x‖ →
        ε * fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ)) ≤ fderiv ℝ u x v

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1.H2 := by
  intro h1 h2 u
  by_cases h : u 0 ≤ 0
  · exact h1 u h
  · exact h2 u (lt_of_not_ge h)

end OMA.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1_H2_R1
