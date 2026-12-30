import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1

/-!
Split H2 by ‖u₀ 0‖ ≤ 1 vs 1 < ‖u₀ 0‖.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1_H2_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry Filter Topology
open scoped Laplacian

def H1 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), ‖u₀ 0‖ ≤ 1 → InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      (∀ a : ℝ³, a ≠ 0 → ∃ x : ℝ³, ∃ t ∈ Ico 0 T, ⟪a, gradient (p · t) x⟫_ℝ ≠ 0) →
      ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

def H2 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), 1 < ‖u₀ 0‖ → InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      (∀ a : ℝ³, a ≠ 0 → ∃ x : ℝ³, ∃ t ∈ Ico 0 T, ⟪a, gradient (p · t) x⟫_ℝ ≠ 0) →
      ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u₀
  by_cases h : ‖u₀ 0‖ ≤ 1
  · exact h1 u₀ h
  · exact h2 u₀ (lt_of_not_ge h)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1_H2_R1
