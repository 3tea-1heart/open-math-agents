import Mathlib

/-!
# A piecewise smooth Schoenflies question on the two-sphere

Source: https://mathoverflow.net/questions/196071 (Nautilus)
Credit: @YutaViriato

Smoothness is a property of the curve as a subset of the sphere. A change of
speed in a parametrization should not introduce exceptional points.
-/

namespace OMA.S_mo_196071

open scoped Manifold ContDiff

abbrev Sphere₂ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A neighbourhood of the point in the curve is a regular smooth arc. -/
def SmoothPoint (C : Set Sphere₂) (x : Sphere₂) : Prop :=
  ∃ (U : Set Sphere₂) (γ : ℝ → Sphere₂),
    IsOpen U ∧ x ∈ U ∧ γ 0 = x ∧
    γ '' Set.Ioo (-1) 1 = C ∩ U ∧
    Topology.IsEmbedding (fun t : Set.Ioo (-1 : ℝ) 1 => γ t) ∧
    ContDiffOn ℝ ∞ (fun t => (γ t).val) (Set.Ioo (-1) 1) ∧
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun s => (γ s).val) t ≠ 0

def singularPoints (C : Set Sphere₂) : Set Sphere₂ :=
  {x ∈ C | ¬ SmoothPoint C x}

/-- On the unit sphere, zero third coordinate is equivalent to x² + y² = 1. -/
def equator : Set Sphere₂ := {x | x.val 2 = 0}

theorem main :
    ∀ C : Set Sphere₂, Nonempty (Circle ≃ₜ C) → (singularPoints C).Finite →
      ∃ h : Sphere₂ ≃ₜ Sphere₂, h '' C = equator ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ h (singularPoints C)ᶜ ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ h.symm (h '' singularPoints C)ᶜ := by
  sorry

end OMA.S_mo_196071
