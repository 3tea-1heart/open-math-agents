-- corrects: mo-309548
import Mathlib

/-!
Source: https://mathoverflow.net/questions/309548

The explicit "in particular" question, including nonsymmetric reductive spaces.
We use the model vector space E as the tangent space at the identity.
-/

namespace OMA.S_mo_309548_c2

open scoped Manifold ContDiff

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (expG : E → G),
      -- Each ray is the one-parameter subgroup with initial velocity X.
      (∀ X : E, (∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => expG (t • X)) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight X)) →
    ∀ (𝔥 𝔪 : Submodule ℝ E),
      (∀ X : E, X ∈ 𝔥 ↔ ∀ t : ℝ, expG (t • X) ∈ H) →
      IsCompl 𝔥 𝔪 →
      (∀ h ∈ H, ∀ X ∈ 𝔪,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (1 : G) X ∈ 𝔪) →
      let σ : 𝔪 → G ⧸ H := fun X => QuotientGroup.mk (expG X.val)
      Function.Injective σ → Function.Surjective σ := by sorry

end OMA.S_mo_309548_c2
