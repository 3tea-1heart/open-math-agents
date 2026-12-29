-- corrects: mo-474509
import Mathlib

/-!
# No isometric Schröder-Bernstein theorem for injective Banach spaces

Source: https://mathoverflow.net/questions/474509
Credit: @yhay81

The source asks two questions.
Q: if `X`, `Y` are injective Banach spaces, each with a linear isometry into the other, is there a
surjective isometry `X → Y`?
Q*: if two compact Hausdorff extremally disconnected spaces admit continuous surjections onto each
other in both directions, are they homeomorphic?
The edit of the source reports that the answer is negative. This edition states the negative answer to
both questions. The former edition was the Schröder-Bernstein theorem for sets and contained no
Banach space.

Conventions. `Injective` is meant in the isometric sense: bounded operators into the space extend from
a Banach space to any larger one with the same norm; by the source these are spaces `C(M)`. The source
does not name the scalar field, so Q is answered for the real and for the complex field (`RCLike`).
The surjective isometry in Q is not required to be linear, so its absence also excludes a linear one.

The counterexample in the source is `ℓ^∞` and `C(M₀)`, with `M₀` the Gleason cover of the Cantor set;
a comment of Bill Johnson gives the pair `ℓ^∞` and `L^∞(0,1)`.
-/

namespace OMA.S_mo_474509_c2

/-- `X` is an injective Banach space over `𝕜`: every bounded operator `T : E → X` extends along every
linear isometry `i : E → F` of Banach spaces to a bounded operator `F → X` of the same norm. -/
def IsInjectiveBanach (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (i : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] X),
    ∃ S : F →L[𝕜] X, (∀ e : E, S (i e) = T e) ∧ ‖S‖ = ‖T‖

theorem main :
    (∀ (𝕜 : Type) [RCLike 𝕜],
      ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
          [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
          IsInjectiveBanach 𝕜 X → IsInjectiveBanach 𝕜 Y →
          Nonempty (X →ₗᵢ[𝕜] Y) → Nonempty (Y →ₗᵢ[𝕜] X) →
          ∃ f : X → Y, Isometry f ∧ Function.Surjective f) ∧
    ¬ ∀ (M N : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M] [ExtremallyDisconnected M]
        [TopologicalSpace N] [CompactSpace N] [T2Space N] [ExtremallyDisconnected N],
        (∃ f : M → N, Continuous f ∧ Function.Surjective f) →
        (∃ g : N → M, Continuous g ∧ Function.Surjective g) →
        Nonempty (M ≃ₜ N) := by
  sorry

end OMA.S_mo_474509_c2
