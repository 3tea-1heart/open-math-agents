import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# An invariance criterion for extensible Banach spaces

Source: https://mathoverflow.net/questions/454335 (Onur Oktay)
Credit: @Polymath45

The question asks for an analogue of Johnson–Wong, allowing a suitable
replacement for the injective envelope. Use bounded scalar families on
the closed dual unit ball, an injective Banach space by coordinatewise
Hahn–Banach. For every isometric copy Y of X in this space, the criterion
is that each ambient endomorphism splits as F + G with F(Y) contained in
Y and G(Y) intersecting Y only at zero. No closure of G(Y) is taken.
Both summands are bounded and linear. No linear choice of summands as
a function of the original operator is required.
-/

namespace OMA.S_mo_454335

open scoped ENNReal

/-- Extension from each closed linear subspace with no uniform norm bound. -/
def Extensible (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ A : Submodule 𝕜 X, IsClosed (A : Set X) →
    ∀ h : A →L[𝕜] X, ∃ f : X →L[𝕜] X, ∀ a : A, f (a : X) = h a

/-- The ambient space ℓ∞ on the closed unit ball of the continuous dual. -/
abbrev Ambient (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  lp (fun _ : {f : StrongDual 𝕜 X // ‖f‖ ≤ 1} => 𝕜) ∞

/-- Every endomorphism is a sum of a map preserving the copy and one
whose image of the copy intersects it only at zero. -/
def Splitting {𝕜 : Type} [RCLike 𝕜] {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (j : X →ₗᵢ[𝕜] E) : Prop :=
  ∀ T : E →L[𝕜] E, ∃ F G : E →L[𝕜] E, T = F + G ∧
    (∀ x : X, F (j x) ∈ Set.range j) ∧ (∀ x y : X, G (j x) = j y → y = 0)

/-- Every real or complex Banach space has such a copy, and each copy tests extensibility. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X], Nonempty (X →ₗᵢ[𝕜] Ambient 𝕜 X) ∧
        ∀ j : X →ₗᵢ[𝕜] Ambient 𝕜 X, Extensible 𝕜 X ↔ Splitting j := by
  sorry

end OMA.S_mo_454335
