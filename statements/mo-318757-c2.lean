-- corrects: mo-318757
import Mathlib

/-!
# Functions vanishing non-degenerately on a totally real submanifold are strictly plurisubharmonic

Source: https://mathoverflow.net/questions/318757
Credit: @yhay81

The question asks about the following claim, quoted there from a paper. Let `S` be a totally real
submanifold of a compact almost complex manifold `(X, J)`, and let `ρ ≥ 0` be a function near `S`
that vanishes on `S` and is non-degenerate transversally to `S`. Then `ρ` is strictly
`J`-plurisubharmonic in a neighbourhood of `S`. The theorem below states this claim.

The former edition states only a fact of linear algebra at one point of `S`. It has no manifold, no
`dd^J ρ` and no neighbourhood of `S`.

Conventions.
* As in the source, `d^J ρ = -dρ ∘ J`, and `ρ` is strictly `J`-plurisubharmonic where
  `dd^J ρ (v, J v) > 0` for all tangent vectors `v ≠ 0`.
* `X` is a smooth manifold without boundary and of finite dimension, and `J` is a smooth field of
  endomorphisms of the tangent spaces with `J ^ 2 = -1`. Neither compactness nor the Hausdorff
  property of `X` is assumed, so the compact case of the source is included.
* `S` is the image of a smooth embedding `ι` of a manifold without boundary, and totally real means `T S ∩ J (T S) = 0`.
* `ρ` is of class `C^2` on an open set `U` that contains `S`. The asker says in a comment that `ρ`
  should be at least `C^2`.
* The source does not define `non-degenerate`. In a later comment the asker reads it as
  `ρ = |y|^2 + O(|y|^3)` in suitable coordinates, with `y` transversal to `S`. Here it means that at
  each point of `S` the kernel of the Hessian of `ρ` is contained in the tangent space of `S`.
  (On `S` the differential of `ρ` is zero, because `ρ` has a minimum there.) In the comments
  Alexandre Eremenko disputes the claim, and the weaker condition `ρ = O(|y|^2)` is discussed; that
  weaker condition is not the one used here.

Argument: at a point of `S` one has `dd^J ρ (v, J v) = Hess ρ (v, v) + Hess ρ (J v, J v)`, which is
positive for `v ≠ 0` because `S` is totally real. Continuity gives a neighbourhood. In the last
comment the asker argues in a similar way for `S = ℝ^n` with the standard complex structure.

The asker also mentions that no reference for the claim was found; that is not treated here.
-/

namespace OMA.S_mo_318757_c2

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- The exterior derivative `dα (v, w)` at `x` of a 1-form `α` on `X`: pull `α` back to the model
space by the inverse of the chart at `x`, and take Mathlib's exterior derivative there. -/
noncomputable def extDerivOneForm (α : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (x : X)
    (v w : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  extDeriv (fun y : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      ((α ((extChartAt 𝓘(ℝ, E) x).symm y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y)))
    (extChartAt 𝓘(ℝ, E) x x)
    ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x w]

/-- The 1-form `d^J ρ = -dρ ∘ J`. -/
noncomputable def dJ (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (ρ : X → ℝ) (x : X) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  -(mvfderiv 𝓘(ℝ, E) ρ x).comp (J x)

/-- `dd^J ρ (v, J v) > 0` for all nonzero tangent vectors `v` at `x`. -/
def StrictlyPshAt (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (ρ : X → ℝ) (x : X) : Prop :=
  ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < extDerivOneForm (dJ J ρ) x v (J x v)

/-- The Hessian of `ρ` at `x` in the chart at `x`. It is only used at critical points of `ρ`, where
it does not depend on the chart. -/
noncomputable def hessian (ρ : X → ℝ) (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  fderiv ℝ (fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) x).symm)) (extChartAt 𝓘(ℝ, E) x x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x v)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x w)

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Type*) [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) ∞ S]
    -- the almost complex structure
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x)) →
    (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J x (J x v) = -v) →
    -- the totally real submanifold
    ∀ ι : S → X, Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι →
    (∀ (s : S) (v : TangentSpace 𝓘(ℝ, E) (ι s)),
      v ∈ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι s).range →
      J (ι s) v ∈ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι s).range → v = 0) →
    -- the function
    ∀ (U : Set X) (ρ : X → ℝ), IsOpen U → Set.range ι ⊆ U →
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ρ U →
    (∀ x ∈ U, 0 ≤ ρ x) → (∀ s, ρ (ι s) = 0) →
    (∀ (s : S) (v : TangentSpace 𝓘(ℝ, E) (ι s)), (∀ w, hessian ρ (ι s) v w = 0) →
      v ∈ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι s).range) →
    ∃ W : Set X, IsOpen W ∧ Set.range ι ⊆ W ∧ W ⊆ U ∧ ∀ x ∈ W, StrictlyPshAt J ρ x := by
  sorry

end OMA.S_mo_318757_c2
