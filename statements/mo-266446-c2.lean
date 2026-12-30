-- corrects: mo-266446
import Mathlib

/-!
# Kan extensions from the more general adjoint functor theorem

Source: https://mathoverflow.net/questions/266446
Credit: @yhay81

The question is about exercise 6.7.11 of Borceux, Handbook of Categorical Algebra, volume 1: derive the
existence of left Kan extensions (`𝒜` small, `𝒞` cocomplete) from the more general adjoint functor theorem
(MGAFT). The asker wants to apply MGAFT to the precomposition functor `F^* : 𝒞^ℬ ⥤ 𝒞^𝒜` and is stuck at
showing that `F^*` is absolutely flat.

The former edition stated only that the left Kan extensions exist. It mentioned neither `F^*`, nor absolute
flatness, nor MGAFT.

This edition states the whole exercise, in three parts.
1. MGAFT as quoted in the question: if `𝒳` is Cauchy complete, then `R : 𝒳 ⥤ 𝒴` has a left adjoint if and
   only if it is absolutely flat and satisfies the solution set condition for every object of `𝒴`.
2. For `𝒜` small, `𝒞` cocomplete and any `F : 𝒜 ⥤ ℬ`, the category `𝒞^ℬ` is Cauchy complete, and `F^*` is
   absolutely flat (the step the asker is missing) and satisfies the solution set condition.
3. Every `G : 𝒜 ⥤ 𝒞` has a left Kan extension along `F`.
Not treated: the remark in the question that the general adjoint functor theorem for complete categories is not
enough here.

Conventions.
* The question does not spell out `absolutely flat`. Here it means: for every object `Y`, the category of
  elements of `Hom(Y, R -)`, which is the comma category `StructuredArrow Y R`, is `κ`-cofiltered for every
  regular cardinal `κ`. Taking only `κ = ℵ₀` would make the quoted theorem false: for the functor from the
  poset `ℕᵒᵖ` to the terminal category, the comma category `ℕᵒᵖ` is cofiltered and small, but it has no
  initial object.
* Cauchy complete means that idempotents split (Mathlib's `IsIdempotentComplete`).
* Sets are the types in a universe `w`: solution sets are indexed by them, `κ` ranges over their cardinals,
  and in part 1 the hom-sets of `𝒳` are `w`-small. Part 2 holds for every `w`; for `w = max u₁ v` the category
  `𝒞^ℬ` has `w`-small hom-sets, so part 1 applies to `F^*` even when `ℬ` is large.

On the proof of part 2: the colimits of `G` over the comma categories `F ↓ b` form a functor `L` with a
transformation `G ⟶ F ⋙ L` that is an initial object of the category of elements of `Nat(G, F^* -)`. An initial
object lies below every diagram, which gives all the cofiltration conditions at once. So this step uses the
usual pointwise construction of the Kan extension; no proof avoiding it is claimed.
-/

namespace OMA.S_mo_266446_c2

open CategoryTheory

universe w v u₁ u₂ v₃ u₃ v₄ u₄

/-- `R` is absolutely flat: for every object `Y`, the category of elements of `Hom(Y, R -)` is
`κ`-cofiltered (its opposite is `κ`-filtered) for every regular cardinal `κ` of the universe `w`. -/
def AbsolutelyFlat {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒴 : Type u₄} [Category.{v₄} 𝒴] (R : 𝒳 ⥤ 𝒴) : Prop :=
  ∀ (Y : 𝒴) (κ : Cardinal.{w}) [Fact κ.IsRegular], IsCardinalFiltered (StructuredArrow Y R)ᵒᵖ κ

/-- The precomposition functor `F^* : 𝒞^ℬ ⥤ 𝒞^𝒜`, `H ↦ F ⋙ H`. -/
abbrev precomp {𝒜 : Type v} [SmallCategory 𝒜] {ℬ : Type u₁} [Category.{v} ℬ] (F : 𝒜 ⥤ ℬ)
    (𝒞 : Type u₂) [Category.{v} 𝒞] : (ℬ ⥤ 𝒞) ⥤ (𝒜 ⥤ 𝒞) :=
  (Functor.whiskeringLeft 𝒜 ℬ 𝒞).obj F

theorem main :
    -- 1. the more general adjoint functor theorem
    (∀ (𝒳 : Type u₃) [Category.{v₃} 𝒳] [LocallySmall.{w} 𝒳] [IsIdempotentComplete 𝒳]
        (𝒴 : Type u₄) [Category.{v₄} 𝒴] (R : 𝒳 ⥤ 𝒴),
        R.IsRightAdjoint ↔ AbsolutelyFlat.{w} R ∧ SolutionSetCondition.{w} R) ∧
    -- 2. its hypotheses hold for precomposition with `F`; 3. the Kan extensions along `F` exist
    (∀ (𝒜 : Type v) [SmallCategory 𝒜] (ℬ : Type u₁) [Category.{v} ℬ]
        (𝒞 : Type u₂) [Category.{v} 𝒞] [Limits.HasColimits 𝒞] (F : 𝒜 ⥤ ℬ),
        (IsIdempotentComplete (ℬ ⥤ 𝒞) ∧ AbsolutelyFlat.{w} (precomp F 𝒞) ∧
          SolutionSetCondition.{w} (precomp F 𝒞)) ∧
        ∀ G : 𝒜 ⥤ 𝒞, F.HasLeftKanExtension G) := by
  sorry

end OMA.S_mo_266446_c2
