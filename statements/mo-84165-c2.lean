-- corrects: mo-84165
import Mathlib

/-!
# The quotient of the Fermat pencil of quintics by the fifth roots of unity

Source: https://mathoverflow.net/questions/84165
Credit: @yhay81

**The question.** Let `𝒳` be the pencil of quintics `z₀⁵ + ⋯ + z₄⁵ = 5ψ z₀z₁z₂z₃z₄` in `ℙ⁴ × 𝔸¹`
(the post prints the opposite sign, see below). A fifth root of unity `α` acts by
`([z₀ : z₁ : ⋯ : z₄], ψ) ↦ ([α⁻¹z₀ : z₁ : ⋯ : z₄], αψ)`, and this action is free on `𝒳` minus its zero fibre.
"We should therefore be able to take a quotient family
`𝒳/μ₅ → 𝔸¹ ∖ 0`, which will be smooth away from `1`." The first numbered list of the post then asks:
(1) Does this work? (2) Is there a more concrete description of this family, in terms of an equation for
some pencil?

This file states the positive answer to both. The quotient is the pencil `𝒴` with parameter `l = ψ⁵ ≠ 0`
and equation `l⁻¹w₀⁵ + w₁⁵ + w₂⁵ + w₃⁵ + w₄⁵ = 5w₀w₁w₂w₃w₄`, and the quotient map is
`([z₀ : z₁ : ⋯ : z₄], ψ) ↦ ([ψz₀ : z₁ : ⋯ : z₄], ψ⁵)`. The equation and the substitution are those of the
comment on the question, which does not discuss the invariant rings or the smoothness. The statement has
three parts.

* Points. `μ₅` acts freely on `𝒳` over `ψ ≠ 0`, the map above sends `𝒳` onto `𝒴`, and two points of
  `𝒳` have the same image exactly when they lie in one `μ₅`-orbit.
* Equations. Over the base `𝔸¹ ∖ 0 = Spec ℂ[T, T⁻¹]`, the families are `Proj` of the graded rings
  `ℂ[T, T⁻¹][X₀, …, X₄] / (quintic)`. The substitution `T ↦ T⁵`, `X₀ ↦ T X₀` induces an injective map
  from the ring of `𝒴` to the ring of `𝒳`, and its image is exactly the ring of `μ₅`-invariants. So
  `𝒴` is the quotient `𝒳/μ₅` as a family of varieties, and not only as a set of points.
* Smoothness. For `l ≠ 0`, the fibre of `𝒴` at `l` is a smooth quintic if and only if `l ≠ 1`. A point
  of a projective hypersurface with coordinates `z` is singular when the form and all its partial
  derivatives vanish at `z`.

**Sign.** The post writes the pencil as `∑ zᵢ⁵ + 5ψ ∏ zᵢ = 0` and says that it is smooth for `ψ⁵ ≠ 1`. With
the plus sign this fails at `ψ = -1`, `z = (1,1,1,1,1)`. The usual sign, which is also the sign of the
comment, is used here; it differs from the post by `ψ ↦ -ψ` and agrees with "smooth away from `1`".

**What was wrong before.** The former edition stated only the background remark on the smoothness of the
pencil in `ψ`, with the sign as printed (so it was false), and nothing about the quotient
or the mirror family.

**Not covered.** The title question, the mirror family itself, is the subject of the last part of the post
and of its second numbered list: a further fibrewise quotient, a simultaneous crepant resolution over the
coordinate `ψ⁵`, and a concrete family of mirror quintics smooth over `𝔸¹ ∖ {0, 1}`, for example in a
toric variety. This edition does not state or answer it; it settles only the first numbered list, on the
quotient family from which the post then builds the mirror family.
-/

namespace OMA.S_mo_84165_c2

open MvPolynomial
open scoped LinearAlgebra.Projectivization LaurentPolynomial

/-- The homogeneous coordinate ring `ℂ[T, T⁻¹][X₀, …, X₄]` of `ℙ⁴` over the base `𝔸¹ ∖ 0`. -/
abbrev P := MvPolynomial (Fin 5) ℂ[T;T⁻¹]

/-- The equation `X₀⁵ + ⋯ + X₄⁵ - 5T X₀X₁X₂X₃X₄` of the Fermat pencil `𝒳`; here `T` is `ψ`. -/
noncomputable def F : P :=
  ∑ i, X i ^ 5 - 5 * C (LaurentPolynomial.T 1) * ∏ i, X i

/-- The equation `T⁻¹X₀⁵ + X₁⁵ + ⋯ + X₄⁵ - 5X₀X₁X₂X₃X₄` of the pencil `𝒴`; here `T` is `l = ψ⁵`. -/
noncomputable def G : P :=
  C (LaurentPolynomial.T (-1)) * X 0 ^ 5 + ∑ i : Fin 4, X i.succ ^ 5 - 5 * ∏ i, X i

/-- The fibre of the equation `H` at the point `l ≠ 0` of the base: put `T = l`. -/
noncomputable def fibre (H : P) (l : ℂˣ) : MvPolynomial (Fin 5) ℂ :=
  map (LaurentPolynomial.eval₂ (RingHom.id ℂ) l) H

/-- The complex points of the family in `ℙ⁴ × (𝔸¹ ∖ 0)` with the homogeneous equation `H`. -/
def points (H : P) : Set (ℙ ℂ (Fin 5 → ℂ) × ℂˣ) :=
  {p | eval p.1.rep (fibre H p.2) = 0}

/-- The linear automorphism `(z₀, z₁, …, z₄) ↦ (u z₀, z₁, …, z₄)` of `ℂ⁵`. -/
noncomputable def scale (u : ℂˣ) : (Fin 5 → ℂ) ≃ₗ[ℂ] (Fin 5 → ℂ) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (if i = 0 then u else 1)

/-- The map `[z₀ : z₁ : ⋯ : z₄] ↦ [u z₀ : z₁ : ⋯ : z₄]` of `ℙ⁴`. -/
noncomputable def scaleP (u : ℂˣ) : ℙ ℂ (Fin 5 → ℂ) → ℙ ℂ (Fin 5 → ℂ) :=
  Projectivization.map (scale u).toLinearMap (scale u).injective

/-- The action `([z₀ : z₁ : ⋯ : z₄], ψ) ↦ ([α⁻¹z₀ : z₁ : ⋯ : z₄], αψ)` of the question. -/
noncomputable def act (α : ℂˣ) (p : ℙ ℂ (Fin 5 → ℂ) × ℂˣ) : ℙ ℂ (Fin 5 → ℂ) × ℂˣ :=
  (scaleP α⁻¹ p.1, α * p.2)

/-- The quotient map `([z₀ : z₁ : ⋯ : z₄], ψ) ↦ ([ψz₀ : z₁ : ⋯ : z₄], ψ⁵)`. -/
noncomputable def quot (p : ℙ ℂ (Fin 5 → ℂ) × ℂˣ) : ℙ ℂ (Fin 5 → ℂ) × ℂˣ :=
  (scaleP p.2 p.1, p.2 ^ 5)

/-- `T` as a unit of `ℂ[T, T⁻¹]`. -/
noncomputable def Tu : ℂ[T;T⁻¹]ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; rfl, by rw [← LaurentPolynomial.T_add]; rfl⟩

/-- The `ℂ`-algebra substitution `T ↦ u`, `X₀ ↦ v X₀`, `Xᵢ ↦ Xᵢ` for `i ≠ 0`. -/
noncomputable def subst (u : ℂ[T;T⁻¹]ˣ) (v : ℂ[T;T⁻¹]) : P →+* P :=
  eval₂Hom (C.comp (LaurentPolynomial.eval₂ LaurentPolynomial.C u))
    fun i => if i = 0 then C v * X 0 else X i

/-- The action of `α` on equations (composition with `act α`): `T ↦ αT`, `X₀ ↦ α⁻¹X₀`. -/
noncomputable def actRing (α : ℂˣ) : P →+* P :=
  subst (Units.map LaurentPolynomial.C.toMonoidHom α * Tu) (LaurentPolynomial.C (α⁻¹ : ℂˣ))

/-- Composition of equations with the quotient map `quot`: `T ↦ T⁵`, `X₀ ↦ T X₀`. -/
noncomputable def quotRing : P →+* P :=
  subst (Tu ^ 5) (LaurentPolynomial.T 1)

/-- The pencil `𝒴` with equation `G` is the quotient of the Fermat pencil `𝒳` (over `ψ ≠ 0`) by the free
action of `μ₅`, on points and on coordinate rings, and its fibre at `l ≠ 0` is smooth iff `l ≠ 1`. -/
theorem main :
    -- `μ₅` acts freely on the points of the Fermat pencil over `ψ ≠ 0`
    (∀ α ∈ rootsOfUnity 5 ℂ, ∀ p ∈ points F, act α p ∈ points F ∧ (act α p = p → α = 1)) ∧
    -- `quot` maps `𝒳` onto `𝒴`, and its fibres are the `μ₅`-orbits
    quot '' points F = points G ∧
    (∀ p ∈ points F, ∀ q ∈ points F, quot p = quot q ↔ ∃ α ∈ rootsOfUnity 5 ℂ, act α p = q) ∧
    -- `μ₅` acts on the coordinate ring `P / (F)` of `𝒳`
    (∀ α ∈ rootsOfUnity 5 ℂ, actRing α F = F) ∧
    -- `quotRing` induces an injective ring homomorphism `P / (G) → P / (F)`
    (∀ a : P, quotRing a ∈ Ideal.span {F} ↔ a ∈ Ideal.span {G}) ∧
    -- whose image is the ring of `μ₅`-invariants of `P / (F)`
    (∀ b : P, (∀ α ∈ rootsOfUnity 5 ℂ, actRing α b - b ∈ Ideal.span {F}) ↔
      ∃ a : P, b - quotRing a ∈ Ideal.span {F}) ∧
    -- the fibre of `𝒴` at `l ≠ 0` is a smooth quintic if and only if `l ≠ 1`
    ∀ l : ℂˣ, (∀ z : Fin 5 → ℂ, z ≠ 0 → eval z (fibre G l) = 0 →
      ∃ i, eval z (pderiv i (fibre G l)) ≠ 0) ↔ l ≠ 1 := by
  sorry

end OMA.S_mo_84165_c2
