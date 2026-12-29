-- corrects: mo-307279
import Mathlib

/-!
# The structure sheaf of a quotient of the plane splits off the pushforward

Source: https://mathoverflow.net/questions/307279
Credit: @yhay81

The source takes a quotient surface singularity `f : ℂ² → ℂ²/G` and asks which properties `G`
should have such that `f_* 𝒪_{ℂ²}` contains a direct summand isomorphic to `𝒪_{ℂ²/G}`.

Answer stated here: every finite `G` has this property, with no further condition. For every finite
group `G` acting on `ℂ[x, y]` by `ℂ`-algebra automorphisms there is an `𝒪_{ℂ²/G}`-module `N` with
`f_* 𝒪_{ℂ²} ≅ 𝒪_{ℂ²/G} ⊞ N`.

Conventions. We work with schemes: `ℂ²` is `Spec ℂ[x, y]`, `ℂ²/G` is `Spec` of the ring of
invariants `ℂ[x, y]^G`, and `f` is the morphism given by the inclusion of the invariants. The
isomorphism is one of sheaves of modules on `ℂ²/G`. `G` is finite, as for a quotient singularity,
and an action of `G` on `ℂ²` is given by the induced action on the coordinate ring. Linear actions of finite subgroups of `GL₂(ℂ)` are included, and `ℂ²/G` is allowed to be smooth.

The former edition stated only that averaging is a linear projection of a complex representation
onto its invariant vectors; it contained no quotient, no pushforward and no structure sheaf.

The answer and the idea of the proof (averaging, the Reynolds operator) are in the comment by
Jason Starr under the question.
-/

namespace OMA.S_mo_307279_c2

open AlgebraicGeometry CategoryTheory Limits

/-- The coordinate ring `ℂ[x, y]` of the plane. -/
abbrev Poly : Type := MvPolynomial (Fin 2) ℂ

/-- The plane `ℂ²` as a scheme. -/
noncomputable abbrev plane : Scheme.{0} := Spec (.of Poly)

section
variable (G : Type) [Group G] [MulSemiringAction G Poly] [SMulCommClass G ℂ Poly]

/-- The quotient `ℂ²/G`, the spectrum of the ring of invariants `ℂ[x, y]^G`. -/
noncomputable abbrev quotient : Scheme.{0} := Spec (.of (FixedPoints.subalgebra ℂ Poly G))

/-- The quotient morphism `f : ℂ² → ℂ²/G`, given by the inclusion `ℂ[x, y]^G ⊆ ℂ[x, y]`. -/
noncomputable abbrev quotientMap : plane ⟶ quotient G :=
  Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra ℂ Poly G) Poly))

end

/-- The structure sheaf `𝒪_X` as a sheaf of modules over itself. -/
noncomputable abbrev structureSheaf (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

theorem main : ∀ (G : Type) [Group G] [Finite G] [MulSemiringAction G Poly]
    [SMulCommClass G ℂ Poly],
    ∃ N : (quotient G).Modules,
      Nonempty ((Scheme.Modules.pushforward (quotientMap G)).obj (structureSheaf plane) ≅
        structureSheaf (quotient G) ⊞ N) := by
  sorry

end OMA.S_mo_307279_c2
