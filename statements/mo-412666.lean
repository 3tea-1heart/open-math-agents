import Mathlib

/-!
# Unirationality of moduli of curves in char $p$

Source: https://mathoverflow.net/questions/412666
Credit: @SirMacke

Let `k` be an algebraic closure of `𝔽_p` and let `M_g` be the moduli space of (smooth, projective, connected) curves
of genus `g` over `k`. The question asks whether `M_g` is unirational for all sufficiently large `g`, that is, whether
there is a dominant rational map from some projective space `ℙ^N` over `k` to `M_g`. The map is not required to be
separable (for large `g` it cannot be, because `M_g` is of general type). `main` is the affirmative answer, for every
prime `p`; the source does not say which answer it expects.

Conventions.
* A family of curves of genus `g` over `T` is a proper morphism `X ⟶ T`, smooth of relative dimension one, whose
  geometric fibres are connected of genus `g`.
* The genus of a curve `C` over a field `K` is the dimension of `H¹(C, 𝒪_C)`. It is computed by the Čech complex of a
  cover of `C` by two affine open subsets `U` and `V`, as the dimension of `Γ(U ∩ V) / (Γ(U) + Γ(V))`.
* `M_g` is the coarse moduli space (Mumford, Geometric Invariant Theory, Definition 5.6): families over `T` have
  classifying morphisms `T ⟶ M_g`, compatible with base change; over an algebraically closed field this gives a
  bijection from isomorphism classes of curves to points of `M_g`; and `M_g` is universal among the `k`-schemes with
  such classifying morphisms. It is unique up to a unique isomorphism, and it exists for `g ≥ 2`.
-/

namespace OMA.S_mo_412666

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The restriction to `U` of the constant functions, for a scheme `C` over a field `K`. -/
noncomputable def constants {K : Type} [Field K] {C : Scheme.{0}} (π : C ⟶ Spec (CommRingCat.of K)) (U : C.Opens) :
    K →+* Γ(C, U) :=
  (π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

/-- The `K`-subspace `Γ(U) + Γ(V)` of `Γ(U ∩ V)`: the coboundaries of the Čech complex of the cover `{U, V}`. -/
noncomputable def coboundaries {K : Type} [Field K] {C : Scheme.{0}} (π : C ⟶ Spec (CommRingCat.of K))
    (U V : C.Opens) :
    letI := (constants π (U ⊓ V)).toAlgebra
    Submodule K Γ(C, U ⊓ V) :=
  letI := (constants π (U ⊓ V)).toAlgebra
  Submodule.span K (Set.range (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom ∪
    Set.range (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom)

/-- The curve `C` over the field `K` has genus `g`: `H¹(C, 𝒪_C)` has dimension `g` over `K`. -/
def HasGenus {K : Type} [Field K] {C : Scheme.{0}} (π : C ⟶ Spec (CommRingCat.of K)) (g : ℕ) : Prop :=
  ∃ U V : C.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
    letI := (constants π (U ⊓ V)).toAlgebra
    Module.rank K (Γ(C, U ⊓ V) ⧸ coboundaries π U V) = g

/-- `f : X ⟶ T` is a family of smooth proper connected curves of genus `g`. -/
structure IsCurveFamily (g : ℕ) {X T : Scheme.{0}} (f : X ⟶ T) : Prop where
  proper : IsProper f
  smooth : SmoothOfRelativeDimension 1 f
  connected : GeometricallyConnected f
  genus : ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ T), HasGenus (pullback.snd f t) g

/-- Classifying morphisms to the `k`-scheme `M` for families of curves of genus `g` over `k`-schemes, compatible with
base change (in particular, isomorphic families have the same classifying morphism). -/
structure Classifying (k : Type) [Field k] (g : ℕ) (M : Over (Spec (CommRingCat.of k))) where
  /-- The classifying morphism of a family. -/
  map : ∀ {T : Over (Spec (CommRingCat.of k))} {X : Scheme.{0}} (f : X ⟶ T.left), IsCurveFamily g f → (T ⟶ M)
  /-- Compatibility with base change. -/
  baseChange : ∀ {T T' : Over (Spec (CommRingCat.of k))} {X X' : Scheme.{0}} (f : X ⟶ T.left) (f' : X' ⟶ T'.left)
    (hf : IsCurveFamily g f) (hf' : IsCurveFamily g f') (u : T' ⟶ T) (v : X' ⟶ X),
    IsPullback v f' f u.left → map f' hf' = u ≫ map f hf

/-- `M`, with the classifying morphisms `c`, is the coarse moduli space of curves of genus `g` over `k`. -/
structure IsCoarseModuliSpace {k : Type} [Field k] {g : ℕ} {M : Over (Spec (CommRingCat.of k))}
    (c : Classifying k g M) : Prop where
  /-- Two curves over an algebraically closed field with the same classifying point are isomorphic. -/
  injective : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    {X X' : Scheme.{0}} (f : X ⟶ (Over.mk s).left) (f' : X' ⟶ (Over.mk s).left)
    (hf : IsCurveFamily g f) (hf' : IsCurveFamily g f'),
    c.map f hf = c.map f' hf' → ∃ e : X ≅ X', e.hom ≫ f' = f
  /-- Every point of `M` over an algebraically closed field is the classifying point of a curve. -/
  surjective : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (x : Over.mk s ⟶ M), ∃ (X : Scheme.{0}) (f : X ⟶ (Over.mk s).left) (hf : IsCurveFamily g f), c.map f hf = x
  /-- `M` is universal among the `k`-schemes with classifying morphisms. -/
  universal : ∀ (N : Over (Spec (CommRingCat.of k))) (d : Classifying k g N),
    ∃! χ : M ⟶ N, ∀ (T : Over (Spec (CommRingCat.of k))) (X : Scheme.{0}) (f : X ⟶ T.left) (hf : IsCurveFamily g f),
      d.map f hf = c.map f hf ≫ χ

/-- The projective space of dimension `N` over `k`, as a `k`-scheme. -/
noncomputable def projectiveSpace (k : Type) [Field k] (N : ℕ) : Over (Spec (CommRingCat.of k)) :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) := MvPolynomial.gradedAlgebra
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0))))

/-- The `k`-scheme `M` is unirational: for some `N` there is a dominant rational map over `k` from `ℙ^N` to `M`
(represented by a morphism on a dense open subscheme of `ℙ^N`). -/
def IsUnirational {k : Type} [Field k] (M : Over (Spec (CommRingCat.of k))) : Prop :=
  ∃ (N : ℕ) (φ : (projectiveSpace k N).left.PartialMap M.left),
    φ.hom ≫ M.hom = φ.domain.ι ≫ (projectiveSpace k N).hom ∧ IsDominant φ.hom

theorem main : ∀ (p : ℕ) [Fact p.Prime], ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g →
    ∃ (M : Over (Spec (CommRingCat.of (AlgebraicClosure (ZMod p)))))
      (c : Classifying (AlgebraicClosure (ZMod p)) g M), IsCoarseModuliSpace c ∧ IsUnirational M := by
  sorry

end OMA.S_mo_412666
