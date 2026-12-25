import Mathlib

/-!
# Flops connect minimal models of algebraic spaces?

Source: https://mathoverflow.net/questions/473554
Credit: @SirMacke

Question: let `X'` be a Moishezon manifold with trivial canonical class and `X` a projective minimal
model birational to it. Is every birational map from `X` to `X'` a composition of flops?

Conventions.
* By Artin, Moishezon manifolds are the smooth proper algebraic spaces over `ℂ`. An algebraic space
  is an etale sheaf on schemes with an etale surjective chart by a scheme.
* A projective minimal model is a normal projective variety with `ℚ`-factorial terminal singularities
  and nef canonical class. Since it is birational to `X'`, which is smooth with trivial canonical
  class, it is isomorphic to `X'` in codimension one, so its canonical class is trivial. Therefore
  terminality is stated with a nowhere vanishing top form and nefness is not a separate hypothesis.
* Flops are as in Kollár and Mori, Birational geometry of algebraic varieties, Definition 6.10: small
  proper birational maps `F ⟶ Z ⟵ F'` to a normal algebraic space and one divisor `D` on `F` with
  `-D` ample over `Z` whose strict transform is ample over `Z`. The canonical class has to be
  numerically trivial over `Z`; here it is trivial, because all spaces in the chain are isomorphic
  to `X'` in codimension one. The spaces in the chain are proper normal algebraic spaces. They are not
  assumed to be schemes, projective or `ℚ`-factorial, and the relative Picard number is arbitrary.
* A birational map is given by a nonempty common open subscheme `W`. It is a composition of flops
  when it agrees with one on a nonempty open subscheme of `W`.
-/

namespace OMA.S_mo_473554

open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped KaehlerDifferential

noncomputable section

/-- The base `Spec ℂ`. -/
abbrev Sp : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- Presheaves of sets on schemes over `Spec ℂ`. -/
abbrev Space := Over (yoneda.obj Sp)

/-- A morphism from a scheme `T` to `F`, that is, a `T`-point. -/
abbrev Pt (T : Scheme.{0}) (F : Space) := yoneda.obj T ⟶ F.left

/-- The structure morphism to `Spec ℂ` of a scheme mapping to `F`. -/
def Pt.str {T : Scheme.{0}} {F : Space} (t : Pt T F) : T ⟶ Sp :=
  yoneda.preimage (t ≫ F.hom)

/-- Restriction of a `T`-point along a morphism of schemes. -/
abbrev Pt.pre {T T' : Scheme.{0}} {F : Space} (g : T' ⟶ T) (t : Pt T F) : Pt T' F :=
  yoneda.map g ≫ t

/-- The space given by a scheme over `ℂ`. -/
abbrev ofScheme {X : Scheme.{0}} (s : X ⟶ Sp) : Space := Over.mk (yoneda.map s)

/-- `t` is representable and etale. -/
def IsEt {T : Scheme.{0}} {F : Space} (t : Pt T F) : Prop :=
  MorphismProperty.presheaf (fun _ _ f => Etale f) t

/-- A map of spaces that is representable by open immersions. -/
def IsOpenImm {F G : Space} (f : F ⟶ G) : Prop :=
  MorphismProperty.presheaf (fun _ _ f => IsOpenImmersion f) f.left

/-- Algebraic spaces over `ℂ`: etale sheaves with an etale surjective chart by a scheme. -/
structure IsAlgSpace (F : Space) : Prop where
  sheaf : Presheaf.IsSheaf Scheme.etaleTopology F.left
  chart : ∃ (U : Scheme.{0}) (p : Pt U F),
    MorphismProperty.presheaf (fun _ _ f => Etale f ∧ Surjective f) p

/-- Normal, irreducible, separated algebraic spaces of finite type over `ℂ`. -/
structure IsNormalVariety (F : Space) : Prop extends IsAlgSpace F where
  finiteType : ∃ (U : Scheme.{0}) (p : Pt U F), CompactSpace U ∧ LocallyOfFiniteType p.str ∧
    MorphismProperty.presheaf (fun _ _ f => Etale f ∧ Surjective f) p
  separated : ∀ (T : Scheme.{0}) (a b : Pt T F), a.str = b.str →
    ∃ (Z : Scheme.{0}) (i : Z ⟶ T), IsClosedImmersion i ∧
      ∀ (T' : Scheme.{0}) (g : T' ⟶ T), a.pre g = b.pre g ↔ ∃ h : T' ⟶ Z, h ≫ i = g
  normal : ∀ (U : Scheme.{0}) (p : Pt U F), IsEt p → ∀ x : U,
    IsDomain (U.presheaf.stalk x) ∧ IsIntegrallyClosed (U.presheaf.stalk x)
  nonempty : ∃ (U : Scheme.{0}) (_ : Pt U F), Nonempty U
  irreducible : ∀ (U V : Scheme.{0}) (p : Pt U F) (q : Pt V F), IsEt p → IsEt q →
    Nonempty U → Nonempty V →
    ∃ (T : Scheme.{0}) (a : T ⟶ U) (b : T ⟶ V), Nonempty T ∧ p.pre a = q.pre b

/-- Properness of a separated space of finite type: it is the image of a proper scheme
(equivalent to universal closedness by Chow's lemma). -/
def IsProperSpace (F : Space) : Prop :=
  ∃ (Y : Scheme.{0}) (q : Pt Y F), IsProper q.str ∧
    MorphismProperty.presheaf (fun _ _ f => Surjective f) q

/-- Smooth of dimension `n` over `ℂ`. -/
def IsSmoothSpace (n : ℕ) (F : Space) : Prop :=
  ∀ (U : Scheme.{0}) (p : Pt U F), IsEt p → SmoothOfRelativeDimension n p.str

/-! ### Differential forms of top degree -/

/-- Pullback of `n`-forms along a homomorphism of `ℂ`-algebras. -/
def formMap (n : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] :
    ⋀[A]^n Ω[A⁄ℂ] →ₗ[A] ⋀[B]^n Ω[B⁄ℂ] :=
  exteriorPower.alternatingMapLinearEquiv
    { ((exteriorPower.ιMulti B n (M := Ω[B⁄ℂ])).toMultilinearMap.restrictScalars A).compLinearMap
        (fun _ => KaehlerDifferential.map ℂ ℂ A B) with
      map_eq_zero_of_eq' := fun v i j h hij =>
        (exteriorPower.ιMulti B n (M := Ω[B⁄ℂ])).map_eq_zero_of_eq
          (fun k => KaehlerDifferential.map ℂ ℂ A B (v k)) (by simp only [h]) hij }

/-- The `ℂ`-algebra structure of an affine chart. -/
abbrev Pt.alg {A : CommRingCat.{0}} {F : Space} (t : Pt (Spec A) F) : Algebra ℂ A :=
  (Spec.preimage t.str).hom.toAlgebra

/-- The module of `n`-forms of a `ℂ`-algebra. -/
abbrev FormMod (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] : Type := ⋀[A]^n Ω[A⁄ℂ]

/-- `n`-forms on an affine chart. -/
abbrev Pt.Forms (n : ℕ) {A : CommRingCat.{0}} {F : Space} (t : Pt (Spec A) F) : Type :=
  @FormMod n A _ t.alg

/-- `β` is the pullback of the form `α` along `φ`. -/
def IsPull (n : ℕ) {A B : CommRingCat.{0}} {F G : Space} (φ : A ⟶ B) (t : Pt (Spec A) F)
    (u : Pt (Spec B) G) (α : t.Forms n) (β : u.Forms n) : Prop :=
  letI := t.alg
  letI := u.alg
  letI : Algebra A B := φ.hom.toAlgebra
  ∃ _ : IsScalarTower ℂ A B, formMap n A B α = β

/-- Affine etale charts that are smooth of dimension `n`. -/
def IsSmChart (n : ℕ) {A : CommRingCat.{0}} {F : Space} (t : Pt (Spec A) F) : Prop :=
  IsEt t ∧ SmoothOfRelativeDimension n t.str

/-- A regular `n`-form on the smooth locus of `F`. -/
structure Form (n : ℕ) (F : Space) where
  val : ∀ {A : CommRingCat.{0}} (t : Pt (Spec A) F), IsSmChart n t → t.Forms n
  compat : ∀ {A B : CommRingCat.{0}} (φ : A ⟶ B) (t : Pt (Spec A) F) (ht : IsSmChart n t)
    (hu : IsSmChart n (t.pre (Spec.map φ))), IsPull n φ t _ (val t ht) (val _ hu)

/-- The form has no zeros on the smooth locus. -/
def Form.NowhereZero {n : ℕ} {F : Space} (ω : Form n F) : Prop :=
  ∀ {A : CommRingCat.{0}} (t : Pt (Spec A) F) (ht : IsSmChart n t),
    Submodule.span A {ω.val t ht} = ⊤

/-- The canonical class of a normal `F` of dimension `n` is trivial. -/
def KTrivial (n : ℕ) (F : Space) : Prop := ∃ ω : Form n F, ω.NowhereZero

/-! ### Line bundles -/

/-- Line bundles on `F`: compatible invertible modules on all affine schemes over `F`. -/
structure LineBundle (F : Space) where
  M : ∀ {A : CommRingCat.{0}}, Pt (Spec A) F → Type
  [grp : ∀ {A : CommRingCat.{0}} (t : Pt (Spec A) F), AddCommGroup (M t)]
  [mod : ∀ {A : CommRingCat.{0}} (t : Pt (Spec A) F), Module A (M t)]
  inv : ∀ {A : CommRingCat.{0}} (t : Pt (Spec A) F), Module.Invertible A (M t)
  res : ∀ {A B : CommRingCat.{0}} (φ : A ⟶ B) (t : Pt (Spec A) F) (u : Pt (Spec B) F),
    t.pre (Spec.map φ) = u → M t →+ M u
  res_smul : ∀ {A B : CommRingCat.{0}} (φ : A ⟶ B) (t : Pt (Spec A) F) (u : Pt (Spec B) F)
    (h : t.pre (Spec.map φ) = u) (a : A) (m : M t), res φ t u h (a • m) = φ.hom a • res φ t u h m
  res_id : ∀ {A : CommRingCat.{0}} (t : Pt (Spec A) F) (h : t.pre (Spec.map (𝟙 A)) = t) (m : M t),
    res (𝟙 A) t t h m = m
  res_comp : ∀ {A B C : CommRingCat.{0}} (φ : A ⟶ B) (ψ : B ⟶ C) (t : Pt (Spec A) F)
    (u : Pt (Spec B) F) (v : Pt (Spec C) F) (h : t.pre (Spec.map φ) = u)
    (h' : u.pre (Spec.map ψ) = v) (h'' : t.pre (Spec.map (φ ≫ ψ)) = v) (m : M t),
    res ψ u v h' (res φ t u h m) = res (φ ≫ ψ) t v h'' m
  baseChange : ∀ {A B : CommRingCat.{0}} (φ : A ⟶ B) (t : Pt (Spec A) F) (u : Pt (Spec B) F)
    (h : t.pre (Spec.map φ) = u), Submodule.span B (Set.range (res φ t u h)) = ⊤

instance {F : Space} (L : LineBundle F) {A : CommRingCat.{0}} (t : Pt (Spec A) F) :
    AddCommGroup (L.M t) := L.grp t

instance {F : Space} (L : LineBundle F) {A : CommRingCat.{0}} (t : Pt (Spec A) F) :
    Module A (L.M t) := L.mod t

/-- Global sections of the pullback of `L` along `q : P ⟶ F`. -/
structure Sec {F : Space} (L : LineBundle F) {P : Scheme.{0}} (q : Pt P F) where
  val : ∀ {A : CommRingCat.{0}} (u : Spec A ⟶ P), L.M (q.pre u)
  compat : ∀ {A B : CommRingCat.{0}} (φ : A ⟶ B) (u : Spec A ⟶ P)
    (h : (q.pre u).pre (Spec.map φ) = q.pre (Spec.map φ ≫ u)),
    L.res φ _ _ h (val u) = val (Spec.map φ ≫ u)

/-- After base change to any affine scheme over `Z`, the total space is covered by affine
nonvanishing loci of global sections of `L`. For proper `f`, some positive power of `L` has this
property if and only if `L` is `f`-ample. -/
def IsRelAmple {F Z : Space} (f : F ⟶ Z) (L : LineBundle F) : Prop :=
  ∀ (R : CommRingCat.{0}) (t : Pt (Spec R) Z) (P : Scheme.{0}) (q : Pt P F) (r : P ⟶ Spec R),
    IsPullback q (yoneda.map r) f.left t →
    ∀ x : P, ∃ (σ : Sec L q) (O : P.Opens), IsAffineOpen O ∧ x ∈ O ∧
      ∀ {A : CommRingCat.{0}} (u : Spec A ⟶ P),
        Set.range u ⊆ (O : Set P) ↔ Submodule.span A {σ.val u} = ⊤

/-- `s^* L` and `s'^* L'` are dual to each other. -/
def AreDual {V F F' : Space} (s : V ⟶ F) (s' : V ⟶ F') (L : LineBundle F) (L' : LineBundle F') :
    Prop :=
  ∃ b : ∀ {A : CommRingCat.{0}} (t : Pt (Spec A) V),
      L.M (t ≫ s.left : Pt (Spec A) F) →ₗ[A] L'.M (t ≫ s'.left : Pt (Spec A) F') →ₗ[A] A,
    (∀ {A : CommRingCat.{0}} (t : Pt (Spec A) V), Ideal.span {a | ∃ m m', b t m m' = a} = ⊤) ∧
    ∀ {A B : CommRingCat.{0}} (φ : A ⟶ B) (t : Pt (Spec A) V) (u : Pt (Spec B) V)
      (h : yoneda.map (Spec.map φ) ≫ t ≫ s.left = u ≫ s.left)
      (h' : yoneda.map (Spec.map φ) ≫ t ≫ s'.left = u ≫ s'.left) m m',
      b u (L.res φ _ _ h m) (L'.res φ _ _ h' m') = φ.hom (b t m m')

/-! ### Flops -/

/-- The image of `s : V ⟶ F` contains every point of codimension at most one. -/
def CodimTwoCompl {V F : Space} (s : V ⟶ F) : Prop :=
  ∀ (U : Scheme.{0}) (p : Pt U F), IsEt p → ∀ x : U, ringKrullDim (U.presheaf.stalk x) ≤ 1 →
    ∃ (T : Scheme.{0}) (a : T ⟶ U) (c : Pt T V), p.pre a = c ≫ s.left ∧ x ∈ Set.range a

/-- `F ⟶ Z ⟵ F'` is a flop: both maps are proper, birational and small, the canonical classes are
trivial, and there is a divisor `D` with `-D` ample over `Z` on `F` whose strict transform is ample
over `Z` on `F'`. Here `V` is the open part of `Z` over which both maps are isomorphisms,
`L = O(-mD)` and `L' = O(mD')`. -/
def IsFlopDiagram (n : ℕ) {F F' Z : Space} (f : F ⟶ Z) (f' : F' ⟶ Z) : Prop :=
  IsNormalVariety Z ∧ KTrivial n F ∧ KTrivial n F' ∧
  MorphismProperty.presheaf (fun _ _ g => IsProper g) f.left ∧
  MorphismProperty.presheaf (fun _ _ g => IsProper g) f'.left ∧
  ∃ (V : Space) (s : V ⟶ F) (s' : V ⟶ F'), IsAlgSpace V ∧
    IsOpenImm s ∧ IsOpenImm s' ∧ s ≫ f = s' ≫ f' ∧ IsOpenImm (s ≫ f) ∧
    CodimTwoCompl s ∧ CodimTwoCompl s' ∧
    ∃ (L : LineBundle F) (L' : LineBundle F'), IsRelAmple f L ∧ IsRelAmple f' L' ∧ AreDual s s' L L'

/-- Proper normal varieties (as algebraic spaces) with a fixed common open subscheme `W`. Two of
them carry an induced birational map. -/
structure Model (W : Scheme.{0}) where
  F : Space
  variety : IsNormalVariety F
  proper : IsProperSpace F
  j : Pt W F
  open_j : MorphismProperty.presheaf (fun _ _ f => IsOpenImmersion f) j

/-- The induced birational map is an isomorphism or a flop. -/
def Step (n : ℕ) {W : Scheme.{0}} (A B : Model W) : Prop :=
  (∃ e : A.F ≅ B.F, A.j ≫ e.hom.left = B.j) ∨
  ∃ (Z : Space) (f : A.F ⟶ Z) (f' : B.F ⟶ Z), A.j ≫ f.left = B.j ≫ f'.left ∧ IsFlopDiagram n f f'

/-! ### Projective minimal models -/

/-- Polynomials are graded by degree. -/
instance (N : ℕ) : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
  MvPolynomial.gradedAlgebra

/-- Projective space over `ℂ`. -/
def PP (N : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)

/-- The structure morphism of projective space. -/
def PP.str (N : ℕ) : PP N ⟶ Sp :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0)))

/-- `X` is projective over `ℂ`: it is a closed subscheme of a projective space. -/
def IsProjective {X : Scheme.{0}} (s : X ⟶ Sp) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ PP N), IsClosedImmersion i ∧ i ≫ PP.str N = s

/-- Every prime divisor has a multiple that is Cartier: in each local ring a height one prime is
the radical of a principal ideal. -/
def IsQFactorial (X : Scheme.{0}) : Prop :=
  ∀ (x : X) (p : Ideal (X.presheaf.stalk x)), p.IsPrime → p.height = 1 →
    ∃ g, (Ideal.span {g}).radical = p

/-- Terminal singularities for `X` with trivial canonical class: a generator `ω` of the canonical
sheaf pulls back to a regular form that vanishes along every exceptional divisor of every smooth
proper birational model `Y`. -/
def IsTerminal (n : ℕ) {X : Scheme.{0}} (s : X ⟶ Sp) : Prop :=
  ∃ ω : Form n (ofScheme s), ω.NowhereZero ∧
    ∀ (Y : Scheme.{0}) (φ : Y ⟶ X), IsIntegral Y → IsProper φ →
      SmoothOfRelativeDimension n (φ ≫ s) →
      (∃ O : X.Opens, (O : Set X).Nonempty ∧ IsIso (φ ∣_ O)) →
      ∃ η : Form n (ofScheme (φ ≫ s)),
        (∀ {A : CommRingCat.{0}} (u : Spec A ⟶ Y)
          (hu : IsSmChart n (F := ofScheme (φ ≫ s)) (yoneda.map u))
          (hu' : IsSmChart n (F := ofScheme s) (yoneda.map (u ≫ φ))),
          IsPull n (𝟙 A) (F := ofScheme s) (G := ofScheme (φ ≫ s)) (yoneda.map (u ≫ φ))
            (yoneda.map u) (ω.val _ hu') (η.val _ hu)) ∧
        ∀ {A : CommRingCat.{0}} (u : Spec A ⟶ Y)
          (hu : IsSmChart n (F := ofScheme (φ ≫ s)) (yoneda.map u)) (p : Spec A),
          ringKrullDim (Y.presheaf.stalk (u p)) = 1 →
          2 ≤ ringKrullDim (X.presheaf.stalk (φ (u p))) →
          η.val _ hu ∈ (PrimeSpectrum.asIdeal p) • (⊤ : Submodule A (Pt.Forms n _))

theorem main : ∀ (n : ℕ) (X' : Space), IsNormalVariety X' → IsProperSpace X' →
    IsSmoothSpace n X' → KTrivial n X' →
    ∀ (X : Scheme.{0}) (s : X ⟶ Sp), IsNormalVariety (ofScheme s) → IsProjective s →
    IsQFactorial X → IsTerminal n s →
    ∀ (W : Scheme.{0}) (j : W ⟶ X) (j' : Pt W X'), Nonempty W → IsOpenImmersion j →
    MorphismProperty.presheaf (fun _ _ f => IsOpenImmersion f) j' → j ≫ s = j'.str →
    ∃ (W₀ : Scheme.{0}) (w : W₀ ⟶ W) (A B : Model W₀), Nonempty W₀ ∧ IsOpenImmersion w ∧
      (∃ e : A.F ≅ ofScheme s, A.j ≫ e.hom.left = yoneda.map (w ≫ j)) ∧
      (∃ e : B.F ≅ X', B.j ≫ e.hom.left = j'.pre w) ∧
      Relation.ReflTransGen (Step n) A B := by
  sorry

end

end OMA.S_mo_473554
