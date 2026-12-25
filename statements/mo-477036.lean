import Mathlib

/-!
# How derived category behaves for pushout of schemes

Source: https://mathoverflow.net/questions/477036 (Kaiyi Chen)
Credit: @SirMacke

Given closed embeddings `i : Z ⟶ X` and `j : Z ⟶ Y`, with pushout `W = X ⊔_Z Y` in schemes
(https://stacks.math.columbia.edu/tag/0ECH), the question asks whether the square of direct images
`D^b Coh(Z) → D^b Coh(X), D^b Coh(Y) → D^b Coh(W)` is a pushout in the `∞`-category of small stable
`∞`-categories. `main` states the affirmative answer; the source does not say which answer is
expected.

Related result, not the same statement: Gaitsgory and Rozenblyum, A Study in Derived Algebraic
Geometry II, chapter Lie algebroids, Theorem A.1.2, show that `IndCoh` with `!`-pullbacks takes a
push-out of affine DG schemes almost of finite type over a field of characteristic zero, along a
closed embedding and a finite map, to a pullback square.
https://people.mpim-bonn.mpg.de/gaitsgde/Book/algebroids.pdf

Conventions.
* `X` and `Y` are noetherian, the usual setting for `D^b Coh` (varieties over a field included).
  Then `Z` and `W` are noetherian too. For general schemes direct image along a closed embedding
  need not preserve coherence, so the square of the question is not defined.
* `X ⟶ W` and `Y ⟶ W` are automatically closed immersions (Stacks 0ECH). They are assumed here
  only because direct image on coherent sheaves is defined below for closed immersions.
* `D^b Coh(X)` is the `∞`-categorical localization of bounded complexes of coherent sheaves at
  quasi-isomorphisms. It enters through its universal property: exact functors from it to a stable
  `E` are the maps `nerve (CbCoh X) ⟶ E` satisfying `IsExactOnDb`.
* A square is a pushout of stable `∞`-categories when, for each stable `E`, the space of exact
  functors out of the corner `W` is the homotopy pullback of the other three spaces. `IsStablePushout`
  asks for a bijection on equivalence classes of objects, for every `E`. This suffices:
  `Fun(K, E)` is again stable for every simplicial set `K`, and applying the bijection to it for all
  Kan complexes `K` gives the equivalence of spaces by the Yoneda lemma.
* `E` ranges over stable quasicategories in `SSet.{u + 1}`, where the nerve of `CbCoh X` lives.
  `D^b Coh(X)` is essentially small, so its functors to such an `E` land in a small stable
  subcategory, and testing against small `E` is the same.
-/

namespace OMA.S_mo_477036

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Simplicial

universe v u

/-! ### Stable quasicategories

The definitions of this section are those of `statements/mo-508048.lean`. -/

abbrev PosetNerve (P : Type) [Preorder P] : SSet.{u} :=
  nerve (ULift.{u} P)

def nerveOrderMap {P Q : Type} [Preorder P] [Preorder Q] (f : P →o Q) :
    PosetNerve.{u} P ⟶ PosetNerve.{u} Q :=
  nerveMap (show ULift.{u} P →o ULift.{u} Q from
    ⟨fun x => ⟨f x.down⟩, fun _ _ h => f.monotone h⟩).toFunctor

def omits {P : Type} [Preorder P] (p : P) : (PosetNerve.{u} P).Subcomplex where
  obj _ := {s | ∀ j, (s.obj j).down ≠ p}
  map f _s hs j := hs ((SimplexCategory.toCat.map f.unop).toFunctor.obj j)

def extendsCones {P Q : Type} [Preorder P] [Preorder Q] {E : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ E) (i : P →o Q) (p : P) {m : ℕ}
    (added : Fin (m + 1) → Q) : Prop :=
  let inset := nerveOrderMap.{u} i
  let B := SSet.Subcomplex.range inset ⊔ (omits (i p) ⊔ ⨆ j, omits (added j))
  let fixed := SSet.Subcomplex.lift inset (show SSet.Subcomplex.range inset ≤ B from le_sup_left)
  ∀ g : B.toSSet ⟶ E, fixed ≫ g = D →
    ∃ e : PosetNerve.{u} Q ⟶ E, B.ι ≫ e = g ∧ inset ≫ e = D

def isColimitCone {P : Type} [Preorder P] {E : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ E) (apex : P) : Prop :=
  ∀ m : ℕ, extendsCones D ⟨Sum.inlₗ, Sum.Lex.inl_mono⟩ apex
    (Sum.inrₗ : Fin (m + 1) → P ⊕ₗ Fin (m + 1))

def isLimitCone {P : Type} [Preorder P] {E : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ E) (apex : P) : Prop :=
  ∀ m : ℕ, extendsCones D ⟨Sum.inrₗ, Sum.Lex.inr_mono⟩ apex
    (Sum.inlₗ : Fin (m + 1) → Fin (m + 1) ⊕ₗ P)

def isZeroVertex {E : SSet.{u}} (z : E _⦋0⦌) : Prop :=
  let D : PosetNerve.{u} Unit ⟶ E := SSet.const z
  isColimitCone D () ∧ isLimitCone D ()

abbrev Square := Fin 2 × Fin 2

def isPushoutSquare {E : SSet.{u}} (D : PosetNerve.{u} Square ⟶ E) : Prop :=
  isColimitCone D (1, 1)

def isPullbackSquare {E : SSet.{u}} (D : PosetNerve.{u} Square ⟶ E) : Prop :=
  isLimitCone D (0, 0)

def isStable (E : SSet.{u}) : Prop :=
  (∃ z, isZeroVertex (E := E) z) ∧
  (∀ g : (omits (P := Square) (1, 1)).toSSet ⟶ E,
    ∃ D, (omits (P := Square) (1, 1)).ι ≫ D = g ∧ isPushoutSquare D) ∧
  (∀ g : (omits (P := Square) (0, 0)).toSSet ⟶ E,
    ∃ D, (omits (P := Square) (0, 0)).ι ≫ D = g ∧ isPullbackSquare D) ∧
  ∀ D : PosetNerve.{u} Square ⟶ E, isPushoutSquare D ↔ isPullbackSquare D

/-! ### Bounded complexes of coherent sheaves -/

/-- Coherence, for a sheaf of modules on a (locally) noetherian scheme: over every affine open
`V` the sections form a finite module, and for `f ∈ Γ(X, V)` the sections over `D(f)` are the
localization at `f` of the sections over `V` (quasi-coherence). -/
def IsCoh {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ V : X.Opens, IsAffineOpen V →
    Module.Finite Γ(X, V) Γ(M, V) ∧
    ∀ f : Γ(X, V),
      (∀ s : Γ(M, V), M.presheaf.map (homOfLE (X.basicOpen_le f)).op s = 0 →
        ∃ n : ℕ, f ^ n • s = 0) ∧
      (∀ t : Γ(M, X.basicOpen f), ∃ (n : ℕ) (s : Γ(M, V)),
        M.presheaf.map (homOfLE (X.basicOpen_le f)).op s =
          X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) • t)

/-- Bounded cochain complexes with coherent terms. -/
def isCbCoh (X : Scheme.{u}) : ObjectProperty (CochainComplex X.Modules ℤ) := fun K =>
  (∃ a b : ℤ, ∀ n : ℤ, n < a ∨ b < n → IsZero (K.X n)) ∧ ∀ n : ℤ, IsCoh (K.X n)

abbrev CbCoh (X : Scheme.{u}) := (isCbCoh X).FullSubcategory

/-- Direct image of coherent sheaves along a closed immersion (over an affine open `V` of `Y`,
`Γ(Y, V)` surjects onto the sections over the affine open `f ⁻¹ᵁ V`, so coherence is kept). -/
noncomputable def pushCoh {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (M : {M : X.Modules // IsCoh M}) : {N : Y.Modules // IsCoh N} :=
  ⟨(Scheme.Modules.pushforward f).obj M.1, by
    intro V hV
    have hV' := hV.preimage f
    refine ⟨?_, fun r => ?_⟩
    · have hfin := (M.2 _ hV').1
      let _ : Algebra Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := (f.app V).hom.toAlgebra
      let _ : Module Γ(Y, V) Γ(M.1, f ⁻¹ᵁ V) :=
        inferInstanceAs (Module Γ(Y, V) Γ((Scheme.Modules.pushforward f).obj M.1, V))
      have : IsScalarTower Γ(Y, V) Γ(X, f ⁻¹ᵁ V) Γ(M.1, f ⁻¹ᵁ V) :=
        ⟨fun r s x => mul_smul (f.app V r) s x⟩
      have : Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V) :=
        Module.Finite.of_surjective (Algebra.linearMap _ _) (f.app_surjective V hV)
      exact (Module.Finite.trans Γ(X, f ⁻¹ᵁ V) Γ(M.1, f ⁻¹ᵁ V) :
        Module.Finite Γ(Y, V) Γ(M.1, f ⁻¹ᵁ V))
    · have key : ∀ (U : X.Opens) (hU : U = X.basicOpen (f.app V r)) (hle : U ≤ f ⁻¹ᵁ V),
          (∀ s : Γ(M.1, f ⁻¹ᵁ V), M.1.presheaf.map (homOfLE hle).op s = 0 →
            ∃ n : ℕ, (f.app V r) ^ n • s = 0) ∧
          (∀ t : Γ(M.1, U), ∃ (n : ℕ) (s : Γ(M.1, f ⁻¹ᵁ V)),
            M.1.presheaf.map (homOfLE hle).op s =
              X.presheaf.map (homOfLE hle).op ((f.app V r) ^ n) • t) := by
        intro U hU hle
        subst hU
        exact (M.2 _ hV').2 (f.app V r)
      obtain ⟨h1, h2⟩ := key _ (Scheme.preimage_basicOpen f r) (f.preimage_mono (Y.basicOpen_le r))
      refine ⟨fun s hs => ?_, fun t => ?_⟩
      · obtain ⟨n, hn⟩ := h1 s hs
        refine ⟨n, ?_⟩
        change (f.app V (r ^ n)) • (show Γ(M.1, f ⁻¹ᵁ V) from s) = 0
        rw [map_pow]
        exact hn
      · obtain ⟨n, s, hs⟩ := h2 t
        refine ⟨n, s, Eq.trans hs ?_⟩
        rw [← map_pow]
        exact congrArg (fun a : Γ(X, f ⁻¹ᵁ (Y.basicOpen r)) =>
            a • (show Γ(M.1, f ⁻¹ᵁ (Y.basicOpen r)) from t))
          (ConcreteCategory.congr_hom
            (f.naturality (homOfLE (Y.basicOpen_le r)).op) (r ^ n)).symm⟩

/-- Direct image of complexes along a closed immersion. -/
noncomputable def push {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] :
    CbCoh X ⥤ CbCoh Y :=
  (isCbCoh Y).lift
    ((isCbCoh X).ι ⋙ (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ))
    (fun K => ⟨by
      obtain ⟨a, b, h⟩ := K.property.1
      exact ⟨a, b, fun n hn => (Scheme.Modules.pushforward f).map_isZero (h n hn)⟩,
      fun n => (pushCoh f ⟨_, K.property.2 n⟩).2⟩)

/-- The canonical isomorphism `p_* i_* ≅ q_* j_*` for a commutative square of closed immersions. -/
noncomputable def pushSquareIso {X Y Z W : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {p : X ⟶ W}
    {q : Y ⟶ W} [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion p]
    [IsClosedImmersion q] (h : i ≫ p = j ≫ q) : push i ⋙ push p ≅ push j ⋙ push q :=
  let e : Scheme.Modules.pushforward i ⋙ Scheme.Modules.pushforward p ≅
      Scheme.Modules.pushforward j ⋙ Scheme.Modules.pushforward q :=
    Scheme.Modules.pushforwardComp i p ≪≫ Scheme.Modules.pushforwardCongr h ≪≫
      (Scheme.Modules.pushforwardComp j q).symm
  NatIso.ofComponents
    (fun K => (isCbCoh W).isoMk
      ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app K.obj))
    (fun {K L} f => by
      apply (isCbCoh W).ι.map_injective
      exact (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.naturality f.hom)

/-! ### Exact functors out of `D^b Coh`

`D^b Coh(X)` is the localization of the category `CbCoh X` at the quasi-isomorphisms, so an exact
functor `D^b Coh(X) ⥤ E` is a map `nerve (CbCoh X) ⟶ E` satisfying `IsExactOnDb`. -/

/-- The free isomorphism times `C`: a map `nerve (Cyl C) ⟶ E` is an equivalence between two
objects of the quasicategory `Fun(nerve C, E)`. -/
abbrev Cyl (C : Type (u + 1)) [Category.{u} C] := WalkingIso.{u} × C

section
variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {E : SSet.{u + 1}}

/-- The inclusion of `C` as the end `t` of the cylinder. -/
def atEnd (C : Type (u + 1)) [Category.{u} C] (t : WalkingIso.{u}) : C ⥤ Cyl C :=
  Functor.prod' ((Functor.const C).obj t) (𝟭 C)

def cylMap (G : C ⥤ D) : Cyl C ⥤ Cyl D := (𝟭 WalkingIso.{u}).prod G

/-- The functor on the cylinder given by an isomorphism of functors. -/
def cylOfIso {G G' : C ⥤ D} (e : G ≅ G') : Cyl C ⥤ D :=
  Functor.uncurry.obj (WalkingIso.fromIso e)

/-- `F` sends the morphism `f` to an equivalence of `E`. -/
def Inverts (F : nerve C ⟶ E) {A B : C} (f : A ⟶ B) : Prop :=
  ∃ g : nerve WalkingIso.{u + 1} ⟶ E,
    ((nerve.edgeMk WalkingIso.iso.{u + 1}.hom).map g).edge = ((nerve.edgeMk f).map F).edge

/-- `H` is an equivalence from `F` to `F'`. -/
def IsEquivBetween (H : nerve (Cyl C) ⟶ E) (F F' : nerve C ⟶ E) : Prop :=
  nerveMap (atEnd C .zero) ≫ H = F ∧ nerveMap (atEnd C .one) ≫ H = F'

end

abbrev SquareCat := ULift.{u + 1} Square

/-- The map of simplicial sets given by a square in `C` (Mathlib's `nerveMap` asks for equal
universes of morphisms, which fails here). -/
def squareNerve {C : Type (u + 1)} [Category.{u} C] (Q : SquareCat.{u} ⥤ C) :
    PosetNerve.{u + 1} Square ⟶ nerve C where
  app _ := TypeCat.ofHom fun x => x ⋙ Q

def corner (a b : Fin 2) : SquareCat.{u} := ⟨(a, b)⟩

/-- The map induces an exact functor on `D^b Coh(X)`: it inverts quasi-isomorphisms, sends zero
objects to zero objects, and sends short exact sequences `0 → A → B → C → 0` of complexes,
viewed as squares with corners `A`, `B`, `0`, `C`, to pushout squares. -/
def IsExactOnDb {X : Scheme.{u}} {E : SSet.{u + 1}} (F : nerve (CbCoh X) ⟶ E) : Prop :=
  (∀ (A B : CbCoh X) (f : A ⟶ B), QuasiIso f.hom → Inverts F f) ∧
  (∀ A : CbCoh X, IsZero A → isZeroVertex (F.app _ (nerveEquiv.symm A))) ∧
  ∀ Q : SquareCat.{u} ⥤ CbCoh X, IsZero (Q.obj (corner 1 0)) →
    (∃ w, (ShortComplex.mk
      (Q.map (homOfLE (show corner 0 0 ≤ corner 0 1 from
        show ((0, 0) : Square) ≤ (0, 1) by decide))).hom
      (Q.map (homOfLE (show corner 0 1 ≤ corner 1 1 from
        show ((0, 1) : Square) ≤ (1, 1) by decide))).hom w).ShortExact) →
    isPushoutSquare (squareNerve Q ≫ F)

section
variable {X Y Z W : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y) [IsClosedImmersion i]
  [IsClosedImmersion j]

/-- An object of the homotopy pullback of the `∞`-categories of exact functors from `D^b Coh(X)`
and `D^b Coh(Y)` to `E` over those from `D^b Coh(Z)`: two exact functors and an equivalence between
their restrictions along `i_*` and `j_*`. -/
structure Glue (E : SSet.{u + 1}) where
  onX : nerve (CbCoh X) ⟶ E
  onY : nerve (CbCoh Y) ⟶ E
  exactX : IsExactOnDb onX
  exactY : IsExactOnDb onY
  onZ : nerve (Cyl (CbCoh Z)) ⟶ E
  onZ_ends : IsEquivBetween onZ (nerveMap (push i) ≫ onX) (nerveMap (push j) ≫ onY)

/-- Two such objects are equivalent: equivalences on `X` and on `Y`, and a homotopy between their
restrictions to `Z` compatible with the two given equivalences on `Z`. -/
def Glue.Equivalent {i : Z ⟶ X} {j : Z ⟶ Y} [IsClosedImmersion i] [IsClosedImmersion j]
    {E : SSet.{u + 1}} (S T : Glue i j E) : Prop :=
  ∃ (HX : nerve (Cyl (CbCoh X)) ⟶ E) (HY : nerve (Cyl (CbCoh Y)) ⟶ E)
    (HZ : nerve (Cyl (Cyl (CbCoh Z))) ⟶ E),
    IsEquivBetween HX S.onX T.onX ∧ IsEquivBetween HY S.onY T.onY ∧
    IsEquivBetween HZ S.onZ T.onZ ∧
    nerveMap (cylMap (atEnd (CbCoh Z) .zero)) ≫ HZ = nerveMap (cylMap (push i)) ≫ HX ∧
    nerveMap (cylMap (atEnd (CbCoh Z) .one)) ≫ HZ = nerveMap (cylMap (push j)) ≫ HY

variable {i j} {p : X ⟶ W} {q : Y ⟶ W} [IsClosedImmersion p] [IsClosedImmersion q]

/-- `S` is the restriction of `F` along the square of direct image functors. -/
def IsRestriction (h : i ≫ p = j ≫ q) {E : SSet.{u + 1}} (F : nerve (CbCoh W) ⟶ E)
    (S : Glue i j E) : Prop :=
  S.onX = nerveMap (push p) ≫ F ∧ S.onY = nerveMap (push q) ≫ F ∧
    S.onZ = nerveMap (cylOfIso (pushSquareIso h)) ≫ F

/-- The square of direct images is a pushout of stable `∞`-categories. -/
def IsStablePushout (h : i ≫ p = j ≫ q) : Prop :=
  ∀ (E : SSet.{u + 1}) [SSet.Quasicategory E], isStable E →
    (∀ S : Glue i j E, ∃ F : nerve (CbCoh W) ⟶ E, IsExactOnDb F ∧
      ∃ T : Glue i j E, IsRestriction h F T ∧ T.Equivalent S) ∧
    ∀ F F' : nerve (CbCoh W) ⟶ E, IsExactOnDb F → IsExactOnDb F' →
      ∀ T T' : Glue i j E, IsRestriction h F T → IsRestriction h F' T' → T.Equivalent T' →
        ∃ H : nerve (Cyl (CbCoh W)) ⟶ E, IsEquivBetween H F F'

end

theorem main : ∀ {X Y Z W : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (i : Z ⟶ X) (j : Z ⟶ Y) (p : X ⟶ W) (q : Y ⟶ W)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion p] [IsClosedImmersion q]
    (h : IsPushout i j p q), IsStablePushout h.w := by
  sorry

end OMA.S_mo_477036
