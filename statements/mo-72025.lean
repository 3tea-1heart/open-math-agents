import Mathlib

/-!
# Equivariant sheaves and simplicial varieties

Source: https://mathoverflow.net/questions/72025 (Jan Weidner)
Credit: @SirMacke

The question asks whether the theorem "for a Zariski locally trivial principal `G`-bundle `π : X ⟶ X/G`, pullback is an
equivalence from modules on `X/G` to equivariant modules on `X`" can be proved by the following programme:

1. a model structure on some category `V` containing the category of simplicial varieties;
2. a category of quasi-coherent modules over every object of `V`, which is the category of quasi-coherent modules for an
   ordinary variety `X`, and the category of `G`-equivariant quasi-coherent modules for the action simplicial object
   `⋯ G × G × X ⇛ G × X ⇉ X`;
3. in the situation of the theorem, the map from the action simplicial object to `X/G` is a weak equivalence;
4. weak equivalences between objects of `V` induce equivalences of the module categories.

`main` says that such a `V`, model structure and module categories exist, over every field `k`. A proof carries out the
programme, a disproof shows that it cannot be carried out.

## Conventions

* A variety over `k` is a separated, geometrically reduced scheme of finite type over `k` (for algebraically closed `k`:
  a reduced separated scheme of finite type). It need not be irreducible, since algebraic groups need not be connected.
  An algebraic group is a group object in varieties, and it acts on the left.
* "`V` contains the simplicial varieties" means: there is a fully faithful functor from simplicial varieties to `V`.
  An ordinary variety is regarded as a constant simplicial variety.
* "The category of modules over an object of `V`" is a pseudofunctor from `Vᵒᵖ` to categories, since step 4 speaks of the
  functor induced by a morphism.
* "It is the category of (equivariant) quasi-coherent modules" means an equivalence, compatible with pullback along
  morphisms of varieties, with forgetting the equivariant structure, and with pullback along `G`-invariant morphisms
  `X ⟶ Y`. The last compatibility is what makes steps 3 and 4 a proof of the theorem about `π^*`. The equivalence is
  expressed by a fully faithful functor to all (equivariant) sheaves of modules whose essential image consists of the
  quasi-coherent ones.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite HomotopicalAlgebra
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u v₁ u₁ v₂ u₂

namespace OMA.S_mo_72025

section Varieties

variable (k : Type u) [Field k]

/-- Varieties over `k`: separated, geometrically reduced schemes of finite type over `k`. -/
def isVariety : ObjectProperty (Over (Spec (.of k))) := fun X =>
  IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ GeometricallyReduced X.hom

instance : (isVariety k).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    have sq : IsPullback e.inv.left Y.hom X.hom (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    exact ⟨MorphismProperty.of_isPullback sq h1, MorphismProperty.of_isPullback sq h2,
      MorphismProperty.of_isPullback sq h3, MorphismProperty.of_isPullback sq h4⟩

instance : (isVariety k).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have e : 𝟙_ (Over (Spec (.of k))) ≅ X :=
      isTerminalTensorUnit.uniqueUpToIso
        ((isLimitEquivIsTerminalOfIsEmpty _ _ p.isLimit))
    refine (isVariety k).prop_of_iso e ⟨?_, ?_, ?_, ?_⟩
    · change IsSeparated (𝟙 _); infer_instance
    · change LocallyOfFiniteType (𝟙 _); infer_instance
    · change QuasiCompact (𝟙 _); infer_instance
    · change GeometricallyReduced (𝟙 _)
      refine ⟨fun K _ y P fst snd h => ?_⟩
      have := h.isIso_snd_of_isIso
      exact isReduced_of_isOpenImmersion snd

instance : (isVariety k).IsClosedUnderLimitsOfShape (Discrete WalkingPair) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let A := p.diag.obj ⟨.left⟩
    let B := p.diag.obj ⟨.right⟩
    obtain ⟨a1, a2, a3, a4⟩ : isVariety k A := p.prop_diag_obj _
    obtain ⟨b1, b2, b3, b4⟩ : isVariety k B := p.prop_diag_obj _
    have e : A ⊗ B ≅ X :=
      (tensorProductIsBinaryProduct A B).conePointUniqueUpToIso
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm p.isLimit)
    refine (isVariety k).prop_of_iso e ⟨?_, ?_, ?_, ?_⟩
    · change IsSeparated (pullback.fst A.hom B.hom ≫ A.hom); infer_instance
    · change LocallyOfFiniteType (pullback.fst A.hom B.hom ≫ A.hom); infer_instance
    · change QuasiCompact (pullback.fst A.hom B.hom ≫ A.hom); infer_instance
    · change GeometricallyReduced (pullback.fst A.hom B.hom ≫ A.hom)
      have hf : GeometricallyReduced (pullback.fst A.hom B.hom) := inferInstance
      have hf' : Flat (pullback.fst A.hom B.hom) := inferInstance
      revert hf hf'
      generalize pullback.fst A.hom B.hom = f
      intro hf hf'
      generalize A.hom = g at *
      refine ⟨fun K _ y P fst snd h => ?_⟩
      have h1 := IsPullback.of_hasPullback g y
      let l : P ⟶ pullback g y := h1.lift (fst ≫ f) snd (by simpa using h.w)
      have h2 : IsPullback l fst (pullback.fst g y) f := by
        refine IsPullback.of_right (h₁₂ := pullback.snd g y) (h₂₂ := g) (v₁₃ := y) ?_ ?_ h1.flip
        · simpa [l] using h.flip
        · simp [l]
      have : GeometricallyReduced l := MorphismProperty.of_isPullback h2.flip ‹_›
      have : Flat l := MorphismProperty.of_isPullback h2.flip ‹_›
      have : IsReduced (pullback g y) := GeometricallyReduced.geometrically_isReduced (f := g) y _ _ h1
      have : IsLocallyNoetherian (pullback g y) :=
        LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g y)
      exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian l

/-- The category of varieties over `k`. -/
abbrev Var := (isVariety k).FullSubcategory

/-- The underlying scheme of a variety. -/
noncomputable abbrev toScheme : Var k ⥤ Scheme.{u} := (isVariety k).ι ⋙ Over.forget _

end Varieties

section Action

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  (G X : C) [GrpObj G] [ModObj G X]

omit [HasFiniteProducts C] in
/-- The action morphism `G × X ⟶ X`. -/
noncomputable def act : G ⊗ X ⟶ X := γ[G, X]

/-- The variety `Gⁿ × X`. -/
noncomputable abbrev actionObj (n : ℕ) : C := (∏ᶜ fun _ : Fin n => G) ⊗ X

/-- An `n`-simplex `(g₁, …, gₙ, x)` of the action object has the vertices `x, g₁ x, …, gₙ x`. This is the element of `G`
which carries the vertex `0` to the vertex `j`: the unit for `j = 0`, and `gⱼ` for `j ≥ 1`. -/
noncomputable def transport (n : ℕ) : Fin (n + 1) → (actionObj G X n ⟶ G) :=
  Fin.cases 1 (fun i => fst _ _ ≫ Pi.π (fun _ : Fin n => G) i)

/-- The simplicial operator attached to a map `θ` of vertices: the new vertex `0` is the old vertex `θ 0`, and the element
carrying it to the new vertex `i` is `g_{θ i} g_{θ 0}⁻¹`. -/
noncomputable def actionMap {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) :
    actionObj G X n ⟶ actionObj G X m :=
  lift (Pi.lift fun i : Fin m => transport G X n (θ i.succ) * (transport G X n (θ 0))⁻¹)
    (transport G X n (θ 0) • snd _ _)

/-- The action simplicial object `⋯ G × G × X ⇛ G × X ⇉ X`, the nerve of the action of `G` on `X`. In degree one its two
faces are the action and the projection `G × X ⟶ X`. An `n`-simplex is recorded by its vertex `x` and by the elements
carrying `x` to the other vertices; the coordinates `(h₁, …, hₙ, x)` made of consecutive elements are related to these by
the isomorphism `gᵢ = hᵢ ⋯ h₁`. -/
noncomputable def actionSimplicial : SimplicialObject C where
  obj n := actionObj G X n.unop.len
  map θ := actionMap G X θ.unop.toOrderHom
  map_id n := by
    refine CartesianMonoidalCategory.hom_ext _ _ (Limits.Pi.hom_ext _ _ fun i => ?_) ?_ <;>
      simp [actionMap, transport]
  map_comp {a b c} θ θ' := by
    have h (j : Fin (b.unop.len + 1)) :
        actionMap G X θ.unop.toOrderHom ≫ transport G X b.unop.len j =
          transport G X a.unop.len (θ.unop.toOrderHom j) *
            (transport G X a.unop.len (θ.unop.toOrderHom 0))⁻¹ := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [transport, MonObj.comp_one]
      · simp [transport, actionMap]
    have h' : actionMap G X θ.unop.toOrderHom ≫ snd _ X =
        transport G X a.unop.len (θ.unop.toOrderHom 0) • snd _ X := by
      simp [actionMap]
    refine CartesianMonoidalCategory.hom_ext _ _ (Limits.Pi.hom_ext _ _ fun i => ?_) ?_
    · rw [Category.assoc, Category.assoc, Category.assoc]
      simp only [actionMap, lift_fst_assoc, Pi.lift_π]
      rw [MonObj.comp_mul, GrpObj.comp_inv]
      erw [h, h]
      simp
    · rw [Category.assoc]
      simp only [actionMap, lift_snd]
      rw [ModObj.comp_smul]
      erw [h, h']
      simp [smul_smul]

variable {G X}

/-- The map from the constant simplicial variety `X` to the action object, given by `x ↦ (1, …, 1, x)`. -/
noncomputable def fromConst : (SimplicialObject.const C).obj X ⟶ actionSimplicial G X where
  app n := lift (Pi.lift fun _ => 1) (𝟙 X)
  naturality a b θ := by
    have h (j : Fin (a.unop.len + 1)) :
        (lift (Pi.lift fun _ => 1) (𝟙 X) : X ⟶ actionObj G X a.unop.len) ≫
          transport G X a.unop.len j = 1 := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [transport, MonObj.comp_one]
      · simp [transport]
    change 𝟙 X ≫ lift _ _ = lift _ _ ≫ actionMap G X θ.unop.toOrderHom
    refine CartesianMonoidalCategory.hom_ext _ _ (Limits.Pi.hom_ext _ _ fun i => ?_) ?_
    · simp only [actionMap, Category.assoc, lift_fst_assoc, Pi.lift_π, Category.id_comp]
      rw [MonObj.comp_mul, GrpObj.comp_inv]
      erw [h, h]
      simp
    · simp only [actionMap, Category.assoc, lift_snd, Category.id_comp]
      rw [ModObj.comp_smul]
      erw [h]
      simp

/-- The map from the action object to the constant simplicial variety `Y` attached to a `G`-invariant morphism `X ⟶ Y`. -/
noncomputable def augmentation {Y : C} (f : X ⟶ Y) (hf : act G X ≫ f = snd G X ≫ f) :
    actionSimplicial G X ⟶ (SimplicialObject.const C).obj Y where
  app n := snd _ _ ≫ f
  naturality a b θ := by
    change actionMap G X _ ≫ snd _ _ ≫ f = (snd _ _ ≫ f) ≫ 𝟙 _
    rw [act] at hf
    simp [actionMap, Hom.smul_def, hf]

end Action

section Modules

variable (k : Type u) [Field k]

/-- The category of sheaves of `𝒪_X`-modules for every variety `X`, with the pullback functors. -/
noncomputable def modules : Pseudofunctor (LocallyDiscrete (Var k)ᵒᵖ) Cat.{u, u + 1} :=
  (toScheme k).op.toPseudofunctor.comp
    (Scheme.Modules.pseudofunctor.{u}.comp Bicategory.Adj.forget₁)

variable {k} in
/-- The sheaf of modules `M` on `X` is quasi-coherent. -/
def IsQCoh (X : Var k) (M : (modules k).obj (.mk (op X))) : Prop :=
  SheafOfModules.IsQuasicoherent (R := ((toScheme k).obj X).ringCatSheaf) M

end Modules

section Equivariant

open Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₂, u₂}) (G X : C) [GrpObj G] [ModObj G X]

/-- `G`-equivariant objects on `X`, for a pseudofunctor `F` (below: `F = modules k`, so that they are the `G`-equivariant
sheaves of modules): an object `M` of `F` over `X` with an isomorphism `act^* M ≅ pr^* M` on `G × X` which satisfies
the cocycle condition on `G × G × X`. At a point `(g, h, x)` the condition says that `M_{ghx} ⟶ M_x` is the composite
`M_{ghx} ⟶ M_{hx} ⟶ M_x`. -/
structure EquivariantObject where
  /-- the underlying object -/
  obj : F.obj (.mk (op X))
  /-- the equivariant structure -/
  iso : (F.map (act G X).op.toLoc).toFunctor.obj obj ≅
    (F.map (snd G X).op.toLoc).toFunctor.obj obj
  cocycle :
    pullHom iso.hom ((α_ G G X).inv ≫ μ[G] ▷ X) (G ◁ act G X ≫ act G X)
        (snd G (G ⊗ X) ≫ snd G X) (by simp [act]) (by simp) =
      pullHom iso.hom (G ◁ act G X) (G ◁ act G X ≫ act G X) (snd G (G ⊗ X) ≫ act G X)
          rfl (by simp) ≫
        pullHom iso.hom (snd G (G ⊗ X)) (snd G (G ⊗ X) ≫ act G X) (snd G (G ⊗ X) ≫ snd G X)
          rfl rfl

namespace EquivariantObject

variable {F G X}

/-- Morphisms of equivariant objects: morphisms which commute with the equivariant structures. -/
structure Hom (M N : EquivariantObject F G X) where
  /-- the underlying morphism -/
  hom : M.obj ⟶ N.obj
  comm : (F.map (act G X).op.toLoc).toFunctor.map hom ≫ N.iso.hom =
    M.iso.hom ≫ (F.map (snd G X).op.toLoc).toFunctor.map hom

noncomputable instance : Category (EquivariantObject F G X) where
  Hom := Hom
  id M := { hom := 𝟙 _, comm := by simp }
  comp f g := { hom := f.hom ≫ g.hom, comm := by simp [g.comm, reassoc_of% f.comm] }
  id_comp f := (Hom.mk.injEq _ _ _ _).mpr (Category.id_comp f.hom)
  comp_id f := (Hom.mk.injEq _ _ _ _).mpr (Category.comp_id f.hom)
  assoc f g h := (Hom.mk.injEq _ _ _ _).mpr (Category.assoc f.hom g.hom h.hom)

variable (F G X) in
/-- Forgetting the equivariant structure. -/
noncomputable def forget : EquivariantObject F G X ⥤ F.obj (.mk (op X)) where
  obj M := M.obj
  map f := f.hom

variable (F) in
/-- The functor `f^*` for a `G`-invariant morphism `f : X ⟶ Y`, with values in equivariant objects: the equivariant
structure of `f^* N` is the canonical isomorphism `act^* f^* N ≅ (act ≫ f)^* N = (pr ≫ f)^* N ≅ pr^* f^* N`. -/
noncomputable def invariantPullback {Y : C} (f : X ⟶ Y) (hf : act G X ≫ f = snd G X ≫ f) :
    F.obj (.mk (op Y)) ⥤ EquivariantObject F G X :=
  F.toDescentData (fun _ : PUnit.{1} => f) ⋙
    { obj D :=
        { obj := D.obj PUnit.unit
          iso := D.iso (act G X ≫ f) (act G X) (snd G X) rfl hf.symm
          cocycle := by
            have h₀ : ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ act G X = G ◁ act G X ≫ act G X := by
              simp [act]
            have h₁ : (G ◁ act G X ≫ act G X) ≫ f = snd G (G ⊗ X) ≫ snd G X ≫ f := by
              simp [hf]
            have h₂ : (snd G (G ⊗ X) ≫ act G X) ≫ f = snd G (G ⊗ X) ≫ snd G X ≫ f := by
              simp [hf]
            have e₁ := D.pullHom_hom (i₁ := PUnit.unit) (i₂ := PUnit.unit)
              ((α_ G G X).inv ≫ μ[G] ▷ X) (act G X ≫ f)
              (snd G (G ⊗ X) ≫ snd G X ≫ f) (by rw [← Category.assoc, h₀, h₁])
              (act G X) (snd G X) rfl hf.symm (G ◁ act G X ≫ act G X)
              (snd G (G ⊗ X) ≫ snd G X) h₀ (by simp)
            have e₂ := D.pullHom_hom (i₁ := PUnit.unit) (i₂ := PUnit.unit)
              (G ◁ act G X) (act G X ≫ f)
              (snd G (G ⊗ X) ≫ snd G X ≫ f) (by rw [← Category.assoc, h₁])
              (act G X) (snd G X) rfl hf.symm (G ◁ act G X ≫ act G X)
              (snd G (G ⊗ X) ≫ act G X) rfl (by simp)
            have e₃ := D.pullHom_hom (i₁ := PUnit.unit) (i₂ := PUnit.unit)
              (snd G (G ⊗ X)) (act G X ≫ f)
              (snd G (G ⊗ X) ≫ snd G X ≫ f) (by rw [← Category.assoc, h₂])
              (act G X) (snd G X) rfl hf.symm (snd G (G ⊗ X) ≫ act G X)
              (snd G (G ⊗ X) ≫ snd G X) rfl rfl
            refine e₁.trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) e₂.symm e₃.symm))
            exact (D.hom_comp _ _ _ _ _ _ _).symm }
      map φ :=
        { hom := φ.hom PUnit.unit
          comm := φ.comm (act G X ≫ f) (act G X) (snd G X) rfl hf.symm }
      map_id D := (Hom.mk.injEq _ _ _ _).mpr (Pseudofunctor.DescentData.id_hom D PUnit.unit)
      map_comp φ ψ := (Hom.mk.injEq _ _ _ _).mpr (Pseudofunctor.DescentData.comp_hom φ ψ PUnit.unit) }

end EquivariantObject

/-- `π : X ⟶ Y` is a Zariski locally trivial principal `G`-bundle, so that `Y = X/G`: it is `G`-invariant, and every point
of `Y` has an open neighbourhood `U` with a `G`-equivariant isomorphism from `G × U` to the preimage of `U`, over `U`.
The isomorphism is given as a morphism `φ : G × U ⟶ X` which makes the square over `U ⟶ Y` cartesian. -/
structure IsPrincipalBundle {k : Type u} [Field k] {G X Y : Var k} [GrpObj G] [ModObj G X]
    (π : X ⟶ Y) : Prop where
  invariant : act G X ≫ π = snd G X ≫ π
  locallyTrivial : ∀ y : Y.obj.left, ∃ U : Y.obj.left.Opens, y ∈ U ∧
    ∃ φ : G.obj ⊗ Over.mk (U.ι ≫ Y.obj.hom) ⟶ X.obj,
      IsPullback φ (snd G.obj (Over.mk (U.ι ≫ Y.obj.hom))) π.hom (Over.homMk U.ι) ∧
      μ[G].hom ▷ Over.mk (U.ι ≫ Y.obj.hom) ≫ φ =
        (α_ G.obj G.obj (Over.mk (U.ι ≫ Y.obj.hom))).hom ≫ G.obj ◁ φ ≫ (act G X).hom

end Equivariant

theorem main :
    ∀ (k : Type u) [Field k],
    ∃ (V : Type (u + 1)) (_ : Category.{u} V) (_ : ModelCategory V)
      (J : SimplicialObject (Var k) ⥤ V) (_ : J.Full) (_ : J.Faithful)
      (Mod : Pseudofunctor (LocallyDiscrete Vᵒᵖ) Cat.{u, u + 1})
      (e : Pseudofunctor.StrongTrans
        ((SimplicialObject.const (Var k) ⋙ J).op.toPseudofunctor.comp Mod) (modules k)),
      -- step 2, for an ordinary variety
      (∀ X : Var k,
        (e.app (.mk (op X))).toFunctor.Full ∧ (e.app (.mk (op X))).toFunctor.Faithful ∧
        ∀ M, (e.app (.mk (op X))).toFunctor.essImage M ↔ IsQCoh X M) ∧
      -- step 2, for the action simplicial object
      (∀ (G X : Var k) [GrpObj G] [ModObj G X],
        ∃ E : Mod.obj (.mk (op (J.obj (actionSimplicial G X)))) ⥤ EquivariantObject (modules k) G X,
          E.Full ∧ E.Faithful ∧ (∀ M, E.essImage M ↔ IsQCoh X M.obj) ∧
          Nonempty (E ⋙ EquivariantObject.forget (modules k) G X ≅
            (Mod.map (J.map (fromConst (G := G) (X := X))).op.toLoc).toFunctor ⋙
              (e.app (.mk (op X))).toFunctor) ∧
          ∀ (Y : Var k) (f : X ⟶ Y) (hf : act G X ≫ f = snd G X ≫ f),
            Nonempty ((Mod.map (J.map (augmentation f hf)).op.toLoc).toFunctor ⋙ E ≅
              (e.app (.mk (op Y))).toFunctor ⋙ EquivariantObject.invariantPullback (modules k) f hf)) ∧
      -- step 3
      (∀ (G X Y : Var k) [GrpObj G] [ModObj G X] (π : X ⟶ Y) (hπ : IsPrincipalBundle (G := G) π),
        WeakEquivalence (J.map (augmentation (G := G) π hπ.invariant))) ∧
      -- step 4
      (∀ (A B : V) (f : A ⟶ B), WeakEquivalence f → (Mod.map f.op.toLoc).toFunctor.IsEquivalence) := by
  sorry

end OMA.S_mo_72025
