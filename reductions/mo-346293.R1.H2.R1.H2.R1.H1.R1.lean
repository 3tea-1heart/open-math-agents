import OMAReductions.R_mo_346293_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-346293.R1.H2.R1.H2.R1.H1.R1 of step mo-346293.R1.H2.R1.H2.R1.H1
-- Credit: @bigdegenenergy
-- Reduces vanishing of higher sheaf cohomology of holomorphic functions on arbitrary
-- convex chart opens of complex manifolds to:
--   H1: vanishing on open polydiscs in C^N (strictly easier: no manifolds, no charts,
--       no general convex domains, no Hahn-Banach, no Oka embedding, no Milnor lim^1;
--       follows directly from the textbook Dolbeault-Grothendieck lemma on polydiscs),
--   H2: Hahn-Banach exhaustion of convex open sets in C^d by disc-polytopes (proved in R1.H2),
--   H3: iterated Cauchy polynomial approximation, uniform holomorphic series limit,
--       and Hadamard division lemma on C^N (proved in R1.H3).

noncomputable section

namespace OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1

open CategoryTheory TopologicalSpace Opposite Limits Metric Set Filter
open scoped Manifold ContDiff Classical Topology

/-- H1: Higher sheaf cohomology of holomorphic functions vanishes on every open polydisc in `ℂ^N`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℂ) (r : Fin N → ℝ), (∀ j, 0 < r j) →
    ∀ (U : Opens (Fin N → ℂ)), (U : Set (Fin N → ℂ)) = {z | ∀ j, ‖z j - c j‖ < r j} →
      ∀ k : ℕ, Subsingleton (
        ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ))) AddCommGrpCat.{0}).obj
          ((smoothSheafCommRing (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) (Fin N → ℂ) ℂ).obj ⋙
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))).H' (k + 1) U)

/-- H2: Every nonempty convex open subset of `ℂ^d` is an exhaustion by compactly contained disc-polytopes. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Opens (Fin d → ℂ)), (Ω : Set (Fin d → ℂ)).Nonempty →
    Convex ℝ (Ω : Set (Fin d → ℂ)) →
    ∃ (m : ℕ → ℕ)
      (L : ∀ n, Fin (m n) → (Fin d → ℂ) →L[ℂ] ℂ)
      (c : ∀ n, Fin (d + m n) → ℂ)
      (r : ∀ n, Fin (d + m n) → ℝ),
      (∀ n j, 0 < r n j) ∧
      (∀ n, closure {z : Fin d → ℂ | ∀ j, ‖Fin.addCases z (fun i => L n i z) j - c n j‖ < r n j} ⊆
        {z : Fin d → ℂ | ∀ j, ‖Fin.addCases z (fun i => L (n + 1) i z) j - c (n + 1) j‖ < r (n + 1) j}) ∧
      (∀ n, {z : Fin d → ℂ | ∀ j, ‖Fin.addCases z (fun i => L n i z) j - c n j‖ < r n j} ⊆ (Ω : Set (Fin d → ℂ))) ∧
      (⋃ n, {z : Fin d → ℂ | ∀ j, ‖Fin.addCases z (fun i => L n i z) j - c n j‖ < r n j}) = (Ω : Set (Fin d → ℂ))

/-- H3: Three standard analytic lemmas on `ℂ^N`: polydisc entire approximation, uniform holomorphic
series limit, and Hadamard division along the last coordinate. -/
def H3 : Prop :=
  (∀ (N : ℕ) (c : Fin N → ℂ) (r r' : Fin N → ℝ),
    (∀ j, 0 < r' j) → (∀ j, r' j < r j) →
    ∀ (f : (Fin N → ℂ) → ℂ), ContDiffOn ℂ ∞ f {z | ∀ j, ‖z j - c j‖ < r j} →
    ∀ ε : ℝ, 0 < ε →
      ∃ g : (Fin N → ℂ) → ℂ, ContDiff ℂ ∞ g ∧
        ∀ z ∈ {z | ∀ j, ‖z j - c j‖ < r' j}, ‖f z - g z‖ < ε) ∧
  (∀ (N : ℕ) (U : Opens (Fin N → ℂ)) (f : ℕ → (Fin N → ℂ) → ℂ) (u : ℕ → ℝ),
    Summable u → (∀ k, ContDiffOn ℂ ∞ (f k) (U : Set (Fin N → ℂ))) →
    (∀ k, ∀ z ∈ (U : Set (Fin N → ℂ)), ‖f k z‖ ≤ u k) →
      ContDiffOn ℂ ∞ (fun z => ∑' k, f k z) (U : Set (Fin N → ℂ))) ∧
  (∀ (N : ℕ) (U : Opens (Fin (N + 1) → ℂ)) (p : Fin (N + 1) → ℂ),
    p ∈ (U : Set (Fin (N + 1) → ℂ)) → p (Fin.last N) = 0 →
    ∀ (f : (Fin (N + 1) → ℂ) → ℂ), ContDiffOn ℂ ∞ f (U : Set (Fin (N + 1) → ℂ)) →
    (∀ z ∈ (U : Set (Fin (N + 1) → ℂ)), z (Fin.last N) = 0 → f z = 0) →
      ∃ (V : Opens (Fin (N + 1) → ℂ)) (q : (Fin (N + 1) → ℂ) → ℂ),
        p ∈ (V : Set (Fin (N + 1) → ℂ)) ∧ V ≤ U ∧ ContDiffOn ℂ ∞ q (V : Set (Fin (N + 1) → ℂ)) ∧
        ∀ z ∈ (V : Set (Fin (N + 1) → ℂ)), f z = z (Fin.last N) * q z)

section Helpers

private def holoSheaf (N : ℕ) : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (Fin N → ℂ)) :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ))) AddCommGrpCat.{0}).obj
    ((smoothSheafCommRing (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) (Fin N → ℂ) ℂ).obj ⋙
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))

private def polydisc {N : ℕ} (c : Fin N → ℂ) (r : Fin N → ℝ) : Opens (Fin N → ℂ) :=
  ⟨{z | ∀ j, ‖z j - c j‖ < r j}, by
    have : {z : Fin N → ℂ | ∀ j, ‖z j - c j‖ < r j} = ⋂ j, {z | ‖z j - c j‖ < r j} := by
      ext z; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const⟩

private def embed {d m : ℕ} (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) :
    (Fin d → ℂ) → (Fin (d + m) → ℂ) :=
  fun z => Fin.addCases z (fun j => L j z)

private lemma continuous_embed {d m : ℕ} (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) :
    Continuous (embed L) := by
  refine continuous_pi fun k => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa [embed] using continuous_apply i
  · simpa [embed] using (L j).continuous

private lemma contDiff_embed {d m : ℕ} (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) :
    ContDiff ℂ ∞ (embed L) := by
  refine contDiff_pi.mpr fun k => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · have : (fun z : Fin d → ℂ => embed L z (Fin.castAdd m i)) = fun z => z i := by
      ext z; simp [embed]
    rw [this]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).contDiff
  · have : (fun z : Fin d → ℂ => embed L z (Fin.natAdd d j)) = fun z => L j z := by
      ext z; simp [embed]
    rw [this]
    exact (L j).contDiff

private def discPolytope {d m : ℕ} (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ)
    (c : Fin (d + m) → ℂ) (r : Fin (d + m) → ℝ) : Opens (Fin d → ℂ) :=
  ⟨embed L ⁻¹' (polydisc c r : Set (Fin (d + m) → ℂ)),
    (polydisc c r).isOpen.preimage (continuous_embed L)⟩

/-! Section 1: Abelian sheaf cohomology helpers -/

private abbrev AbSh (X : TopCat.{0}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

private def restrictSh {X : TopCat.{0}} (U : Opens X) : AbSh X ⥤ AbSh (TopCat.of ↥U) :=
  U.sheafRestrict (C := AddCommGrpCat.{0})

private def pushSh {Z Y : TopCat.{0}} (f : Z ⟶ Y) : AbSh Z ⥤ AbSh Y :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} f

private instance restrictSh_preservesZero {X : TopCat.{0}} (U : Opens X) :
    (restrictSh U).PreservesZeroMorphisms where
  map_zero _ _ := by ext V; rfl

private instance pushSh_preservesZero {Z Y : TopCat.{0}} (f : Z ⟶ Y) :
    (pushSh f).PreservesZeroMorphisms where
  map_zero _ _ := by ext V; rfl

private abbrev freeSheaf {X : TopCat.{0}} (U : Opens X) : AbSh X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

private abbrev constZ (X : TopCat.{0}) : AbSh X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift.{0} ℤ))

private lemma subsingleton_ext_of_isZero_left {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {P F : C} (hP : IsZero P) (n : ℕ) : Subsingleton (Abelian.Ext P F n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : x = (Abelian.Ext.mk₀ (𝟙 P)).comp x (zero_add n) := by simp
  rw [h1, hP.eq_of_src (𝟙 P) 0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]

private lemma subsingleton_ext_of_injective {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    (P F : C) [Injective F] (n : ℕ) : Subsingleton (Abelian.Ext P F (n + 1)) :=
  subsingleton_of_forall_eq 0 fun x => Abelian.Ext.eq_zero_of_injective x

private lemma subsingleton_ext_X₁_of_ext_X₂_X₃ {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    (P : C) {S : ShortComplex C} (hS : S.ShortExact) (k : ℕ)
    (h₂ : Subsingleton (Abelian.Ext P S.X₂ (k + 1)))
    (h₃ : Subsingleton (Abelian.Ext P S.X₃ k)) :
    Subsingleton (Abelian.Ext P S.X₁ (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ P hS x (h₂.elim _ 0) (n₀ := k) rfl
  rw [h₃.elim y 0] at hy
  simpa using hy.symm

private lemma ext_eq_zero_of_lift {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {P : C} {S : ShortComplex C} (hS : S.ShortExact)
    {x : Abelian.Ext P S.X₁ 1} {y : Abelian.Ext P S.X₃ 0} {z : Abelian.Ext P S.X₂ 0}
    (hy : y.comp hS.extClass (zero_add 1) = x)
    (hz : z.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y) : x = 0 := by
  rw [← hy, ← hz, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
  exact Abelian.Ext.comp_zero _ _ _ _ _

private lemma subsingleton_ext_X₃_of_ext_X₂_X₁ {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    (P : C) {S : ShortComplex C} (hS : S.ShortExact) (k : ℕ)
    (h₂ : Subsingleton (Abelian.Ext P S.X₂ k))
    (h₁ : Subsingleton (Abelian.Ext P S.X₁ (k + 1))) :
    Subsingleton (Abelian.Ext P S.X₃ k) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ P hS x (n₁ := k + 1) rfl (h₁.elim _ 0)
  rw [h₂.elim y 0] at hy
  simpa using hy.symm

private def freeSheafHomEquiv {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) : (freeSheaf U ⟶ F) ≃ F.obj.obj (op U) :=
  let e1 := (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F
  let e2 : ((yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F.obj) ≃
      (yoneda.obj U ⟶ F.obj ⋙ forget AddCommGrpCat.{0}) :=
    (AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv _ _
  let e3 := yonedaEquiv (F := F.obj ⋙ forget AddCommGrpCat.{0}) (X := U)
  e1.trans (e2.trans e3)

private lemma freeSheafHomEquiv_apply {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) (f : freeSheaf U ⟶ F) :
    freeSheafHomEquiv U F f =
      (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
        _ F f).app (op U)) (FreeAbelianGroup.of (𝟙 U)) := rfl

private def freeSheafHomAddEquiv {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) : (freeSheaf U ⟶ F) ≃+ F.obj.obj (op U) :=
  AddEquiv.mk' (freeSheafHomEquiv U F) fun f g => by
    simp only [freeSheafHomEquiv_apply]
    have h := ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homAddEquiv
      (yoneda.obj U ⋙ AddCommGrpCat.free) F).map_add f g
    exact congrArg (fun k => (k.app (op U)) (FreeAbelianGroup.of (𝟙 U))) h

private lemma freeSheafHomAddEquiv_naturality {X : TopCat.{0}} (U : Opens X)
    {F G : AbSh X} (φ : F ⟶ G) (f : freeSheaf U ⟶ F) :
    freeSheafHomAddEquiv U G (f ≫ φ) = φ.hom.app (op U) (freeSheafHomAddEquiv U F f) := by
  change freeSheafHomEquiv U G (f ≫ φ) = _
  simp only [freeSheafHomEquiv_apply]
  rw [Adjunction.homEquiv_naturality_right]
  rfl

private lemma freeSheafHomAddEquiv_map {X : TopCat.{0}} {V U : Opens X} (h : V ⟶ U)
    (F : AbSh X) (f : freeSheaf U ⟶ F) :
    freeSheafHomAddEquiv V F
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) ≫ f) =
      F.obj.map h.op (freeSheafHomAddEquiv U F f) := by
  change freeSheafHomEquiv V F _ = _
  simp only [freeSheafHomEquiv_apply]
  rw [Adjunction.homEquiv_naturality_left]
  set α := (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F f
  have h1 := congrArg (fun k => k (FreeAbelianGroup.of (𝟙 U))) (α.naturality h.op)
  dsimp [NatTrans.comp_app, AddCommGrpCat.free_map_coe] at h1 ⊢
  change (α.app (op V)) (FreeAbelianGroup.map (fun g : U ⟶ U => h ≫ g) (FreeAbelianGroup.of (𝟙 U))) =
    (F.obj.map h.op) ((α.app (op U)) (FreeAbelianGroup.of (𝟙 U))) at h1
  have h3 : FreeAbelianGroup.map (fun g : U ⟶ U => h ≫ g) (FreeAbelianGroup.of (𝟙 U)) =
      FreeAbelianGroup.of h := by simp [FreeAbelianGroup.map_of_apply]
  rw [h3] at h1
  exact h1

private lemma freeAbelianGroup_map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  classical
  intro a b hab
  by_cases hα : Nonempty α
  · let : Nonempty α := hα
    let g : β → FreeAbelianGroup α := fun y =>
      if h : ∃ x, f x = y then FreeAbelianGroup.of h.choose else 0
    have hgf : ∀ x : α, FreeAbelianGroup.lift g (FreeAbelianGroup.map f (FreeAbelianGroup.of x)) =
        FreeAbelianGroup.of x := by
      intro x
      simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, g]
      have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
      rw [dif_pos hx, hf hx.choose_spec]
    have hcomp : FreeAbelianGroup.lift g ∘ FreeAbelianGroup.map f = id := by
      ext x
      have : (FreeAbelianGroup.lift g).comp (FreeAbelianGroup.map f) = AddMonoidHom.id _ :=
        FreeAbelianGroup.lift_ext _ _ hgf
      exact DFunLike.congr_fun this x
    calc a = FreeAbelianGroup.lift g (FreeAbelianGroup.map f a) := (congrFun hcomp a).symm
      _ = FreeAbelianGroup.lift g (FreeAbelianGroup.map f b) := congrArg _ hab
      _ = b := congrFun hcomp b
  · have : IsEmpty α := not_nonempty_iff.mp hα
    exact Subsingleton.elim a b

private lemma mono_freeSheaf_map {X : TopCat.{0}} {V U : Opens X} (h : V ⟶ U) :
    Mono ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)) := by
  have hmono_pre : Mono (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) := by
    have : ∀ W, Mono ((Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free).app W) := fun W => by
      rw [AddCommGrpCat.mono_iff_injective]
      have hinj : Function.Injective ((yoneda.map h).app W) := fun f g _ =>
        Subsingleton.elim (α := W.unop ⟶ V) f g
      exact freeAbelianGroup_map_injective hinj
    exact NatTrans.mono_of_mono_app _
  exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map_mono _

private instance isFlasque_of_injective {X : TopCat.{0}} (I : AbSh X)
    [Injective I] : TopCat.Presheaf.IsFlasque (X := X) I.obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let h := i.unop
    let m := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)
    have : Mono m := mono_freeSheaf_map h
    let g : freeSheaf V.unop ⟶ I := (freeSheafHomAddEquiv V.unop I).symm s
    let f : freeSheaf U.unop ⟶ I := Injective.factorThru g m
    refine ⟨freeSheafHomAddEquiv U.unop I f, ?_⟩
    change I.obj.map h.op (freeSheafHomAddEquiv U.unop I f) = s
    rw [← freeSheafHomAddEquiv_map h I f, Injective.comp_factorThru]
    exact (freeSheafHomAddEquiv V.unop I).apply_symm_apply s

private def H'_zero_equiv {X : TopCat.{0}} (F : AbSh X) (U : Opens X) :
    Abelian.Ext (freeSheaf U) F 0 ≃+ F.obj.obj (op U) :=
  Abelian.Ext.addEquiv₀.trans (freeSheafHomAddEquiv U F)

private lemma H'_zero_equiv_naturality {X : TopCat.{0}} {F G : AbSh X} (φ : F ⟶ G) (U : Opens X)
    (x : Abelian.Ext (freeSheaf U) F 0) :
    H'_zero_equiv G U (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      φ.hom.app (op U) (H'_zero_equiv F U x) := by
  dsimp [H'_zero_equiv]
  have h : Abelian.Ext.addEquiv₀ (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      Abelian.Ext.addEquiv₀ x ≫ φ := by
    apply (Abelian.Ext.mk₀_bijective (freeSheaf U) G).injective
    change Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0))) =
      Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x ≫ φ)
    rw [Abelian.Ext.mk₀_homEquiv₀_apply, ← Abelian.Ext.mk₀_comp_mk₀,
      Abelian.Ext.mk₀_homEquiv₀_apply]
  rw [h, freeSheafHomAddEquiv_naturality]

private def H_zero_equiv {X : TopCat.{0}} (F : AbSh X) :
    Abelian.Ext (constZ X) F 0 ≃+ F.obj.obj (op (⊤ : Opens X)) :=
  CategoryTheory.Sheaf.H.equiv₀ F (isTerminalTop : IsTerminal (⊤ : Opens X))

private lemma H_zero_equiv_naturality {X : TopCat.{0}} {F G : AbSh X} (φ : F ⟶ G)
    (x : Abelian.Ext (constZ X) F 0) :
    H_zero_equiv G (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      φ.hom.app (op (⊤ : Opens X)) (H_zero_equiv F x) := by
  have h := CategoryTheory.Sheaf.H.equiv₀_naturality (F := F) (G := G)
    (isTerminalTop : IsTerminal (⊤ : Opens X)) φ x
  rw [CategoryTheory.Sheaf.H.map_apply] at h
  exact h.symm

private lemma subsingleton_H_of_iso {X : TopCat.{0}} {F G : AbSh X}
    (e : F ≅ G) (n : ℕ) (h : Subsingleton (G.H n)) : Subsingleton (F.H n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x.comp (Abelian.Ext.mk₀ e.hom) (add_zero n) = 0 := h.elim _ 0
  have := congrArg (fun y : G.H n => y.comp (Abelian.Ext.mk₀ e.inv) (add_zero n)) hx
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    e.hom_inv_id] at this
  simpa using this

private lemma subsingleton_H'_of_iso {X : TopCat.{0}} {F G : AbSh X}
    (e : F ≅ G) (U : Opens X) (n : ℕ) (h : Subsingleton (G.H' n U)) : Subsingleton (F.H' n U) := by
  let e' := ((Sheaf.cohomologyPresheafFunctor _ n).mapIso e).app (op U)
  exact e'.addCommGroupIsoToAddEquiv.injective.subsingleton

private theorem empty_case {X : TopCat.{0}} (F : AbSh X)
    (U : Opens X) (hU : IsEmpty ↥U) (k : ℕ) : Subsingleton (F.H' (k + 1) U) := by
  have hUbot : U = ⊥ := by
    ext x; exact ⟨fun hx => hU.false ⟨x, hx⟩, fun hx => False.elim hx⟩
  subst hUbot
  have hzero : IsZero (freeSheaf (X := X) ⊥) := by
    rw [IsZero.iff_id_eq_zero]
    apply (freeSheafHomEquiv (⊥ : Opens X) (freeSheaf ⊥)).injective
    have hterm : IsTerminal ((freeSheaf (⊥ : Opens X)).obj.obj (op (⊥ : Opens X))) :=
      TopCat.Sheaf.isTerminalOfEmpty (X := X) (freeSheaf ⊥)
    have hsub : Subsingleton ((freeSheaf (⊥ : Opens X)).obj.obj (op (⊥ : Opens X))) :=
      ⟨fun a b => by
        have h := hterm.hom_ext
          (AddCommGrpCat.ofHom (zmultiplesHom _ a))
          (AddCommGrpCat.ofHom (zmultiplesHom _ b))
        simpa using congrArg (fun f => f (1 : ℤ)) h⟩
    exact hsub.elim _ _
  exact subsingleton_ext_of_isZero_left hzero (k + 1)

private theorem subsingleton_H_of_isFlasque {X : TopCat.{0}} :
    ∀ (k : ℕ) (F : AbSh X) [TopCat.Presheaf.IsFlasque (X := X) F.obj],
      Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro F hF
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ X) hS x
      (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    have hsurj : Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) :=
      (AddCommGrpCat.epi_iff_surjective _).mp
        (TopCat.Sheaf.IsFlasque.epi_of_shortExact (X := X) (U := ⊤) (S := S) hS)
    obtain ⟨t, ht⟩ := hsurj (H_zero_equiv S.X₃ y)
    let y' : Abelian.Ext (constZ X) S.X₂ 0 := (H_zero_equiv S.X₂).symm t
    have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H_zero_equiv S.X₃).injective
      rw [H_zero_equiv_naturality S.g y']
      simp [y', ht]
    rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    simp
  | succ k ih =>
    intro F hF
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := X) S.X₃.obj :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (X := X) (S := S) hS
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ X) hS (k + 1)
      (subsingleton_ext_of_injective _ _ _) (ih S.X₃)

/-! Section 2: Open restriction and closed-embedding pushforward invariance -/

private lemma exact_iff_stalks {X : TopCat.{0}} (S : ShortComplex (AbSh X)) :
    S.Exact ↔ ∀ x : X,
      (ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom)
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.g.hom)
        (by
          rw [← Functor.map_comp]
          have hz : S.f.hom ≫ S.g.hom = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom) S.zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map_zero S.X₁.obj S.X₃.obj)).Exact :=
  TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S

private def opensImg {X : TopCat.{0}} (U : Opens X) : Opens (TopCat.of ↥U) ⥤ Opens X :=
  U.isOpenEmbedding.isOpenMap.functor

private def opensPre {X : TopCat.{0}} (U : Opens X) (W : Opens X) : Opens (TopCat.of ↥U) :=
  (Opens.map (TopCat.ofHom (ContinuousMap.mk Subtype.val continuous_subtype_val) :
    TopCat.of ↥U ⟶ X)).obj W

private def opensImg_pre_le {X : TopCat.{0}} (U : Opens X) (W : Opens X) :
    (opensImg U).obj (opensPre U W) ⟶ W :=
  homOfLE fun _ hx => by rcases hx with ⟨y, hy, rfl⟩; exact hy

private lemma opensPre_img_eq {X : TopCat.{0}} (U : Opens X) (V : Opens (TopCat.of ↥U)) :
    V = opensPre U ((opensImg U).obj V) := by
  ext y
  exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨z, hz, heq⟩ => Subtype.ext heq ▸ hz⟩

private def stalkDesc {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X) (y : X)
    {A : AddCommGrpCat.{0}}
    (f : ∀ (V : Opens X), y ∈ V → (F.obj (op V) ⟶ A))
    (hf : ∀ {V W : Opens X} (i : V ⟶ W) (hV : y ∈ V), F.map i.op ≫ f V hV = f W (i.le hV)) :
    F.stalk y ⟶ A :=
  colimit.desc ((OpenNhds.inclusion y).op ⋙ F)
    { pt := A
      ι :=
        { app := fun V => f V.unop.1 V.unop.2
          naturality := fun V W i => by
            have h := hf (homOfLE i.unop.down.down) W.unop.2
            change F.map (homOfLE i.unop.down.down).op ≫ f W.unop.1 W.unop.2 =
              f V.unop.1 V.unop.2 ≫ 𝟙 A
            rw [Category.comp_id]
            exact h } }

private lemma germ_stalkDesc {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X) (y : X)
    {A : AddCommGrpCat.{0}}
    (f : ∀ (V : Opens X), y ∈ V → (F.obj (op V) ⟶ A))
    (hf : ∀ {V W : Opens X} (i : V ⟶ W) (hV : y ∈ V), F.map i.op ≫ f V hV = f W (i.le hV))
    (V : Opens X) (hV : y ∈ V) :
    F.germ V y hV ≫ stalkDesc F y f hf = f V hV :=
  colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ F)
    (c := { pt := A
            ι := { app := fun W => f W.unop.1 W.unop.2
                   naturality := fun W₁ W₂ i => by
                     have h := hf (homOfLE i.unop.down.down) W₂.unop.2
                     change F.map (homOfLE i.unop.down.down).op ≫ f W₂.unop.1 W₂.unop.2 =
                       f W₁.unop.1 W₁.unop.2 ≫ 𝟙 A
                     rw [Category.comp_id]
                     exact h } })
    (op (⟨V, hV⟩ : OpenNhds y))

private abbrev shPre {X : TopCat.{0}} (F : AbSh X) : TopCat.Presheaf AddCommGrpCat.{0} X := F.obj

private abbrev restrictPre {X : TopCat.{0}} (U : Opens X) (F : AbSh X) :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of ↥U) :=
  (U.sheafRestrict.obj F).obj

private def stalkRestrictHom {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U) :
    (restrictPre U F).stalk y ⟶ (shPre F).stalk y.val :=
  stalkDesc (restrictPre U F) y
    (fun V hV => (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩)
    (fun i hV => (shPre F).germ_res ((opensImg U).map i) y.val ⟨y, hV, rfl⟩)

private lemma stalkRestrictHom_germ {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    (V : Opens (TopCat.of ↥U)) (hV : y ∈ V) :
    (restrictPre U F).germ V y hV ≫ stalkRestrictHom U F y =
      (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
  germ_stalkDesc (restrictPre U F) y
    (fun W hW => (shPre F).germ ((opensImg U).obj W) y.val ⟨y, hW, rfl⟩)
    (fun i hW => (shPre F).germ_res ((opensImg U).map i) y.val ⟨y, hW, rfl⟩) V hV

private lemma stalkRestrictInv_compat {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    {V W : Opens X} (i : V ⟶ W) (hV : y.val ∈ V) :
    (shPre F).map i.op ≫
      ((shPre F).map (opensImg_pre_le U V).op ≫
        (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV)) =
      (shPre F).map (opensImg_pre_le U W).op ≫
        (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) := by
  let hle : opensPre U V ⟶ opensPre U W := homOfLE fun z hz => i.le hz
  have hcomm : opensImg_pre_le U V ≫ i = (opensImg U).map hle ≫ opensImg_pre_le U W :=
    Subsingleton.elim _ _
  have hm : (shPre F).map i.op ≫ (shPre F).map (opensImg_pre_le U V).op =
      (shPre F).map (opensImg_pre_le U W).op ≫ (shPre F).map ((opensImg U).map hle).op := by
    rw [← (shPre F).map_comp, ← (shPre F).map_comp, ← op_comp, ← op_comp, hcomm]
  have h1 : (shPre F).map ((opensImg U).map hle).op ≫
      (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) =
      (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) :=
    TopCat.Presheaf.germ_res (restrictPre U F) hle y (show y ∈ opensPre U V from hV)
  calc (shPre F).map i.op ≫
          ((shPre F).map (opensImg_pre_le U V).op ≫
            (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV))
      = ((shPre F).map i.op ≫ (shPre F).map (opensImg_pre_le U V).op) ≫
          (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) :=
          (Category.assoc _ _ _).symm
    _ = ((shPre F).map (opensImg_pre_le U W).op ≫ (shPre F).map ((opensImg U).map hle).op) ≫
          (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) :=
          CategoryTheory.eq_whisker hm _
    _ = (shPre F).map (opensImg_pre_le U W).op ≫
          ((shPre F).map ((opensImg U).map hle).op ≫
            (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV)) :=
          Category.assoc _ _ _
    _ = (shPre F).map (opensImg_pre_le U W).op ≫
          (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) :=
          CategoryTheory.whisker_eq _ h1

private def stalkRestrictInv {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U) :
    (shPre F).stalk y.val ⟶ (restrictPre U F).stalk y :=
  stalkDesc (shPre F) y.val
    (fun W hW => (shPre F).map (opensImg_pre_le U W).op ≫
      (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW))
    (fun i hV => stalkRestrictInv_compat U F y i hV)

private lemma stalkRestrictInv_germ {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    (W : Opens X) (hW : y.val ∈ W) :
    (shPre F).germ W y.val hW ≫ stalkRestrictInv U F y =
      (shPre F).map (opensImg_pre_le U W).op ≫
        (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW) :=
  germ_stalkDesc (shPre F) y.val
    (fun W' hW' => (shPre F).map (opensImg_pre_le U W').op ≫
      (restrictPre U F).germ (opensPre U W') y (show y ∈ opensPre U W' from hW'))
    (fun i hV => stalkRestrictInv_compat U F y i hV) W hW

private def stalkRestrictIso {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U) :
    (restrictPre U F).stalk y ≅ (shPre F).stalk y.val where
  hom := stalkRestrictHom U F y
  inv := stalkRestrictInv U F y
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, ← Category.assoc, stalkRestrictHom_germ]
    refine (stalkRestrictInv_germ U F y ((opensImg U).obj V) ⟨y, hV, rfl⟩).trans ?_
    have hVeq : V = opensPre U ((opensImg U).obj V) := opensPre_img_eq U V
    have hmap : (shPre F).map (opensImg_pre_le U ((opensImg U).obj V)).op =
        (restrictPre U F).map (eqToHom hVeq.symm).op := by
      change (shPre F).map _ = (shPre F).map ((opensImg U).map (eqToHom hVeq.symm)).op
      congr 2
    rw [hmap]
    exact TopCat.Presheaf.germ_res (restrictPre U F) (eqToHom hVeq.symm) y
      (show y ∈ opensPre U ((opensImg U).obj V) from hVeq ▸ hV)
  inv_hom_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro W hW
    rw [Category.comp_id, ← Category.assoc]
    have h1 := stalkRestrictInv_germ U F y W hW
    have h2 := stalkRestrictHom_germ U F y (opensPre U W) (show y ∈ opensPre U W from hW)
    calc ((shPre F).germ W y.val hW ≫ stalkRestrictInv U F y) ≫ stalkRestrictHom U F y
        = ((shPre F).map (opensImg_pre_le U W).op ≫
            (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW)) ≫
            stalkRestrictHom U F y := CategoryTheory.eq_whisker h1 _
      _ = (shPre F).map (opensImg_pre_le U W).op ≫
            ((restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW) ≫
              stalkRestrictHom U F y) := Category.assoc _ _ _
      _ = (shPre F).map (opensImg_pre_le U W).op ≫
            (shPre F).germ ((opensImg U).obj (opensPre U W)) y.val ⟨y, hW, rfl⟩ :=
            CategoryTheory.whisker_eq _ h2
      _ = (shPre F).germ W y.val hW :=
            TopCat.Presheaf.germ_res (shPre F) (opensImg_pre_le U W) y.val ⟨y, hW, rfl⟩

private lemma stalkRestrictIso_hom_naturality {X : TopCat.{0}} (U : Opens X)
    {F G : AbSh X} (φ : F ⟶ G) (y : ↥U) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) ≫
        (stalkRestrictIso U G y).hom =
      (stalkRestrictIso U F y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map (φ.hom : shPre F ⟶ shPre G) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hV
  have h1 : (restrictPre U F).germ V y hV ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) =
      ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G).app (op V) ≫
        (restrictPre U G).germ V y hV :=
    TopCat.Presheaf.stalkFunctor_map_germ V y hV
      ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G)
  have h2 : (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map (φ.hom : shPre F ⟶ shPre G) =
      (φ.hom : shPre F ⟶ shPre G).app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    TopCat.Presheaf.stalkFunctor_map_germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩
      (φ.hom : shPre F ⟶ shPre G)
  have hgG : (restrictPre U G).germ V y hV ≫ (stalkRestrictIso U G y).hom =
      (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    stalkRestrictHom_germ U G y V hV
  have hgF : (restrictPre U F).germ V y hV ≫ (stalkRestrictIso U F y).hom =
      (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    stalkRestrictHom_germ U F y V hV
  have hleft : (restrictPre U F).germ V y hV ≫
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) ≫
        (stalkRestrictIso U G y).hom) =
      φ.hom.app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    (Category.assoc _ _ _).symm.trans <|
      (CategoryTheory.eq_whisker h1 _).trans <|
        (Category.assoc _ _ _).trans (CategoryTheory.whisker_eq _ hgG)
  have hright : (restrictPre U F).germ V y hV ≫
      ((stalkRestrictIso U F y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map
          (φ.hom : shPre F ⟶ shPre G)) =
      φ.hom.app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    (Category.assoc _ _ _).symm.trans <| (CategoryTheory.eq_whisker hgF _).trans h2
  exact hleft.trans hright.symm

private instance sheafRestrict_preservesZero {X : TopCat.{0}} (U : Opens X) :
    (U.sheafRestrict (C := AddCommGrpCat.{0})).PreservesZeroMorphisms where
  map_zero _ _ := by ext V; rfl

private lemma sheafRestrict_shortExact {X : TopCat.{0}} (U : Opens X)
    {S : ShortComplex (AbSh X)} (hS : S.ShortExact) :
    (S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).ShortExact := by
  have : Mono S.f := hS.mono_f
  have hmono : Mono ((S.map U.sheafRestrict).f) := by
    have hpre : Mono (U.sheafRestrict.map S.f).hom := by
      have : Mono S.f.hom :=
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map_mono S.f
      have : ∀ W, Mono ((U.sheafRestrict.map S.f).hom.app W) := fun W => by
        change Mono (S.f.hom.app _); infer_instance
      exact NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf (Opens.grothendieckTopology ↥U) AddCommGrpCat.{0}).mono_of_mono_map hpre
  have hexact : (S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).Exact := by
    apply (exact_iff_stalks (X := TopCat.of ↥U) _).mpr
    intro y
    have hX := (exact_iff_stalks S).mp hS.exact y.val
    let eS : ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
          ((U.sheafRestrict.map S.f).hom : restrictPre U S.X₁ ⟶ restrictPre U S.X₂))
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
          ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃))
        (by
          rw [← Functor.map_comp]
          have hz : (U.sheafRestrict.map S.f).hom ≫ (U.sheafRestrict.map S.g).hom = 0 :=
            congrArg (fun k : U.sheafRestrict.obj S.X₁ ⟶ U.sheafRestrict.obj S.X₃ => k.hom)
              (S.map U.sheafRestrict).zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_zero _ _) ≅
      ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.f.hom)
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.g.hom)
        (by
          rw [← Functor.map_comp]
          have hz : S.f.hom ≫ S.g.hom = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom) S.zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_zero _ _) :=
      ShortComplex.isoMk (stalkRestrictIso U S.X₁ y)
        (stalkRestrictIso U S.X₂ y) (stalkRestrictIso U S.X₃ y)
        (stalkRestrictIso_hom_naturality U S.f y).symm
        (stalkRestrictIso_hom_naturality U S.g y).symm
    exact ShortComplex.exact_of_iso eS.symm hX
  have hepi : Epi ((S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).g) := by
    have hloc : TopCat.Presheaf.IsLocallySurjective (X := TopCat.of ↥U)
        ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃) := by
      rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
      intro y z
      have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
        ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := X) S.g).mpr hS.epi_g) y.val
      obtain ⟨w, hw⟩ := hsurj ((stalkRestrictIso U S.X₃ y).hom z)
      refine ⟨(stalkRestrictIso U S.X₂ y).inv w, ?_⟩
      apply (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv.injective
      have hnat := ConcreteCategory.congr_hom (stalkRestrictIso_hom_naturality U S.g y)
        ((stalkRestrictIso U S.X₂ y).inv w)
      have h1 : (stalkRestrictIso U S.X₃ y).hom
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
            ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃)
            ((stalkRestrictIso U S.X₂ y).inv w)) =
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.g.hom
            ((stalkRestrictIso U S.X₂ y).hom ((stalkRestrictIso U S.X₂ y).inv w)) := hnat
      rw [show (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
              ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃)
              ((stalkRestrictIso U S.X₂ y).inv w)) =
            (stalkRestrictIso U S.X₃ y).hom _ from rfl,
        show (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv z =
            (stalkRestrictIso U S.X₃ y).hom z from rfl, h1]
      rw [show (stalkRestrictIso U S.X₂ y).hom ((stalkRestrictIso U S.X₂ y).inv w) = w from
        ConcreteCategory.congr_hom (stalkRestrictIso U S.X₂ y).inv_hom_id w]
      exact hw
    exact (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of ↥U)
      ((S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).g :
        (U.sheafRestrict.obj S.X₂ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ↥U)) ⟶
        (U.sheafRestrict.obj S.X₃ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ↥U)))).mp hloc
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

private instance isFlasque_sheafRestrict {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) [TopCat.Presheaf.IsFlasque (X := X) F.obj] :
    TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (U.sheafRestrict.obj F).obj where
  epi {_ _} _ := by change Epi (F.obj.map _); infer_instance

private lemma subsingleton_H'_iff_subsingleton_H_restrict_zero {X : TopCat.{0}} (U : Opens X) (F : AbSh X) :
    Subsingleton (F.H' 1 U) ↔ Subsingleton (((restrictSh U).obj F).H 1) := by
  let I : AbSh X := Injective.under F
  let ι : F ⟶ I := Injective.ι F
  let S : ShortComplex (AbSh X) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
      mono_f := inferInstance
      epi_g := inferInstance }
  let rU := restrictSh U
  have hSU : (S.map rU).ShortExact := sheafRestrict_shortExact U hS
  haveI : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
  haveI : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (rU.obj I).obj :=
    isFlasque_sheafRestrict U I
  have heqTop : (opensImg U).obj (⊤ : Opens (TopCat.of ↥U)) = U := by
    ext z; exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, trivial, rfl⟩⟩
  constructor
  · intro hsub
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ (TopCat.of ↥U)) hSU x
      ((subsingleton_H_of_isFlasque (X := TopCat.of ↥U) 0 (rU.obj I)).elim _ 0) (n₀ := 0) rfl
    let qU : (S.map rU).X₃.obj.obj (op ⊤) :=
      H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₃ y
    let q : S.X₃.obj.obj (op U) := S.X₃.obj.map (eqToHom heqTop.symm).op qU
    let q₀ : Abelian.Ext (freeSheaf U) S.X₃ 0 := (H'_zero_equiv S.X₃ U).symm q
    obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (freeSheaf U) hS q₀ (n₁ := 1) rfl
      (hsub.elim _ 0)
    let t : S.X₂.obj.obj (op U) := H'_zero_equiv S.X₂ U t₀
    let tU : (S.map rU).X₂.obj.obj (op ⊤) := S.X₂.obj.map (eqToHom heqTop).op t
    let z : Abelian.Ext (constZ (TopCat.of ↥U)) (S.map rU).X₂ 0 :=
      (H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₂).symm tU
    have hz : z.comp (Abelian.Ext.mk₀ (S.map rU).g) (zero_add 0) = y := by
      apply (H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₃).injective
      rw [H_zero_equiv_naturality (X := TopCat.of ↥U) (S.map rU).g z]
      have hret : H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₂ z = tU :=
        (H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₂).apply_symm_apply tU
      have hnat : S.g.hom.app (op U) t = q := by
        have : t = H'_zero_equiv S.X₂ U t₀ := rfl
        rw [this, ← H'_zero_equiv_naturality S.g U t₀, ht₀]
        exact (H'_zero_equiv S.X₃ U).apply_symm_apply q
      have hsnat := ConcreteCategory.congr_hom (S.g.hom.naturality (eqToHom heqTop).op) t
      have hstep1 : ((S.map rU).g).hom.app (op ⊤) tU = S.X₃.obj.map (eqToHom heqTop).op q := by
        have h1 : (S.X₂.obj.map (eqToHom heqTop).op ≫ S.g.hom.app (op ((opensImg U).obj ⊤))) t =
            (S.g.hom.app (op U) ≫ S.X₃.obj.map (eqToHom heqTop).op) t := hsnat
        exact h1.trans (congrArg _ hnat)
      have hstep2 : S.X₃.obj.map (eqToHom heqTop).op q = qU := by
        change (S.X₃.obj.map (eqToHom heqTop.symm).op ≫ S.X₃.obj.map (eqToHom heqTop).op) qU = qU
        rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, S.X₃.obj.map_id]; rfl
      exact (congrArg ((S.map rU).g.hom.app (op ⊤)) hret).trans (hstep1.trans hstep2)
    exact ext_eq_zero_of_lift hSU hy hz
  · intro hsub
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (freeSheaf U) hS x
      (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    let q : S.X₃.obj.obj (op U) := H'_zero_equiv S.X₃ U y
    let qU : (S.map rU).X₃.obj.obj (op ⊤) := S.X₃.obj.map (eqToHom heqTop).op q
    let q₀ : Abelian.Ext (constZ (TopCat.of ↥U)) (S.map rU).X₃ 0 :=
      (H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₃).symm qU
    obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ (TopCat.of ↥U)) hSU q₀
      (n₁ := 1) rfl (hsub.elim _ 0)
    let tU : (S.map rU).X₂.obj.obj (op ⊤) :=
      H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₂ t₀
    let t : S.X₂.obj.obj (op U) := S.X₂.obj.map (eqToHom heqTop.symm).op tU
    let z : Abelian.Ext (freeSheaf U) S.X₂ 0 := (H'_zero_equiv S.X₂ U).symm t
    have hz : z.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H'_zero_equiv S.X₃ U).injective
      rw [H'_zero_equiv_naturality S.g U z]
      have hnat : (S.map rU).g.hom.app (op ⊤) tU = qU := by
        have : tU = H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₂ t₀ := rfl
        rw [this, ← H_zero_equiv_naturality (X := TopCat.of ↥U) (S.map rU).g t₀]
        exact (congrArg (H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₃) ht₀).trans
          ((H_zero_equiv (X := TopCat.of ↥U) (S.map rU).X₃).apply_symm_apply qU)
      have hret : H'_zero_equiv S.X₂ U z = t := (H'_zero_equiv S.X₂ U).apply_symm_apply t
      have hsnat := ConcreteCategory.congr_hom (S.g.hom.naturality (eqToHom heqTop.symm).op) tU
      have hstep : S.g.hom.app (op U) t = q := by
        calc S.g.hom.app (op U) (S.X₂.obj.map (eqToHom heqTop.symm).op tU)
            = S.X₃.obj.map (eqToHom heqTop.symm).op ((S.map rU).g.hom.app (op ⊤) tU) := hsnat
          _ = S.X₃.obj.map (eqToHom heqTop.symm).op qU := congrArg _ hnat
          _ = q := by
              change (S.X₃.obj.map (eqToHom heqTop).op ≫ S.X₃.obj.map (eqToHom heqTop.symm).op) q = q
              rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, S.X₃.obj.map_id]; rfl
      exact (congrArg (S.g.hom.app (op U)) hret).trans hstep
    rw [← hy, ← hz, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    exact Abelian.Ext.comp_zero _ _ _ _ _

/-- Both directions: `H' (k + 1) U` vanishes iff `H (k + 1)` of `U.sheafRestrict.obj F` vanishes. -/
private theorem subsingleton_H'_iff_subsingleton_H_restrict {X : TopCat.{0}} (U : Opens X) :
    ∀ (k : ℕ) (F : AbSh X),
      Subsingleton (F.H' (k + 1) U) ↔ Subsingleton (((restrictSh U).obj F).H (k + 1)) := by
  intro k
  induction k with
  | zero => exact subsingleton_H'_iff_subsingleton_H_restrict_zero U
  | succ k ih =>
    intro F
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSU : (S.map (restrictSh U)).ShortExact := sheafRestrict_shortExact U hS
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) ((restrictSh U).obj I).obj :=
      isFlasque_sheafRestrict U I
    constructor
    · intro hsub
      have hQ : Subsingleton (S.X₃.H' (k + 1) U) :=
        subsingleton_ext_X₃_of_ext_X₂_X₁ (freeSheaf U) hS (k + 1)
          (subsingleton_ext_of_injective _ _ _) hsub
      exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ (TopCat.of ↥U)) hSU (k + 1)
        (subsingleton_H_of_isFlasque (X := TopCat.of ↥U) (k + 1) ((restrictSh U).obj I))
        ((ih S.X₃).mp hQ)
    · intro hsub
      have hQ : Subsingleton (((restrictSh U).obj S.X₃).H (k + 1)) :=
        subsingleton_ext_X₃_of_ext_X₂_X₁ (constZ (TopCat.of ↥U)) hSU (k + 1)
          (subsingleton_H_of_isFlasque (X := TopCat.of ↥U) k ((restrictSh U).obj I)) hsub
      exact subsingleton_ext_X₁_of_ext_X₂_X₃ (freeSheaf U) hS (k + 1)
        (subsingleton_ext_of_injective _ _ _) ((ih S.X₃).mpr hQ)

private lemma pushforward_shortExact_of_isClosedEmbedding {Z Y : TopCat.{0}} (f : Z ⟶ Y)
    (hf : Topology.IsClosedEmbedding f)
    {S : ShortComplex (AbSh Z)} (hS : S.ShortExact) :
    (S.map (pushSh f)).ShortExact := by
  let pf : AbSh Z ⥤ AbSh Y := pushSh f
  have : Mono S.f := hS.mono_f
  have hmono : Mono ((S.map pf).f) := by
    have hpre : Mono (pf.map S.f).hom := by
      have : Mono S.f.hom :=
        (sheafToPresheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).map_mono S.f
      have : ∀ W, Mono ((pf.map S.f).hom.app W) := fun W => by
        change Mono (S.f.hom.app _); infer_instance
      exact NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).mono_of_mono_map hpre
  have hstalk_zero : ∀ (F : AbSh Z) (y : Y), y ∉ Set.range f →
      IsZero ((shPre (pf.obj F)).stalk y) := by
    intro F y hy
    rw [IsZero.iff_id_eq_zero]
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hUy
    let W : Opens Y := ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩
    have hWy : y ∈ W := hy
    let V : Opens Y := U ⊓ W
    have hVy : y ∈ V := ⟨hUy, hWy⟩
    have hpre_empty : (Opens.map f).obj V = ⊥ := by
      ext z; exact ⟨fun hz => hz.2 ⟨z, rfl⟩, fun hz => False.elim hz⟩
    have hzeroV : IsZero ((pf.obj F).obj.obj (op V)) := by
      change IsZero (F.obj.obj (op ((Opens.map f).obj V)))
      rw [hpre_empty]
      have ht : IsTerminal (F.obj.obj (op (⊥ : Opens Z))) := TopCat.Sheaf.isTerminalOfEmpty (X := Z) F
      have hsub : Subsingleton (F.obj.obj (op (⊥ : Opens Z))) :=
        ⟨fun a b => by
          have h := ht.hom_ext (AddCommGrpCat.ofHom (zmultiplesHom _ a))
            (AddCommGrpCat.ofHom (zmultiplesHom _ b))
          simpa using congrArg (fun k => k (1 : ℤ)) h⟩
      rw [IsZero.iff_id_eq_zero]
      ext x
      exact hsub.elim _ _
    rw [Category.comp_id, Limits.comp_zero]
    rw [← TopCat.Presheaf.germ_res (shPre (pf.obj F)) (homOfLE inf_le_left : V ⟶ U) y hVy]
    rw [hzeroV.eq_of_src ((shPre (pf.obj F)).germ V y hVy) 0, Limits.comp_zero]
  have hstalk_sub : ∀ (F : AbSh Z) (y : Y), y ∉ Set.range f →
      Subsingleton ((shPre (pf.obj F)).stalk y) := fun F y hy =>
    ⟨fun a b => by
      have h1 : 𝟙 ((shPre (pf.obj F)).stalk y) = 0 := (hstalk_zero F y hy).eq_of_src _ _
      have h2 := ConcreteCategory.congr_hom h1 a
      have h3 := ConcreteCategory.congr_hom h1 b
      exact h2.trans h3.symm⟩
  have hstalk_nat : ∀ {F G : AbSh Z} (φ : F ⟶ G) (z : Z),
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map (pf.map φ).hom ≫
        (shPre G).stalkPushforward AddCommGrpCat.{0} f z =
      (shPre F).stalkPushforward AddCommGrpCat.{0} f z ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map φ.hom := by
    intro F G φ z
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hU
    let φ' : (TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre F) ⟶
        (TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre G) :=
      (TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).map φ.hom
    have h1 : ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre F)).germ U (f z) hU ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map φ' =
        φ'.app (op U) ≫
        ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre G)).germ U (f z) hU :=
      TopCat.Presheaf.stalkFunctor_map_germ U (f z) hU φ'
    have h2 : ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre G)).germ U (f z) hU ≫
        (shPre G).stalkPushforward AddCommGrpCat.{0} f z =
        (shPre G).germ ((Opens.map f).obj U) z hU :=
      TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} f (shPre G) U z hU
    have h3 : ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre F)).germ U (f z) hU ≫
        (shPre F).stalkPushforward AddCommGrpCat.{0} f z =
        (shPre F).germ ((Opens.map f).obj U) z hU :=
      TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} f (shPre F) U z hU
    have h4 : (shPre F).germ ((Opens.map f).obj U) z hU ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map φ.hom =
        φ.hom.app (op ((Opens.map f).obj U)) ≫ (shPre G).germ ((Opens.map f).obj U) z hU :=
      TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj U) z hU φ.hom
    have hL : ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre F)).germ U (f z) hU ≫
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map φ' ≫
          (shPre G).stalkPushforward AddCommGrpCat.{0} f z) =
        φ.hom.app (op ((Opens.map f).obj U)) ≫ (shPre G).germ ((Opens.map f).obj U) z hU := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (shPre G).stalkPushforward AddCommGrpCat.{0} f z) h1).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (φ'.app (op U) ≫ ·) h2
    have hR : ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).obj (shPre F)).germ U (f z) hU ≫
        ((shPre F).stalkPushforward AddCommGrpCat.{0} f z ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map φ.hom) =
        φ.hom.app (op ((Opens.map f).obj U)) ≫ (shPre G).germ ((Opens.map f).obj U) z hU := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map φ.hom) h3).trans ?_
      exact h4
    exact hL.trans hR.symm
  have hexact : (S.map pf).Exact := by
    apply (exact_iff_stalks (X := Y) _).mpr
    intro y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨z, rfl⟩ := hy
      have hi1 := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0} hf.isInducing (shPre S.X₁) z
      have hi2 := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0} hf.isInducing (shPre S.X₂) z
      have hi3 := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0} hf.isInducing (shPre S.X₃) z
      let eS : ShortComplex.mk
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map (pf.map S.f).hom)
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map (pf.map S.g).hom)
          (by
            rw [← Functor.map_comp]
            have hz : (pf.map S.f).hom ≫ (pf.map S.g).hom = 0 :=
              congrArg (fun k : pf.obj S.X₁ ⟶ pf.obj S.X₃ => k.hom) (S.map pf).zero
            rw [hz]
            exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map_zero _ _) ≅
        ShortComplex.mk
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map S.f.hom)
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map S.g.hom)
          (by
            rw [← Functor.map_comp]
            have hz : S.f.hom ≫ S.g.hom = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom) S.zero
            rw [hz]
            exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map_zero _ _) :=
        ShortComplex.isoMk
          (@asIso _ _ _ _ ((shPre S.X₁).stalkPushforward AddCommGrpCat.{0} f z) hi1)
          (@asIso _ _ _ _ ((shPre S.X₂).stalkPushforward AddCommGrpCat.{0} f z) hi2)
          (@asIso _ _ _ _ ((shPre S.X₃).stalkPushforward AddCommGrpCat.{0} f z) hi3)
          (hstalk_nat S.f z).symm (hstalk_nat S.g z).symm
      exact ShortComplex.exact_of_iso eS.symm ((exact_iff_stalks S).mp hS.exact z)
    · rw [ShortComplex.ab_exact_iff]
      intro a _
      exact ⟨0, by rw [map_zero]; exact (hstalk_sub S.X₂ y hy).elim _ _⟩
  have hepi : Epi ((S.map pf).g) := by
    have hloc : TopCat.Presheaf.IsLocallySurjective (X := Y) (pf.map S.g).hom := by
      rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
      intro y t
      by_cases hy : y ∈ Set.range f
      · obtain ⟨z, rfl⟩ := hy
        have hi2 := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0} hf.isInducing (shPre S.X₂) z
        have hi3 := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0} hf.isInducing (shPre S.X₃) z
        let e₂ := @asIso _ _ _ _ ((shPre S.X₂).stalkPushforward AddCommGrpCat.{0} f z) hi2
        let e₃ := @asIso _ _ _ _ ((shPre S.X₃).stalkPushforward AddCommGrpCat.{0} f z) hi3
        have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
          ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Z) S.g).mpr hS.epi_g) z
        obtain ⟨w, hw⟩ := hsurj (e₃.hom t)
        refine ⟨e₂.inv w, ?_⟩
        apply e₃.addCommGroupIsoToAddEquiv.injective
        have hnat : e₃.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map (pf.map S.g).hom (e₂.inv w)) =
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map S.g.hom (e₂.hom (e₂.inv w)) :=
          ConcreteCategory.congr_hom (hstalk_nat S.g z) (e₂.inv w)
        change e₃.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f z)).map (pf.map S.g).hom (e₂.inv w)) = e₃.hom t
        rw [hnat]
        have hinv : e₂.hom (e₂.inv w) = w := ConcreteCategory.congr_hom e₂.inv_hom_id w
        rw [hinv]
        exact hw
      · exact ⟨0, (hstalk_sub S.X₃ y hy).elim _ _⟩
    exact (TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) (S.map pf).g).mp hloc
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

private instance isFlasque_pushforward {Z Y : TopCat.{0}} (f : Z ⟶ Y)
    (F : AbSh Z) [TopCat.Presheaf.IsFlasque (X := Z) F.obj] :
    TopCat.Presheaf.IsFlasque (X := Y) ((pushSh f).obj F).obj where
  epi {_ _} _ := by change Epi (F.obj.map _); infer_instance

/-- Closed-embedding pushforward preserves vanishing of higher sheaf cohomology `H (k + 1)`.
Covers both closed submanifolds and homeomorphisms! -/
private theorem subsingleton_H_pushforward_iff {Z Y : TopCat.{0}} (f : Z ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) :
    ∀ (k : ℕ) (F : AbSh Z),
      Subsingleton (((pushSh f).obj F).H (k + 1)) ↔
      Subsingleton (F.H (k + 1)) := by
  let pf : AbSh Z ⥤ AbSh Y := pushSh f
  intro k
  induction k with
  | zero =>
    intro F
    let I : AbSh Z := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh Z) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSY : (S.map pf).ShortExact := pushforward_shortExact_of_isClosedEmbedding f hf hS
    haveI : TopCat.Presheaf.IsFlasque (X := Z) I.obj := inferInstance
    haveI : TopCat.Presheaf.IsFlasque (X := Y) (pf.obj I).obj := isFlasque_pushforward f I
    constructor
    · intro hsub
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ Z) hS x
        (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
      let q : S.X₃.obj.obj (op ⊤) := H_zero_equiv (X := Z) S.X₃ y
      let qY : (pf.obj S.X₃).obj.obj (op ⊤) := q
      let q₀ : Abelian.Ext (constZ Y) (pf.obj S.X₃) 0 := (H_zero_equiv (X := Y) (pf.obj S.X₃)).symm qY
      obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ Y) hSY q₀ (n₁ := 1) rfl
        (hsub.elim _ 0)
      let t : S.X₂.obj.obj (op ⊤) := H_zero_equiv (X := Y) (pf.obj S.X₂) t₀
      let z : Abelian.Ext (constZ Z) S.X₂ 0 := (H_zero_equiv (X := Z) S.X₂).symm t
      have hz : z.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
        apply (H_zero_equiv (X := Z) S.X₃).injective
        rw [H_zero_equiv_naturality (X := Z) S.g z]
        simp only [z, AddEquiv.apply_symm_apply]
        have hnat := H_zero_equiv_naturality (X := Y) (S.map pf).g t₀
        rw [ht₀] at hnat
        exact hnat.symm.trans (AddEquiv.apply_symm_apply _ _)
      exact ext_eq_zero_of_lift hS hy hz
    · intro hsub
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ Y) hSY x
        ((subsingleton_H_of_isFlasque (X := Y) 0 (pf.obj I)).elim _ 0) (n₀ := 0) rfl
      let qY : (S.map pf).X₃.obj.obj (op ⊤) := H_zero_equiv (X := Y) (S.map pf).X₃ y
      let q₀ : Abelian.Ext (constZ Z) S.X₃ 0 := (H_zero_equiv (X := Z) S.X₃).symm qY
      obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ Z) hS q₀ (n₁ := 1) rfl
        (hsub.elim _ 0)
      let t : (S.map pf).X₂.obj.obj (op ⊤) := H_zero_equiv (X := Z) S.X₂ t₀
      let z : Abelian.Ext (constZ Y) (S.map pf).X₂ 0 := (H_zero_equiv (X := Y) (S.map pf).X₂).symm t
      have hz : z.comp (Abelian.Ext.mk₀ (S.map pf).g) (zero_add 0) = y := by
        apply (H_zero_equiv (X := Y) (S.map pf).X₃).injective
        rw [H_zero_equiv_naturality (X := Y) (S.map pf).g z]
        simp only [z, AddEquiv.apply_symm_apply]
        have hnat := H_zero_equiv_naturality (X := Z) S.g t₀
        rw [ht₀] at hnat
        have hret : H_zero_equiv (X := Z) S.X₃ q₀ = qY := AddEquiv.apply_symm_apply _ _
        change S.g.hom.app (op ⊤) (H_zero_equiv (X := Z) S.X₂ t₀) = qY
        exact hnat.symm.trans hret
      exact ext_eq_zero_of_lift hSY hy hz
  | succ k ih =>
    intro F
    let I : AbSh Z := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh Z) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSY : (S.map pf).ShortExact := pushforward_shortExact_of_isClosedEmbedding f hf hS
    haveI : TopCat.Presheaf.IsFlasque (X := Z) I.obj := inferInstance
    haveI : TopCat.Presheaf.IsFlasque (X := Y) (pf.obj I).obj := isFlasque_pushforward f I
    constructor
    · intro hsub
      have hQ : Subsingleton ((pf.obj S.X₃).H (k + 1)) :=
        subsingleton_ext_X₃_of_ext_X₂_X₁ (constZ Y) hSY (k + 1)
          (subsingleton_H_of_isFlasque (X := Y) k (pf.obj I)) hsub
      exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ Z) hS (k + 1)
        (subsingleton_ext_of_injective _ _ _) ((ih S.X₃).mp hQ)
    · intro hsub
      have hQ : Subsingleton (S.X₃.H (k + 1)) :=
        subsingleton_ext_X₃_of_ext_X₂_X₁ (constZ Z) hS (k + 1)
          (subsingleton_ext_of_injective _ _ _) hsub
      exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ Y) hSY (k + 1)
        (subsingleton_H_of_isFlasque (X := Y) (k + 1) (pf.obj I)) ((ih S.X₃).mpr hQ)

/-! Section 3: Milnor lim^1 vanishing theorem for an increasing open exhaustion -/

private lemma glue_increasing_cover {Y : TopCat.{0}} (F : AbSh Y)
    (P : ℕ → Opens Y) (hmono : ∀ n, P n ≤ P (n + 1)) (hcov : ⨆ n, P n = ⊤)
    (x : ∀ n, F.obj.obj (op (P n)))
    (hcompat : ∀ n, F.obj.map (homOfLE (hmono n)).op (x (n + 1)) = x n) :
    ∃ s : F.obj.obj (op (⊤ : Opens Y)),
      ∀ n, F.obj.map (homOfLE le_top : P n ⟶ ⊤).op s = x n := by
  have hle : ∀ {m n : ℕ} (h : m ≤ n), F.obj.map (homOfLE (monotone_nat_of_le_succ hmono h)).op (x n) = x m := by
    intro m n h
    induction h with
    | refl =>
      change F.obj.map (𝟙 (op (P m))) (x m) = x m
      rw [F.obj.map_id]; rfl
    | @step k hmk ih =>
      have hcomp : homOfLE (monotone_nat_of_le_succ hmono (Nat.le_succ_of_le hmk)) =
          homOfLE (monotone_nat_of_le_succ hmono hmk) ≫ homOfLE (hmono k) := rfl
      rw [hcomp, op_comp, F.obj.map_comp]
      change F.obj.map _ (F.obj.map (homOfLE (hmono k)).op (x (k + 1))) = x m
      rw [hcompat k]
      exact ih
  have hglue := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp F.cond
  have hcomp_fam : TopCat.Presheaf.IsCompatible F.obj P x := by
    intro i j
    rcases le_total i j with hij | hji
    · have h1 : F.obj.map ((P i).infLERight (P j)).op (x j) =
          F.obj.map ((P i).infLELeft (P j)).op
            (F.obj.map (homOfLE (monotone_nat_of_le_succ hmono hij)).op (x j)) := by
        change _ = (F.obj.map _ ≫ F.obj.map _) (x j)
        rw [← F.obj.map_comp, ← op_comp]
        rfl
      rw [h1, hle hij]
    · have h1 : F.obj.map ((P i).infLELeft (P j)).op (x i) =
          F.obj.map ((P i).infLERight (P j)).op
            (F.obj.map (homOfLE (monotone_nat_of_le_succ hmono hji)).op (x i)) := by
        change _ = (F.obj.map _ ≫ F.obj.map _) (x i)
        rw [← F.obj.map_comp, ← op_comp]
        rfl
      rw [h1, hle hji]
  obtain ⟨s, hs, _⟩ := hglue P x hcomp_fam
  refine ⟨F.obj.map (eqToHom hcov.symm).op s, fun n => ?_⟩
  have h1 : F.obj.map (homOfLE (le_top : P n ≤ ⊤)).op (F.obj.map (eqToHom hcov.symm).op s) =
      F.obj.map (homOfLE (le_iSup P n)).op s := by
    change (F.obj.map (eqToHom hcov.symm).op ≫ F.obj.map (homOfLE le_top).op) s = _
    rw [← F.obj.map_comp, ← op_comp]
    rfl
  rw [h1]
  exact hs n

/-- Milnor lim^1 vanishing: if an abelian sheaf `F` on `Y` has vanishing higher cohomology on an
increasing open cover `P n` (`⨆ n, P n = ⊤`) and the shift map on `∏ F(P n)` is surjective,
then `F.H (k + 1)` vanishes for all `k`. -/
private theorem milnor_lim1_vanishing {Y : TopCat.{0}} (P : ℕ → Opens Y)
    (hmono : ∀ n, P n ≤ P (n + 1)) (hcov : ⨆ n, P n = ⊤) :
    ∀ (k : ℕ) (F : AbSh Y),
      (∀ n m, Subsingleton (F.H' (m + 1) (P n))) →
      (∀ b : ∀ n, F.obj.obj (op (P n)), ∃ a : ∀ n, F.obj.obj (op (P n)),
        ∀ n, a n - F.obj.map (homOfLE (hmono n)).op (a (n + 1)) = b n) →
      Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro F hF_acyc hML
    let I : AbSh Y := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh Y) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hsurj_n : ∀ n, Function.Surjective (S.g.hom.app (op (P n))) := by
      intro n q
      let q₀ : Abelian.Ext (freeSheaf (P n)) S.X₃ 0 := (H'_zero_equiv S.X₃ (P n)).symm q
      obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (freeSheaf (P n)) hS q₀ (n₁ := 1) rfl
        ((hF_acyc n 0).elim _ 0)
      refine ⟨H'_zero_equiv S.X₂ (P n) t₀, ?_⟩
      rw [← H'_zero_equiv_naturality S.g (P n) t₀, ht₀]
      simp [q₀]
    have hker_n : ∀ n (z : I.obj.obj (op (P n))), S.g.hom.app (op (P n)) z = 0 →
        ∃ a : F.obj.obj (op (P n)), S.f.hom.app (op (P n)) a = z := by
      intro n z hz
      let z₀ : Abelian.Ext (freeSheaf (P n)) S.X₂ 0 := (H'_zero_equiv S.X₂ (P n)).symm z
      have hz₀ : z₀.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = 0 := by
        apply (H'_zero_equiv S.X₃ (P n)).injective
        rw [H'_zero_equiv_naturality S.g (P n) z₀, map_zero]
        simpa [z₀] using hz
      obtain ⟨a₀, ha₀⟩ := Abelian.Ext.covariant_sequence_exact₂ (freeSheaf (P n)) hS z₀ hz₀
      refine ⟨H'_zero_equiv S.X₁ (P n) a₀, ?_⟩
      rw [← H'_zero_equiv_naturality S.f (P n) a₀, ha₀]
      simp [z₀]
    have hsurj_top : Function.Surjective (S.g.hom.app (op (⊤ : Opens Y))) := by
      intro q
      choose x hx using fun n => hsurj_n n (S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op q)
      have hdiff_ker : ∀ n, S.g.hom.app (op (P n))
          (x n - I.obj.map (homOfLE (hmono n)).op (x (n + 1))) = 0 := by
        intro n
        rw [map_sub, hx n]
        have hnat : S.g.hom.app (op (P n)) (I.obj.map (homOfLE (hmono n)).op (x (n + 1))) =
            S.X₃.obj.map (homOfLE (hmono n)).op (S.g.hom.app (op (P (n + 1))) (x (n + 1))) :=
          ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE (hmono n)).op) (x (n + 1))
        rw [hnat, hx (n + 1)]
        have hcomp : S.X₃.obj.map (homOfLE (hmono n)).op (S.X₃.obj.map (homOfLE le_top : P (n + 1) ⟶ ⊤).op q) =
            S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op q := by
          change (S.X₃.obj.map _ ≫ S.X₃.obj.map _) q = _
          rw [← Functor.map_comp, ← op_comp]; rfl
        rw [hcomp, sub_self]
      choose b hb using fun n => hker_n n _ (hdiff_ker n)
      obtain ⟨a, ha⟩ := hML b
      let x' : ∀ n, I.obj.obj (op (P n)) := fun n => x n - S.f.hom.app (op (P n)) (a n)
      have hcompat : ∀ n, I.obj.map (homOfLE (hmono n)).op (x' (n + 1)) = x' n := by
        intro n
        dsimp only [x']
        rw [map_sub]
        have hfnat : I.obj.map (homOfLE (hmono n)).op (S.f.hom.app (op (P (n + 1))) (a (n + 1))) =
            S.f.hom.app (op (P n)) (F.obj.map (homOfLE (hmono n)).op (a (n + 1))) :=
          (ConcreteCategory.congr_hom (S.f.hom.naturality (homOfLE (hmono n)).op) (a (n + 1))).symm
        rw [hfnat]
        have hsub : x n - I.obj.map (homOfLE (hmono n)).op (x (n + 1)) =
            S.f.hom.app (op (P n)) (a n) - S.f.hom.app (op (P n)) (F.obj.map (homOfLE (hmono n)).op (a (n + 1))) := by
          rw [← map_sub, ha n, hb n]
        rw [sub_eq_iff_eq_add] at hsub
        rw [hsub]
        abel
      obtain ⟨s, hs⟩ := glue_increasing_cover I P hmono hcov x' hcompat
      refine ⟨s, ?_⟩
      -- Check S.g.hom.app (op ⊤) s = q by checking restrictions on P n via sheaf uniqueness
      have hglue := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp S.X₃.cond
      have hres_eq : ∀ n, S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op (S.g.hom.app (op ⊤) s) =
          S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op q := by
        intro n
        have hgnat : S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op (S.g.hom.app (op ⊤) s) =
            S.g.hom.app (op (P n)) (I.obj.map (homOfLE le_top : P n ⟶ ⊤).op s) :=
          (ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE le_top : P n ⟶ ⊤).op) s).symm
        rw [hgnat, hs n]
        dsimp only [x']
        rw [map_sub, hx n]
        have hfg : S.g.hom.app (op (P n)) (S.f.hom.app (op (P n)) (a n)) = 0 := by
          have hz : S.f.hom.app (op (P n)) ≫ S.g.hom.app (op (P n)) = 0 := by
            have := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom.app (op (P n))) S.zero
            exact this
          exact (ConcreteCategory.congr_hom hz (a n)).trans rfl
        rw [hfg, sub_zero]
      have hcomp_q : TopCat.Presheaf.IsCompatible S.X₃.obj P
          (fun n => S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op q) := by
        intro i j
        change (S.X₃.obj.map _ ≫ S.X₃.obj.map _) q = (S.X₃.obj.map _ ≫ S.X₃.obj.map _) q
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]; rfl
      have hs1 : ∀ n, S.X₃.obj.map (homOfLE (le_iSup P n)).op
          (S.X₃.obj.map (eqToHom hcov).op (S.g.hom.app (op ⊤) s)) =
          S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op q := fun n => by
        rw [← hres_eq n]
        change (S.X₃.obj.map _ ≫ S.X₃.obj.map _) _ = _
        rw [← Functor.map_comp, ← op_comp]; rfl
      have hs2 : ∀ n, S.X₃.obj.map (homOfLE (le_iSup P n)).op
          (S.X₃.obj.map (eqToHom hcov).op q) =
          S.X₃.obj.map (homOfLE le_top : P n ⟶ ⊤).op q := fun n => by
        change (S.X₃.obj.map _ ≫ S.X₃.obj.map _) _ = _
        rw [← Functor.map_comp, ← op_comp]; rfl
      have heq_sup := (hglue P _ hcomp_q).unique hs1 hs2
      have := congrArg (S.X₃.obj.map (eqToHom hcov.symm).op) heq_sup
      change (S.X₃.obj.map (eqToHom hcov).op ≫ S.X₃.obj.map (eqToHom hcov.symm).op) _ =
        (S.X₃.obj.map (eqToHom hcov).op ≫ S.X₃.obj.map (eqToHom hcov.symm).op) q at this
      rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, S.X₃.obj.map_id] at this
      exact this
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ Y) hS x
      (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    obtain ⟨t, ht⟩ := hsurj_top (H_zero_equiv S.X₃ y)
    let y' : Abelian.Ext (constZ Y) S.X₂ 0 := (H_zero_equiv S.X₂).symm t
    have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H_zero_equiv S.X₃).injective
      rw [H_zero_equiv_naturality S.g y']
      simp [y', ht]
    rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    simp
  | succ k ih =>
    intro F hF_acyc _
    let I : AbSh Y := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh Y) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := Y) I.obj := inferInstance
    have hQ_acyc : ∀ n m, Subsingleton (S.X₃.H' (m + 1) (P n)) := fun n m =>
      subsingleton_ext_X₃_of_ext_X₂_X₁ (freeSheaf (P n)) hS (m + 1)
        (subsingleton_ext_of_injective _ _ _) (hF_acyc n (m + 1))
    have hsurj_n : ∀ n, Function.Surjective (S.g.hom.app (op (P n))) := by
      intro n q
      let q₀ : Abelian.Ext (freeSheaf (P n)) S.X₃ 0 := (H'_zero_equiv S.X₃ (P n)).symm q
      obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (freeSheaf (P n)) hS q₀ (n₁ := 1) rfl
        ((hF_acyc n 0).elim _ 0)
      refine ⟨H'_zero_equiv S.X₂ (P n) t₀, ?_⟩
      rw [← H'_zero_equiv_naturality S.g (P n) t₀, ht₀]
      simp [q₀]
    have hQ_ML : ∀ b : ∀ n, S.X₃.obj.obj (op (P n)), ∃ a : ∀ n, S.X₃.obj.obj (op (P n)),
        ∀ n, a n - S.X₃.obj.map (homOfLE (hmono n)).op (a (n + 1)) = b n := by
      intro b
      choose c hc using fun n => hsurj_n n (b n)
      have hflasque : ∀ n (y : I.obj.obj (op (P n))), ∃ y' : I.obj.obj (op (P (n + 1))),
          I.obj.map (homOfLE (hmono n)).op y' = y := fun n =>
        (AddCommGrpCat.epi_iff_surjective _).mp
          (TopCat.Presheaf.IsFlasque.epi (F := I.obj) (homOfLE (hmono n)).op)
      let lift : ∀ n, I.obj.obj (op (P n)) :=
        Nat.rec 0 fun n prev => (hflasque n (prev - c n)).choose
      have hlift : ∀ n, lift n - I.obj.map (homOfLE (hmono n)).op (lift (n + 1)) = c n := by
        intro n
        have hspec : I.obj.map (homOfLE (hmono n)).op (lift (n + 1)) = lift n - c n :=
          (hflasque n (lift n - c n)).choose_spec
        rw [hspec]; abel
      refine ⟨fun n => S.g.hom.app (op (P n)) (lift n), fun n => ?_⟩
      have hgnat : S.X₃.obj.map (homOfLE (hmono n)).op (S.g.hom.app (op (P (n + 1))) (lift (n + 1))) =
          S.g.hom.app (op (P n)) (I.obj.map (homOfLE (hmono n)).op (lift (n + 1))) :=
        (ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE (hmono n)).op) (lift (n + 1))).symm
      rw [hgnat, ← map_sub, hlift n, hc n]
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ Y) hS (k + 1)
      (subsingleton_ext_of_injective _ _ _) (ih S.X₃ hQ_acyc hQ_ML)

/-! Section 4: Raw holomorphic sheaf, hyperplane slicing, and chart reduction -/

private def holoManifoldRawSheaf (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] : AbSh (TopCat.of X) where
  obj := (smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0})
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{0})]
    exact (smoothSheaf (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).property

private def holoManifoldSheafIso (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] :
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
      ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0})) ≅
    holoManifoldRawSheaf d X :=
  (sheafificationIso (holoManifoldRawSheaf d X)).symm

private abbrev holoRawSheaf (N : ℕ) : AbSh (TopCat.of (Fin N → ℂ)) :=
  holoManifoldRawSheaf N (Fin N → ℂ)

private lemma contMDiff_iff_contDiffOn_open {N : ℕ} {U : Opens (Fin N → ℂ)} (f : ↥U → ℂ) :
    ContMDiff (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ f ↔
    ContDiffOn ℂ ∞ (fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f ⟨z, h⟩ else 0)
      (U : Set (Fin N → ℂ)) := by
  let fExt : (Fin N → ℂ) → ℂ := fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f ⟨z, h⟩ else 0
  have hf_eq : f = fun y : ↥U => fExt y.1 := by funext y; simp [fExt, y.2]
  constructor
  · intro hf z hz
    have h1 : ContMDiffAt (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ (fun y : ↥U => fExt y.1) ⟨z, hz⟩ :=
      hf_eq ▸ hf ⟨z, hz⟩
    have h2 : ContMDiffAt (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ fExt z :=
      contMDiffAt_subtype_iff.mp h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).contDiffWithinAt
  · intro hf y
    have hcd : ContDiffAt ℂ ∞ fExt y.1 := hf.contDiffAt (U.isOpen.mem_nhds y.2)
    have hmd : ContMDiffAt (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ fExt y.1 :=
      contMDiffAt_iff_contDiffAt.mpr hcd
    exact hf_eq.symm ▸ contMDiffAt_subtype_iff.mpr hmd

private def sliceι0 (N : ℕ) : (Fin N → ℂ) → (Fin (N + 1) → ℂ) :=
  fun u => Fin.snoc u 0

private lemma contDiff_sliceι0 (N : ℕ) : ContDiff ℂ ∞ (sliceι0 N) := by
  refine contDiff_pi.mpr fun i => Fin.lastCases ?_ (fun j => ?_) i
  · have : (fun u : Fin N → ℂ => sliceι0 N u (Fin.last N)) = fun _ => 0 := by ext u; simp [sliceι0]
    rw [this]; exact contDiff_const
  · have : (fun u : Fin N → ℂ => sliceι0 N u j.castSucc) = fun u => u j := by ext u; simp [sliceι0]
    rw [this]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).contDiff

private def sliceW' (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) : Opens (Fin N → ℂ) :=
  ⟨sliceι0 N ⁻¹' (W : Set (Fin (N + 1) → ℂ)),
    W.isOpen.preimage (contDiff_sliceι0 N).continuous⟩

private def sliceFMap (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) :
    TopCat.of ↥(sliceW' N W) ⟶ TopCat.of ↥W :=
  TopCat.ofHom ⟨fun u => ⟨sliceι0 N u.1, u.2⟩,
    ((contDiff_sliceι0 N).continuous.comp continuous_subtype_val).subtype_mk _⟩

private lemma sliceFMap_isClosedEmbedding (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) :
    Topology.IsClosedEmbedding (sliceFMap N W) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hinit : Continuous (fun v : ↥W => Fin.init v.1) :=
      continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_subtype_val
    have hcomp : (fun v : ↥W => Fin.init v.1) ∘ sliceFMap N W = (Subtype.val : ↥(sliceW' N W) → (Fin N → ℂ)) := by
      funext u; ext j; simp [sliceFMap, sliceι0]
    exact Topology.IsInducing.of_comp (sliceFMap N W).hom.continuous hinit
      (hcomp.symm ▸ Topology.IsInducing.subtypeVal)
  · intro u₁ u₂ h
    apply Subtype.ext; ext j
    have := congrFun (congrArg Subtype.val h) j.castSucc
    simpa [sliceFMap, sliceι0] using this
  · have hrange : Set.range (sliceFMap N W) = {v : ↥W | v.1 (Fin.last N) = 0} := by
      ext v
      constructor
      · rintro ⟨u, rfl⟩; simp [sliceFMap, sliceι0]
      · intro hv0
        refine ⟨⟨Fin.init v.1, ?_⟩, Subtype.ext ?_⟩
        · change sliceι0 N (Fin.init v.1) ∈ (W : Set (Fin (N + 1) → ℂ))
          have : sliceι0 N (Fin.init v.1) = v.1 := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [sliceι0] using hv0.symm
            · simp [sliceι0, Fin.init]
          rw [this]; exact v.2
        · ext i; refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [sliceFMap, sliceι0] using hv0.symm
          · simp [sliceFMap, sliceι0, Fin.init]
    rw [hrange]
    exact isClosed_eq ((continuous_apply (Fin.last N)).comp continuous_subtype_val) continuous_const

private def sliceMulLast (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) :
    (restrictSh (X := TopCat.of (Fin (N + 1) → ℂ)) W).obj (holoRawSheaf (N + 1)) ⟶
    (restrictSh (X := TopCat.of (Fin (N + 1) → ℂ)) W).obj (holoRawSheaf (N + 1)) :=
  ⟨⟨fun V => AddCommGrpCat.ofHom
    { toFun := fun s =>
        ⟨fun z => z.1 (Fin.last N) * s.1 z,
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) (Fin.last N)).contDiff.contMDiff.comp
            contMDiff_subtype_val).mul s.2)⟩
      map_zero' := ContMDiffMap.ext fun z => by change z.1 (Fin.last N) * (0 : ℂ) = 0; ring
      map_add' := fun a b => ContMDiffMap.ext fun z => by
        change z.1 (Fin.last N) * (a.1 z + b.1 z) = z.1 (Fin.last N) * a.1 z + z.1 (Fin.last N) * b.1 z
        ring },
    fun _ _ _ => rfl⟩⟩

private def sliceResMap (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) :
    (restrictSh (X := TopCat.of (Fin (N + 1) → ℂ)) W).obj (holoRawSheaf (N + 1)) ⟶
    (pushSh (sliceFMap N W)).obj
      ((restrictSh (X := TopCat.of (Fin N → ℂ)) (sliceW' N W)).obj (holoRawSheaf N)) :=
  ⟨⟨fun V => AddCommGrpCat.ofHom
    { toFun := fun s =>
        ⟨fun u => s.1 ⟨sliceι0 N u.1, by
            rcases u.2 with ⟨w, hw, hweq⟩
            exact ⟨sliceFMap N W w, hw, congrArg (sliceι0 N) hweq⟩⟩,
          ContMDiff.comp s.2
            ((ContMDiff.subtypeVal_comp_iff _ _).mp ((contDiff_sliceι0 N).contMDiff.comp contMDiff_subtype_val))⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl },
    fun _ _ _ => rfl⟩⟩

private lemma sliceMulLast_comp_resMap (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) :
    sliceMulLast N W ≫ sliceResMap N W = 0 := by
  ext V s
  apply ContMDiffMap.ext
  intro u
  change sliceι0 N u.1 (Fin.last N) * s.1 _ = 0
  simp [sliceι0]

private lemma contMDiffMap_eq_of_mul_last_eq {N : ℕ} (U : Opens (Fin (N + 1) → ℂ))
    (a b : ContMDiffMap (𝓘(ℂ, Fin (N + 1) → ℂ)) (𝓘(ℂ, ℂ)) ↥U ℂ ∞)
    (hpt : ∀ w : ↥U, w.1 (Fin.last N) * a w = w.1 (Fin.last N) * b w) : a = b := by
  apply ContMDiffMap.ext; intro z
  by_cases hz : z.1 (Fin.last N) = 0
  · have hcontA : ContinuousAt a z := (ContMDiff.continuous a.2).continuousAt
    have hcontB : ContinuousAt b z := (ContMDiff.continuous b.2).continuousAt
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp U.isOpen z.1 z.2
    let rad : ℕ → ℝ := fun n => δ / (2 * ((n + 1 : ℕ) : ℝ))
    let seq : ℕ → ↥U := fun n =>
      ⟨Function.update z.1 (Fin.last N) (rad n : ℂ), by
        apply hδsub; rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hδpos]
        intro i
        by_cases hi : i = Fin.last N
        · subst hi; simp only [Pi.sub_apply, Function.update_self, hz, sub_zero]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h2 : (1 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact div_lt_self hδpos h2
        · simp [Pi.sub_apply, Function.update_of_ne hi, hδpos]⟩
    have htend : Tendsto seq atTop (𝓝 z) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro i
      by_cases hi : i = Fin.last N
      · subst hi
        simp only [seq, Function.update_self, hz]
        have hr : Tendsto rad atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (δ / 2) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
            (tendsto_const_div_atTop_nhds_zero_nat (δ / 2)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr fun n => ?_
          simp only [rad]; ring
        have hc : Tendsto (fun n => (rad n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp hr
        simpa using hc
      · simp only [seq, Function.update_of_ne hi]; exact tendsto_const_nhds
    have hseq_eq : ∀ n, a (seq n) = b (seq n) := fun n => by
      have hne : (seq n).1 (Fin.last N) ≠ 0 := by
        simp only [seq, Function.update_self]
        exact Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < rad n).ne'
      exact mul_left_cancel₀ hne (hpt (seq n))
    have hta' : Tendsto (fun n => b (seq n)) atTop (𝓝 (a z)) :=
      (hcontA.tendsto.comp htend).congr fun n => hseq_eq n
    exact tendsto_nhds_unique hta' (hcontB.tendsto.comp htend)
  · exact mul_left_cancel₀ hz (hpt z)

private lemma sliceMulLast_mono (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) :
    Mono (sliceMulLast N W) := by
  have hpre : Mono (sliceMulLast N W).hom := by
    have : ∀ V, Mono ((sliceMulLast N W).hom.app V) := fun V =>
      (AddCommGrpCat.mono_iff_injective _).mpr fun a b hab =>
        contMDiffMap_eq_of_mul_last_eq _ a b fun w => congrArg (fun t => t.1 w) hab
    exact NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map hpre

private lemma sliceResMap_epi (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) :
    Epi (sliceResMap N W) := by
  let OW : AbSh (TopCat.of ↥W) := (restrictSh (X := TopCat.of (Fin (N + 1) → ℂ)) W).obj (holoRawSheaf (N + 1))
  let OW' : AbSh (TopCat.of ↥(sliceW' N W)) := (restrictSh (X := TopCat.of (Fin N → ℂ)) (sliceW' N W)).obj (holoRawSheaf N)
  let pf := pushSh (sliceFMap N W)
  let imgW := opensImg (X := TopCat.of (Fin (N + 1) → ℂ)) W
  let imgW' := opensImg (X := TopCat.of (Fin N → ℂ)) (sliceW' N W)
  have hloc : TopCat.Presheaf.IsLocallySurjective (X := TopCat.of ↥W) (sliceResMap N W).hom := by
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro y g
    obtain ⟨V, hyV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (shPre (pf.obj OW')) g
    by_cases hy0 : y.1 (Fin.last N) = 0
    · let U_V : Opens (Fin (N + 1) → ℂ) := imgW.obj V
      have hyUV : y.1 ∈ U_V := ⟨y, hyV, rfl⟩
      obtain ⟨δ, hδpos, hδUV⟩ := Metric.isOpen_iff.mp U_V.isOpen y.1 hyUV
      let B : Opens (TopCat.of ↥W) :=
        ⟨{w : ↥W | w.1 ∈ ball y.1 δ}, isOpen_ball.preimage continuous_subtype_val⟩
      have hyB : y ∈ B := mem_ball_self hδpos
      have hBV : B ≤ V := fun w hw => by
        obtain ⟨z, hzV, hzw⟩ := hδUV hw
        exact Subtype.ext (show z.1 = w.1 from hzw) ▸ hzV
      have hproj_mem : ∀ z : ↥(imgW.obj B),
          Fin.init z.1 ∈ (imgW'.obj ((Opens.map (sliceFMap N W)).obj V) : Set (Fin N → ℂ)) := by
        intro z
        obtain ⟨w, hwB, hzw⟩ := z.2
        have hzball : z.1 ∈ ball y.1 δ := by rw [← show w.1 = z.1 from hzw]; exact hwB
        have hsnoc_ball : sliceι0 N (Fin.init z.1) ∈ ball y.1 δ := by
          rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hδpos]
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Pi.sub_apply, sliceι0, Fin.snoc_last, hy0, sub_zero, norm_zero]; exact hδpos
          · simp only [Pi.sub_apply, sliceι0, Fin.snoc_castSucc, Fin.init]
            have := norm_le_pi_norm (z.1 - y.1) j.castSucc
            have hlt : ‖z.1 - y.1‖ < δ := by simpa [mem_ball, dist_eq_norm] using hzball
            exact lt_of_le_of_lt this hlt
        obtain ⟨w', hw'V, hw'eq⟩ := hδUV hsnoc_ball
        have hmemW' : Fin.init z.1 ∈ (sliceW' N W : Set (Fin N → ℂ)) := by
          change sliceι0 N (Fin.init z.1) ∈ (W : Set _)
          rw [← show w'.1 = sliceι0 N (Fin.init z.1) from hw'eq]
          exact w'.2
        refine ⟨⟨Fin.init z.1, hmemW'⟩, ?_, rfl⟩
        change sliceFMap N W ⟨Fin.init z.1, hmemW'⟩ ∈ V
        have : sliceFMap N W ⟨Fin.init z.1, hmemW'⟩ = w' :=
          Subtype.ext (show w'.1 = sliceι0 N (Fin.init z.1) from hw'eq).symm
        rwa [this]
      let lift : OW.obj.obj (op B) :=
        ⟨fun z => t.1 ⟨Fin.init z.1, hproj_mem z⟩,
          ContMDiff.comp t.2 ((ContMDiff.subtypeVal_comp_iff _ _).mp
            ((contDiff_pi.mpr fun j : Fin N =>
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) j.castSucc).contDiff).contMDiff.comp
              contMDiff_subtype_val))⟩
      refine ⟨(shPre OW).germ B y hyB lift, ?_⟩
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply B y hyB (sliceResMap N W).hom lift]
      rw [← (shPre (pf.obj OW')).germ_res_apply (homOfLE hBV) y hyB t]
      congr 1
      apply ContMDiffMap.ext; intro u
      exact congrArg (fun p => t.1 p) (Subtype.ext (by ext j; simp [sliceι0, Fin.init]))
    · let B : Opens (TopCat.of ↥W) :=
        ⟨(V : Set ↥W) ∩ {w : ↥W | w.1 (Fin.last N) ≠ 0},
          V.isOpen.inter (isOpen_ne_fun ((continuous_apply (Fin.last N)).comp continuous_subtype_val) continuous_const)⟩
      have hyB : y ∈ B := ⟨hyV, hy0⟩
      refine ⟨(shPre OW).germ B y hyB 0, ?_⟩
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply B y hyB (sliceResMap N W).hom 0]
      rw [← (shPre (pf.obj OW')).germ_res_apply (homOfLE Set.inter_subset_left : B ⟶ V) y hyB t]
      congr 1
      apply ContMDiffMap.ext; intro u
      exfalso
      rcases u.2 with ⟨w, hw, hweq⟩
      have hw0 : (sliceFMap N W w).1 (Fin.last N) = 0 := by simp [sliceFMap, sliceι0]
      exact hw.2 hw0
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of ↥W) (sliceResMap N W)).mp hloc

private lemma exact_of_stalk_germs {X : TopCat.{0}} (S : ShortComplex (AbSh X))
    (h : ∀ (y : X) (V : Opens X) (hyV : y ∈ V) (s : S.X₂.obj.obj (op V)),
      (shPre S.X₃).germ V y hyV (S.g.hom.app (op V) s) = 0 →
      ∃ (V₂ : Opens X) (hyV₂ : y ∈ V₂) (q : S.X₁.obj.obj (op V₂)),
        (shPre S.X₂).germ V₂ y hyV₂ (S.f.hom.app (op V₂) q) = (shPre S.X₂).germ V y hyV s) :
    S.Exact := by
  rw [exact_iff_stalks]
  intro y
  rw [ShortComplex.ab_exact_iff]
  intro g hg
  obtain ⟨V, hyV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (shPre S.X₂) g
  have hres : (shPre S.X₃).germ V y hyV (S.g.hom.app (op V) s) = 0 := by
    rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply V y hyV S.g.hom s]; exact hg
  obtain ⟨V₂, hyV₂, q, hq⟩ := h y V hyV s hres
  exact ⟨(shPre S.X₁).germ V₂ y hyV₂ q, by
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply V₂ y hyV₂ S.f.hom q]; exact hq⟩

/-- Hyperplane slicing along the last coordinate `z (Fin.last N) = 0`. -/
private theorem hyperplane_slice_coord
    (hHad : ∀ (N : ℕ) (U : Opens (Fin (N + 1) → ℂ)) (p : Fin (N + 1) → ℂ),
      p ∈ (U : Set (Fin (N + 1) → ℂ)) → p (Fin.last N) = 0 →
      ∀ (f : (Fin (N + 1) → ℂ) → ℂ), ContDiffOn ℂ ∞ f (U : Set (Fin (N + 1) → ℂ)) →
      (∀ z ∈ (U : Set (Fin (N + 1) → ℂ)), z (Fin.last N) = 0 → f z = 0) →
        ∃ (V : Opens (Fin (N + 1) → ℂ)) (q : (Fin (N + 1) → ℂ) → ℂ),
          p ∈ (V : Set (Fin (N + 1) → ℂ)) ∧ V ≤ U ∧ ContDiffOn ℂ ∞ q (V : Set (Fin (N + 1) → ℂ)) ∧
          ∀ z ∈ (V : Set (Fin (N + 1) → ℂ)), f z = z (Fin.last N) * q z)
    (N : ℕ) (W : Opens (Fin (N + 1) → ℂ))
    (hW : ∀ k : ℕ, Subsingleton ((holoRawSheaf (N + 1)).H' (k + 1) W)) :
    let ι0 : (Fin N → ℂ) → (Fin (N + 1) → ℂ) := fun u => Fin.snoc u 0
    let W' : Opens (Fin N → ℂ) := ⟨ι0 ⁻¹' (W : Set (Fin (N + 1) → ℂ)),
      W.isOpen.preimage (continuous_pi fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [ι0] using continuous_const
        · simpa [ι0] using continuous_apply j)⟩
    (∀ k : ℕ, Subsingleton ((holoRawSheaf N).H' (k + 1) W')) ∧
    ∀ g : (holoRawSheaf N).obj.obj (op W'),
      ∃ f : (holoRawSheaf (N + 1)).obj.obj (op W),
        ∀ u : ↥W', f.1 ⟨ι0 u.1, u.2⟩ = g.1 u := by
  intro ι0 W'
  let fMap := sliceFMap N W
  have hfClosed : Topology.IsClosedEmbedding fMap := sliceFMap_isClosedEmbedding N W
  let OW : AbSh (TopCat.of ↥W) := (restrictSh (X := TopCat.of (Fin (N + 1) → ℂ)) W).obj (holoRawSheaf (N + 1))
  let OW' : AbSh (TopCat.of ↥(sliceW' N W)) := (restrictSh (X := TopCat.of (Fin N → ℂ)) (sliceW' N W)).obj (holoRawSheaf N)
  let pf := pushSh fMap
  let mulLast : OW ⟶ OW := sliceMulLast N W
  let resMap : OW ⟶ pf.obj OW' := sliceResMap N W
  have hzero : mulLast ≫ resMap = 0 := sliceMulLast_comp_resMap N W
  let imgW := opensImg (X := TopCat.of (Fin (N + 1) → ℂ)) W
  let imgW' := opensImg (X := TopCat.of (Fin N → ℂ)) (sliceW' N W)
  let S : ShortComplex (AbSh (TopCat.of ↥W)) := ShortComplex.mk mulLast resMap hzero
  have hS : S.ShortExact := by
    have hmono : Mono mulLast := sliceMulLast_mono N W
    have hepi : Epi resMap := sliceResMap_epi N W
    have hexact : S.Exact := by
      refine exact_of_stalk_germs S fun y V hyV s hres_germ => ?_
      obtain ⟨V₁, hyV₁, i₁, _, hres_eq⟩ := TopCat.Presheaf.germ_eq (shPre (pf.obj OW')) y hyV hyV
        (resMap.hom.app (op V) s) 0 (hres_germ.trans (map_zero _).symm)
      let s₁ : OW.obj.obj (op V₁) := OW.obj.map i₁.op s
      have hs₁_zero : ∀ u : ↥(imgW'.obj ((Opens.map fMap).obj V₁)), s₁.1 ⟨ι0 u.1, by
          rcases u.2 with ⟨w, hw, hweq⟩; exact ⟨fMap w, hw, congrArg ι0 hweq⟩⟩ = 0 := by
        intro u
        have hnat := ConcreteCategory.congr_hom (resMap.hom.naturality i₁.op) s
        have h0 : resMap.hom.app (op V₁) s₁ = 0 := by
          dsimp only [s₁]
          exact hnat.trans (hres_eq.trans (map_zero _))
        exact congrArg (fun k => k.1 u) h0
      by_cases hy0 : y.1 (Fin.last N) = 0
      · -- Apply Hadamard's lemma `hHad` on `U₁ := imgW.obj V₁`
        let U₁ : Opens (Fin (N + 1) → ℂ) := imgW.obj V₁
        have hyU₁ : y.1 ∈ (U₁ : Set (Fin (N + 1) → ℂ)) := ⟨y, hyV₁, rfl⟩
        let sExt : (Fin (N + 1) → ℂ) → ℂ := fun z => if h : z ∈ (U₁ : Set (Fin (N + 1) → ℂ)) then s₁.1 ⟨z, h⟩ else 0
        have hsExt_cd : ContDiffOn ℂ ∞ sExt (U₁ : Set (Fin (N + 1) → ℂ)) :=
          (contMDiff_iff_contDiffOn_open s₁.1).mp s₁.2
        have hsExt_0 : ∀ z ∈ (U₁ : Set (Fin (N + 1) → ℂ)), z (Fin.last N) = 0 → sExt z = 0 := by
          intro z hz hz0
          simp only [sExt, hz, ↓reduceDIte]
          obtain ⟨w, hwV₁, hwz⟩ := hz
          have hwz' : w.1 = z := hwz
          have hsnoc : ι0 (Fin.init z) = z := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [ι0] using hz0.symm
            · simp [ι0, Fin.init]
          have hw'_mem : Fin.init z ∈ (W' : Set (Fin N → ℂ)) := by
            change ι0 (Fin.init z) ∈ (W : Set (Fin (N + 1) → ℂ))
            rw [hsnoc]; exact hwz' ▸ w.2
          have hu_mem : Fin.init z ∈ (imgW'.obj ((Opens.map fMap).obj V₁) : Set (Fin N → ℂ)) := by
            refine ⟨⟨Fin.init z, hw'_mem⟩, ?_, rfl⟩
            change fMap ⟨Fin.init z, hw'_mem⟩ ∈ V₁
            have : fMap ⟨Fin.init z, hw'_mem⟩ = w := Subtype.ext (hsnoc.trans hwz'.symm)
            rwa [this]
          have h := hs₁_zero ⟨Fin.init z, hu_mem⟩
          exact (congrArg (fun p => s₁.1 p) (Subtype.ext hsnoc.symm)).trans h
        obtain ⟨V₂_amb, q, hyV₂, hV₂U₁, hqCD, hqeq⟩ := hHad N U₁ y.1 hyU₁ hy0 sExt hsExt_cd hsExt_0
        let V₂ : Opens (TopCat.of ↥W) := opensPre (X := TopCat.of (Fin (N + 1) → ℂ)) W V₂_amb
        have hyV₂' : y ∈ V₂ := hyV₂
        have hV₂V₁ : V₂ ≤ V₁ := fun w hw => by
          obtain ⟨z, hzV₁, hzw⟩ := hV₂U₁ hw
          exact Subtype.ext (show z.1 = w.1 from hzw) ▸ hzV₁
        have hq_md : ContMDiff (𝓘(ℂ, Fin (N + 1) → ℂ)) (𝓘(ℂ, ℂ)) ∞
            (fun z : ↥(imgW.obj V₂) => q z.1) := by
          refine (contMDiff_iff_contDiffOn_open (fun z : ↥(imgW.obj V₂) => q z.1)).mpr ?_
          have hsub : (imgW.obj V₂ : Set (Fin (N + 1) → ℂ)) ⊆ (V₂_amb : Set (Fin (N + 1) → ℂ)) :=
            fun z hz => by rcases hz with ⟨w, hw, hweq⟩; rw [← show w.1 = z from hweq]; exact hw
          refine (hqCD.mono hsub).congr fun z hz => ?_
          simp [hz]
        let qSec : OW.obj.obj (op V₂) := ⟨fun z => q z.1, hq_md⟩
        refine ⟨V₂, hyV₂', qSec, ?_⟩
        rw [← (shPre OW).germ_res_apply (homOfLE (hV₂V₁.trans i₁.le) : V₂ ⟶ V) y hyV₂' s]
        congr 1
        apply ContMDiffMap.ext; intro z
        have hzV₂ : z.1 ∈ (V₂_amb : Set (Fin (N + 1) → ℂ)) := by
          rcases z.2 with ⟨w, hw, hweq⟩; rw [← show w.1 = z.1 from hweq]; exact hw
        have hzU₁ : z.1 ∈ (U₁ : Set (Fin (N + 1) → ℂ)) := hV₂U₁ hzV₂
        have h1 := hqeq z.1 hzV₂
        simp only [sExt, hzU₁, ↓reduceDIte] at h1
        exact h1.symm
      · -- Away from {z_last = 0}, divide by z_last on V₂ = V₁ ∩ {z_last ≠ 0}
        let V₂ : Opens (TopCat.of ↥W) :=
          ⟨(V₁ : Set ↥W) ∩ {w : ↥W | w.1 (Fin.last N) ≠ 0},
            V₁.isOpen.inter (isOpen_ne_fun ((continuous_apply (Fin.last N)).comp continuous_subtype_val) continuous_const)⟩
        have hyV₂ : y ∈ V₂ := ⟨hyV₁, hy0⟩
        have hV₂V₁ : V₂ ≤ V₁ := Set.inter_subset_left
        have hq_md : ContMDiff (𝓘(ℂ, Fin (N + 1) → ℂ)) (𝓘(ℂ, ℂ)) ∞
            (fun z : ↥(imgW.obj V₂) => (z.1 (Fin.last N))⁻¹ * s₁.1 ⟨z.1, by
              rcases z.2 with ⟨w, hw, hweq⟩; exact ⟨w, hw.1, hweq⟩⟩) := by
          have h1 : ContMDiff (𝓘(ℂ, Fin (N + 1) → ℂ)) (𝓘(ℂ, ℂ)) ∞
              (fun z : ↥(imgW.obj V₂) => (z.1 (Fin.last N))⁻¹) := by
            intro z
            have hne : z.1 (Fin.last N) ≠ 0 := by
              rcases z.2 with ⟨w, hw, hweq⟩; rw [← show w.1 = z.1 from hweq]; exact hw.2
            exact ((contDiffAt_inv ℂ hne).contMDiffAt).comp z
              (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) (Fin.last N)).contDiff.contMDiff.comp
                contMDiff_subtype_val) z)
          have h2 : ContMDiff (𝓘(ℂ, Fin (N + 1) → ℂ)) (𝓘(ℂ, ℂ)) ∞
              (fun z : ↥(imgW.obj V₂) => s₁.1 ⟨z.1, by
                rcases z.2 with ⟨w, hw, hweq⟩; exact ⟨w, hw.1, hweq⟩⟩) :=
            ContMDiff.comp s₁.2 (contMDiff_inclusion (imgW.map (homOfLE hV₂V₁)).le)
          exact h1.mul h2
        let qSec : OW.obj.obj (op V₂) := ⟨_, hq_md⟩
        refine ⟨V₂, hyV₂, qSec, ?_⟩
        rw [← (shPre OW).germ_res_apply (homOfLE (hV₂V₁.trans i₁.le) : V₂ ⟶ V) y hyV₂ s]
        congr 1
        apply ContMDiffMap.ext; intro z
        have hne : z.1 (Fin.last N) ≠ 0 := by
          rcases z.2 with ⟨w, hw, hweq⟩; rw [← show w.1 = z.1 from hweq]; exact hw.2
        change z.1 (Fin.last N) * ((z.1 (Fin.last N))⁻¹ * _) = _
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        rfl
    exact { exact := hexact, mono_f := hmono, epi_g := hepi }
  have hOW_acyc : ∀ k : ℕ, Subsingleton (OW.H (k + 1)) := fun k =>
    (subsingleton_H'_iff_subsingleton_H_restrict (X := TopCat.of (Fin (N + 1) → ℂ)) W k (holoRawSheaf (N + 1))).mp (hW k)
  constructor
  · intro k
    have hpf : Subsingleton ((pf.obj OW').H (k + 1)) :=
      subsingleton_ext_X₃_of_ext_X₂_X₁ (constZ (TopCat.of ↥W)) hS (k + 1)
        (hOW_acyc k) (hOW_acyc (k + 1))
    have hOW' : Subsingleton (OW'.H (k + 1)) :=
      (subsingleton_H_pushforward_iff fMap hfClosed k OW').mp hpf
    exact (subsingleton_H'_iff_subsingleton_H_restrict (X := TopCat.of (Fin N → ℂ)) W' k (holoRawSheaf N)).mpr hOW'
  · intro g
    have heqTopW : (opensImg (X := TopCat.of (Fin (N + 1) → ℂ)) W).obj (⊤ : Opens ↥W) = W := by
      ext z; exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, trivial, rfl⟩⟩
    have heqTopW' : (opensImg (X := TopCat.of (Fin N → ℂ)) W').obj (⊤ : Opens ↥W') = W' := by
      ext u; exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.2, fun hu => ⟨⟨u, hu⟩, trivial, rfl⟩⟩
    let gTop : S.X₃.obj.obj (op (⊤ : Opens ↥W)) :=
      (holoRawSheaf N).obj.map (homOfLE heqTopW'.le).op g
    let g₀ : Abelian.Ext (constZ (TopCat.of ↥W)) S.X₃ 0 := (H_zero_equiv S.X₃).symm gTop
    obtain ⟨f₀, hf₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ (TopCat.of ↥W)) hS g₀
      (n₁ := 1) rfl ((hOW_acyc 0).elim _ 0)
    let fTop : S.X₂.obj.obj (op (⊤ : Opens ↥W)) := H_zero_equiv S.X₂ f₀
    let f : (holoRawSheaf (N + 1)).obj.obj (op W) :=
      (holoRawSheaf (N + 1)).obj.map (homOfLE heqTopW.symm.le).op fTop
    refine ⟨f, fun u => ?_⟩
    have hres : S.g.hom.app (op ⊤) fTop = gTop := by
      have h1 : S.g.hom.app (op ⊤) (H_zero_equiv S.X₂ f₀) =
          H_zero_equiv S.X₃ (f₀.comp (Abelian.Ext.mk₀ S.g) (zero_add 0)) :=
        (H_zero_equiv_naturality S.g f₀).symm
      exact h1.trans ((congrArg (H_zero_equiv S.X₃) hf₀).trans ((H_zero_equiv S.X₃).apply_symm_apply gTop))
    have hpt : (resMap.hom.app (op ⊤) fTop).1 ⟨u.1, ⟨u, trivial, rfl⟩⟩ =
        gTop.1 ⟨u.1, ⟨u, trivial, rfl⟩⟩ :=
      congrArg (fun k => k.1 ⟨u.1, ⟨u, trivial, rfl⟩⟩) hres
    exact hpt

private def shearEquiv (N : ℕ) (ℓ : (Fin N → ℂ) →L[ℂ] ℂ) :
    (Fin (N + 1) → ℂ) ≃L[ℂ] (Fin (N + 1) → ℂ) :=
  let Tlin : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
    { toFun := fun v => Fin.snoc (Fin.init v) (v (Fin.last N) + ℓ (Fin.init v))
      map_add' := fun a b => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Pi.add_apply]
          have hinit : Fin.init (a + b) = Fin.init a + Fin.init b := rfl
          rw [hinit, map_add]; ring
        · simp [Fin.init]
      map_smul' := fun c a => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hinit : Fin.init (c • a) = c • Fin.init a := rfl
          rw [hinit, map_smul, smul_eq_mul]; ring
        · simp [Fin.init] }
  let Tinv : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
    { toFun := fun v => Fin.snoc (Fin.init v) (v (Fin.last N) - ℓ (Fin.init v))
      map_add' := fun a b => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Pi.add_apply]
          have hinit : Fin.init (a + b) = Fin.init a + Fin.init b := rfl
          rw [hinit, map_add]; ring
        · simp [Fin.init]
      map_smul' := fun c a => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hinit : Fin.init (c • a) = c • Fin.init a := rfl
          rw [hinit, map_smul, smul_eq_mul]; ring
        · simp [Fin.init] }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := Tlin
      invFun := Tinv
      left_inv := fun v => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Tlin, Tinv, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
          have hinit : Fin.init (Fin.snoc (Fin.init v) (v (Fin.last N) + ℓ (Fin.init v))) = Fin.init v := by
            ext j; simp [Fin.init]
          rw [hinit]; ring
        · simp [Tlin, Tinv, Fin.init]
      right_inv := fun v => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Tlin, Tinv, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
          have hinit : Fin.init (Fin.snoc (Fin.init v) (v (Fin.last N) - ℓ (Fin.init v))) = Fin.init v := by
            ext j; simp [Fin.init]
          rw [hinit]; ring
        · simp [Tlin, Tinv, Fin.init] }

private lemma shearEquiv_snoc_zero (N : ℕ) (ℓ : (Fin N → ℂ) →L[ℂ] ℂ) (u : Fin N → ℂ) :
    shearEquiv N ℓ (Fin.snoc (α := fun _ => ℂ) u 0) = Fin.snoc (α := fun _ => ℂ) u (ℓ u) := by
  have hinit : Fin.init (Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)) = u := by ext j; simp [Fin.init]
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => ℂ) (Fin.init (Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)))
      ((Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)) (Fin.last N) +
        ℓ (Fin.init (Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)))) (Fin.last N) =
      Fin.snoc (α := fun _ => ℂ) u (ℓ u) (Fin.last N)
    simp only [Fin.snoc_last, hinit, zero_add]
  · change Fin.snoc (α := fun _ => ℂ) (Fin.init (Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)))
      ((Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)) (Fin.last N) +
        ℓ (Fin.init (Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)))) j.castSucc =
      Fin.snoc (α := fun _ => ℂ) u (ℓ u) j.castSucc
    simp only [Fin.snoc_castSucc, hinit]

private lemma holoRawSheaf_H'_preimage_cle (N : ℕ) (W : Opens (Fin N → ℂ))
    (T : (Fin N → ℂ) ≃L[ℂ] (Fin N → ℂ)) (k : ℕ)
    (hW : Subsingleton ((holoRawSheaf N).H' (k + 1) W)) :
    Subsingleton ((holoRawSheaf N).H' (k + 1) ⟨T ⁻¹' (W : Set (Fin N → ℂ)), W.isOpen.preimage T.continuous⟩) := by
  let W1 : Opens (Fin N → ℂ) := ⟨T ⁻¹' (W : Set (Fin N → ℂ)), W.isOpen.preimage T.continuous⟩
  have hW_H : Subsingleton (((restrictSh (X := TopCat.of (Fin N → ℂ)) W).obj (holoRawSheaf N)).H (k + 1)) :=
    (subsingleton_H'_iff_subsingleton_H_restrict (X := TopCat.of (Fin N → ℂ)) W k (holoRawSheaf N)).mp hW
  let eW : ↥W1 ≃ₜ ↥W :=
    { toFun := fun z => ⟨T z.1, z.2⟩
      invFun := fun z => ⟨T.symm z.1, by change T (T.symm z.1) ∈ (W : Set _); rw [T.apply_symm_apply]; exact z.2⟩
      left_inv := fun z => Subtype.ext (T.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (T.apply_symm_apply z.1)
      continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk fun x => x.2
      continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk fun x => by
        change T (T.symm x.1) ∈ (W : Set _); rw [T.apply_symm_apply]; exact x.2 }
  have hT_md : ContMDiff (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, Fin N → ℂ)) ∞ T := T.contDiff.contMDiff
  have hTi_md : ContMDiff (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, Fin N → ℂ)) ∞ T.symm := T.symm.contDiff.contMDiff
  let pfW := pushSh (TopCat.ofHom ⟨eW, eW.continuous⟩)
  have hpfH : Subsingleton ((pfW.obj ((restrictSh (X := TopCat.of (Fin N → ℂ)) W1).obj (holoRawSheaf N))).H (k + 1)) := by
    let isoW : pfW.obj ((restrictSh (X := TopCat.of (Fin N → ℂ)) W1).obj (holoRawSheaf N)) ≅
        (restrictSh (X := TopCat.of (Fin N → ℂ)) W).obj (holoRawSheaf N) :=
      { hom := ⟨⟨fun V => AddCommGrpCat.ofHom
          { toFun := fun f => ⟨fun z => f.1 ⟨T.symm z.1, by
                rcases z.2 with ⟨w, hw, hweq⟩
                refine ⟨eW.symm w, by
                  change eW (eW.symm w) ∈ unop V; rw [eW.apply_symm_apply]; exact hw, ?_⟩
                exact congrArg T.symm hweq⟩,
              ContMDiff.comp f.2 ((ContMDiff.subtypeVal_comp_iff _ _).mp (hTi_md.comp contMDiff_subtype_val))⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }, fun _ _ _ => rfl⟩⟩
        inv := ⟨⟨fun V => AddCommGrpCat.ofHom
          { toFun := fun g => ⟨fun z => g.1 ⟨T z.1, by
                rcases z.2 with ⟨w, hw, hweq⟩
                exact ⟨eW w, hw, congrArg T hweq⟩⟩,
              ContMDiff.comp g.2 ((ContMDiff.subtypeVal_comp_iff _ _).mp (hT_md.comp contMDiff_subtype_val))⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }, fun _ _ _ => rfl⟩⟩
        hom_inv_id := by
          ext V f; apply ContMDiffMap.ext; intro z
          exact congrArg (fun p => f.1 p) (Subtype.ext (T.symm_apply_apply z.1))
        inv_hom_id := by
          ext V g; apply ContMDiffMap.ext; intro z
          exact congrArg (fun p => g.1 p) (Subtype.ext (T.apply_symm_apply z.1)) }
    exact subsingleton_H_of_iso isoW (k + 1) hW_H
  have hW1_H : Subsingleton (((restrictSh (X := TopCat.of (Fin N → ℂ)) W1).obj (holoRawSheaf N)).H (k + 1)) :=
    (subsingleton_H_pushforward_iff (TopCat.ofHom ⟨eW, eW.continuous⟩) eW.isClosedEmbedding k _).mp hpfH
  exact (subsingleton_H'_iff_subsingleton_H_restrict (X := TopCat.of (Fin N → ℂ)) W1 k (holoRawSheaf N)).mpr hW1_H

/-- Hyperplane slicing along `z (Fin.last N) = ℓ (Fin.init z)` by linear change of coordinates. -/
private theorem hyperplane_slice_general
    (hHad : ∀ (N : ℕ) (U : Opens (Fin (N + 1) → ℂ)) (p : Fin (N + 1) → ℂ),
      p ∈ (U : Set (Fin (N + 1) → ℂ)) → p (Fin.last N) = 0 →
      ∀ (f : (Fin (N + 1) → ℂ) → ℂ), ContDiffOn ℂ ∞ f (U : Set (Fin (N + 1) → ℂ)) →
      (∀ z ∈ (U : Set (Fin (N + 1) → ℂ)), z (Fin.last N) = 0 → f z = 0) →
        ∃ (V : Opens (Fin (N + 1) → ℂ)) (q : (Fin (N + 1) → ℂ) → ℂ),
          p ∈ (V : Set (Fin (N + 1) → ℂ)) ∧ V ≤ U ∧ ContDiffOn ℂ ∞ q (V : Set (Fin (N + 1) → ℂ)) ∧
          ∀ z ∈ (V : Set (Fin (N + 1) → ℂ)), f z = z (Fin.last N) * q z)
    (N : ℕ) (W : Opens (Fin (N + 1) → ℂ)) (ℓ : (Fin N → ℂ) →L[ℂ] ℂ)
    (hW : ∀ k : ℕ, Subsingleton ((holoRawSheaf (N + 1)).H' (k + 1) W)) :
    let ι : (Fin N → ℂ) → (Fin (N + 1) → ℂ) := fun u => Fin.snoc u (ℓ u)
    let W' : Opens (Fin N → ℂ) := ⟨ι ⁻¹' (W : Set (Fin (N + 1) → ℂ)),
      W.isOpen.preimage (continuous_pi fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [ι] using ℓ.continuous
        · simpa [ι] using continuous_apply j)⟩
    (∀ k : ℕ, Subsingleton ((holoRawSheaf N).H' (k + 1) W')) ∧
    ∀ g : (holoRawSheaf N).obj.obj (op W'),
      ∃ f : (holoRawSheaf (N + 1)).obj.obj (op W),
        ∀ u : ↥W', f.1 ⟨ι u.1, u.2⟩ = g.1 u := by
  intro ι W'
  let T : (Fin (N + 1) → ℂ) ≃L[ℂ] (Fin (N + 1) → ℂ) := shearEquiv N ℓ
  let W1 : Opens (Fin (N + 1) → ℂ) := ⟨T ⁻¹' (W : Set (Fin (N + 1) → ℂ)), W.isOpen.preimage T.continuous⟩
  have hW1 : ∀ k : ℕ, Subsingleton ((holoRawSheaf (N + 1)).H' (k + 1) W1) :=
    fun k => holoRawSheaf_H'_preimage_cle (N + 1) W T k (hW k)
  have hT_snoc : ∀ u : Fin N → ℂ, T (Fin.snoc (α := fun _ => ℂ) u 0) = ι u :=
    shearEquiv_snoc_zero N ℓ
  let W0' : Opens (Fin N → ℂ) := ⟨(fun u => Fin.snoc (α := fun _ => ℂ) u 0) ⁻¹' (W1 : Set (Fin (N + 1) → ℂ)),
    W1.isOpen.preimage (continuous_pi fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using continuous_const
      · simpa using continuous_apply j)⟩
  have hW'_eq : W0' = W' := by
    ext u; change T (Fin.snoc (α := fun _ => ℂ) u 0) ∈ (W : Set _) ↔ ι u ∈ (W : Set _); rw [hT_snoc]
  obtain ⟨hH', hsurj⟩ := hyperplane_slice_coord hHad N W1 hW1
  refine ⟨fun k => hW'_eq ▸ hH' k, fun g => ?_⟩
  let g0 : (holoRawSheaf N).obj.obj (op W0') := (holoRawSheaf N).obj.map (homOfLE hW'_eq.le).op g
  obtain ⟨f1, hf1⟩ := hsurj g0
  have hTi_md : ContMDiff (𝓘(ℂ, Fin (N + 1) → ℂ)) (𝓘(ℂ, Fin (N + 1) → ℂ)) ∞ T.symm := T.symm.contDiff.contMDiff
  let f : (holoRawSheaf (N + 1)).obj.obj (op W) :=
    ⟨fun z => f1.1 ⟨T.symm z.1, by change T (T.symm z.1) ∈ (W : Set _); rw [T.apply_symm_apply]; exact z.2⟩,
      ContMDiff.comp f1.2 ((ContMDiff.subtypeVal_comp_iff _ _).mp (hTi_md.comp contMDiff_subtype_val))⟩
  refine ⟨f, fun u => ?_⟩
  have hu0 : u.1 ∈ (W0' : Set (Fin N → ℂ)) := hW'_eq.symm ▸ u.2
  have h1 := hf1 ⟨u.1, hu0⟩
  dsimp only [f]
  have hts : T.symm (ι u.1) = Fin.snoc (α := fun _ => ℂ) u.1 0 := by rw [← hT_snoc u.1, T.symm_apply_apply]
  have hleft : f1.1 ⟨T.symm (ι u.1), by change T (T.symm (ι u.1)) ∈ (W : Set _); rw [T.apply_symm_apply]; exact u.2⟩ =
      f1.1 ⟨Fin.snoc (α := fun _ => ℂ) u.1 0, hu0⟩ :=
    congrArg (fun p : ↥W1 => f1.1 p) (Subtype.ext hts)
  exact hleft.trans h1

/-- Induction on `m`: every disc-polytope inherits vanishing of `H' (k + 1)` and surjectivity of
restriction from its ambient polydisc. -/
private theorem discPolytope_vanishing_and_surj (h1 : H1)
    (hHad : ∀ (N : ℕ) (U : Opens (Fin (N + 1) → ℂ)) (p : Fin (N + 1) → ℂ),
      p ∈ (U : Set (Fin (N + 1) → ℂ)) → p (Fin.last N) = 0 →
      ∀ (f : (Fin (N + 1) → ℂ) → ℂ), ContDiffOn ℂ ∞ f (U : Set (Fin (N + 1) → ℂ)) →
      (∀ z ∈ (U : Set (Fin (N + 1) → ℂ)), z (Fin.last N) = 0 → f z = 0) →
        ∃ (V : Opens (Fin (N + 1) → ℂ)) (q : (Fin (N + 1) → ℂ) → ℂ),
          p ∈ (V : Set (Fin (N + 1) → ℂ)) ∧ V ≤ U ∧ ContDiffOn ℂ ∞ q (V : Set (Fin (N + 1) → ℂ)) ∧
          ∀ z ∈ (V : Set (Fin (N + 1) → ℂ)), f z = z (Fin.last N) * q z)
    (d : ℕ) :
    ∀ (m : ℕ) (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ)
      (c : Fin (d + m) → ℂ) (r : Fin (d + m) → ℝ), (∀ j, 0 < r j) →
      (∀ k : ℕ, Subsingleton ((holoRawSheaf d).H' (k + 1) (discPolytope L c r))) ∧
      ∀ g : (holoRawSheaf d).obj.obj (op (discPolytope L c r)),
        ∃ F : (holoRawSheaf (d + m)).obj.obj (op (polydisc c r)),
          ∀ z : ↥(discPolytope L c r), F.1 ⟨embed L z.1, z.2⟩ = g.1 z := by
  -- Prove more generally for ANY open `W ⊆ Fin (d + m) → ℂ` with vanishing `H' (k + 1)`!
  suffices hgen : ∀ (m : ℕ) (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ)
      (W : Opens (Fin (d + m) → ℂ)),
      (∀ k : ℕ, Subsingleton ((holoRawSheaf (d + m)).H' (k + 1) W)) →
      let P : Opens (Fin d → ℂ) := ⟨embed L ⁻¹' (W : Set (Fin (d + m) → ℂ)),
        W.isOpen.preimage (continuous_embed L)⟩
      (∀ k : ℕ, Subsingleton ((holoRawSheaf d).H' (k + 1) P)) ∧
      ∀ g : (holoRawSheaf d).obj.obj (op P),
        ∃ F : (holoRawSheaf (d + m)).obj.obj (op W),
          ∀ z : ↥P, F.1 ⟨embed L z.1, z.2⟩ = g.1 z by
    intro m L c r hr
    refine hgen m L (polydisc c r) fun k => ?_
    exact subsingleton_H'_of_iso (holoManifoldSheafIso (d + m) (Fin (d + m) → ℂ)).symm
      (polydisc c r) (k + 1) (h1 (d + m) c r hr (polydisc c r) rfl k)
  intro m
  induction m with
  | zero =>
    intro L W hW P
    have hemb : embed L = id := by
      ext z i
      change Fin.addCases (m := d) (n := 0) z (fun j => L j z) (Fin.castAdd 0 i) = z i
      rw [Fin.addCases_left]
    have hPW : P = W := by ext z; change embed L z ∈ (W : Set _) ↔ z ∈ (W : Set _); rw [hemb]; rfl
    refine ⟨fun k => hPW ▸ hW k, fun g => ?_⟩
    refine ⟨(holoRawSheaf d).obj.map (homOfLE hPW.symm.le).op g, fun z => ?_⟩
    change g.1 ⟨embed L z.1, _⟩ = g.1 z
    exact congrArg (fun p : ↥P => g.1 p) (Subtype.ext (show embed L z.1 = z.1 from congrFun hemb z.1))
  | succ m ih =>
    intro L W hW P
    -- Slice `W ⊆ Fin (d + m + 1) → ℂ` by `ℓ u = L (Fin.last m) (fun i => u (Fin.castAdd m i))`
    let proj_d : (Fin (d + m) → ℂ) →L[ℂ] (Fin d → ℂ) :=
      ContinuousLinearMap.pi fun i : Fin d =>
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + m) => ℂ) (Fin.castAdd m i)
    let ℓ : (Fin (d + m) → ℂ) →L[ℂ] ℂ := (L (Fin.last m)).comp proj_d
    obtain ⟨hW'_H, hW'_surj⟩ := hyperplane_slice_general hHad (d + m) W ℓ hW
    let ι : (Fin (d + m) → ℂ) → (Fin (d + m + 1) → ℂ) := fun u => Fin.snoc u (ℓ u)
    let W' : Opens (Fin (d + m) → ℂ) := ⟨ι ⁻¹' (W : Set (Fin (d + m + 1) → ℂ)),
      W.isOpen.preimage (continuous_pi fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [ι] using ℓ.continuous
        · simpa [ι] using continuous_apply j)⟩
    let L' : Fin m → (Fin d → ℂ) →L[ℂ] ℂ := fun j => L j.castSucc
    have hemb_comp : ∀ z : Fin d → ℂ, ι (embed L' z) = embed L z := by
      intro z
      ext k
      refine Fin.addCases (m := d) (n := m + 1) (fun i => ?_) (fun j => ?_) k
      · change ι (embed L' z) (Fin.castAdd (m + 1) i) =
          Fin.addCases (m := d) (n := m + 1) z (fun j => L j z) (Fin.castAdd (m + 1) i)
        rw [Fin.addCases_left]
        have hcast : Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc := rfl
        rw [hcast]
        simp only [ι, Fin.snoc_castSucc]
        change Fin.addCases (m := d) (n := m) z (fun j => L' j z) (Fin.castAdd m i) = z i
        rw [Fin.addCases_left]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · change ι (embed L' z) (Fin.natAdd d (Fin.last m)) =
            Fin.addCases (m := d) (n := m + 1) z (fun j => L j z) (Fin.natAdd d (Fin.last m))
          rw [Fin.addCases_right]
          have hlast : Fin.natAdd d (Fin.last m) = Fin.last (d + m) := by ext; simp
          rw [hlast]
          simp only [ι, Fin.snoc_last]
          dsimp only [ℓ, proj_d, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply]
          congr 1; ext i
          change Fin.addCases (m := d) (n := m) z (fun j => L' j z) (Fin.castAdd m i) = z i
          rw [Fin.addCases_left]
        · change ι (embed L' z) (Fin.natAdd d j'.castSucc) =
            Fin.addCases (m := d) (n := m + 1) z (fun j => L j z) (Fin.natAdd d j'.castSucc)
          rw [Fin.addCases_right]
          have hnat : Fin.natAdd d j'.castSucc = (Fin.natAdd d j').castSucc := by ext; simp
          rw [hnat]
          simp only [ι, Fin.snoc_castSucc]
          change Fin.addCases (m := d) (n := m) z (fun j => L' j z) (Fin.natAdd d j') = L j'.castSucc z
          rw [Fin.addCases_right]
    let P0 : Opens (Fin d → ℂ) := ⟨embed L' ⁻¹' (W' : Set (Fin (d + m) → ℂ)),
      W'.isOpen.preimage (continuous_embed L')⟩
    have hP_eq : P0 = P := by
      ext z; change ι (embed L' z) ∈ (W : Set _) ↔ embed L z ∈ (W : Set _); rw [hemb_comp]
    obtain ⟨hP_H, hP_surj⟩ := ih L' W' hW'_H
    refine ⟨fun k => hP_eq ▸ hP_H k, fun g => ?_⟩
    let g0 : (holoRawSheaf d).obj.obj (op P0) := (holoRawSheaf d).obj.map (homOfLE hP_eq.le).op g
    obtain ⟨F', hF'⟩ := hP_surj g0
    obtain ⟨F, hF⟩ := hW'_surj F'
    refine ⟨F, fun z => ?_⟩
    have hz0 : z.1 ∈ (P0 : Set (Fin d → ℂ)) := hP_eq.symm ▸ z.2
    have hz' : embed L' z.1 ∈ (W' : Set (Fin (d + m) → ℂ)) := by
      change ι (embed L' z.1) ∈ (W : Set _); rw [hemb_comp]; exact z.2
    have h1 := hF ⟨embed L' z.1, hz'⟩
    have h2 := hF' ⟨z.1, hz0⟩
    have h3 : F.1 ⟨embed (d := d) (m := m + 1) L z.1, z.2⟩ = F.1 ⟨ι (embed L' z.1), hz'⟩ :=
      congrArg (fun p : ↥W => F.1 p)
        (Subtype.ext (show embed (d := d) (m := m + 1) L z.1 = ι (embed L' z.1) from (hemb_comp z.1).symm))
    exact h3.trans (h1.trans h2)

/-- Convex domain vanishing on `Ω : Opens (Fin d → ℂ)`. -/
private theorem convex_domain_vanishing (h1 : H1) (h2 : H2) (h3 : H3)
    (d : ℕ) (Ω : Opens (Fin d → ℂ)) (hΩne : (Ω : Set (Fin d → ℂ)).Nonempty)
    (hΩconv : Convex ℝ (Ω : Set (Fin d → ℂ))) (k : ℕ) :
    Subsingleton (((restrictSh (X := TopCat.of (Fin d → ℂ)) Ω).obj (holoRawSheaf d)).H (k + 1)) := by
  obtain ⟨hApprox, hTsum, hHad⟩ := h3
  obtain ⟨m, L, c, r, hrpos, hcl_sub, hP_sub, hP_union⟩ := h2 d Ω hΩne hΩconv
  let P_amb : ℕ → Opens (Fin d → ℂ) := fun n => discPolytope (L n) (c n) (r n)
  let P : ℕ → Opens (TopCat.of ↥Ω) := fun n => opensPre (X := TopCat.of (Fin d → ℂ)) Ω (P_amb n)
  have hmono : ∀ n, P n ≤ P (n + 1) := fun n z hz => hcl_sub n (subset_closure hz)
  have hcov : ⨆ n, P n = ⊤ := by
    ext z
    constructor
    · intro _; trivial
    · intro _
      have hzΩ : z.1 ∈ (Ω : Set (Fin d → ℂ)) := z.2
      rw [← hP_union, Set.mem_iUnion] at hzΩ
      obtain ⟨n, hn⟩ := hzΩ
      exact Opens.mem_iSup.mpr ⟨n, hn⟩
  let F : AbSh (TopCat.of ↥Ω) := (restrictSh (X := TopCat.of (Fin d → ℂ)) Ω).obj (holoRawSheaf d)
  have hImgP : ∀ n, (opensImg (X := TopCat.of (Fin d → ℂ)) Ω).obj (P n) = P_amb n := by
    intro n
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz; exact ⟨⟨z, hP_sub n hz⟩, hz, rfl⟩
  -- 1. Acyclicity of `F` on every `P n`
  have hF_acyc : ∀ n q, Subsingleton (F.H' (q + 1) (P n)) := by
    intro n q
    rw [subsingleton_H'_iff_subsingleton_H_restrict]
    -- `(P n).sheafRestrict.obj F` is isomorphic to `(P_amb n).sheafRestrict.obj (holoRawSheaf d)` via homeo `↥(P n) ≃ₜ ↥(P_amb n)`
    let eP : ↥(P n) ≃ₜ ↥(P_amb n) :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, hP_sub n z.2⟩, z.2⟩
        left_inv := fun z => rfl
        right_inv := fun z => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let pfP := pushSh (TopCat.ofHom ⟨eP, eP.continuous⟩)
    have hP_amb_H : Subsingleton (((restrictSh (X := TopCat.of (Fin d → ℂ)) (P_amb n)).obj (holoRawSheaf d)).H (q + 1)) :=
      (subsingleton_H'_iff_subsingleton_H_restrict (X := TopCat.of (Fin d → ℂ)) (P_amb n) q (holoRawSheaf d)).mp
        ((discPolytope_vanishing_and_surj h1 hHad d (m n) (L n) (c n) (r n) (hrpos n)).1 q)
    let isoP : pfP.obj ((restrictSh (P n)).obj F) ≅
        (restrictSh (X := TopCat.of (Fin d → ℂ)) (P_amb n)).obj (holoRawSheaf d) :=
      { hom := ⟨⟨fun V => AddCommGrpCat.ofHom
          { toFun := fun s => ⟨fun z => s.1 ⟨z.1, by
                rcases z.2 with ⟨w, hw, hweq⟩
                exact ⟨⟨w.1, hP_sub n w.2⟩, ⟨eP.symm w, hw, rfl⟩, hweq⟩⟩,
              ContMDiff.comp s.2 (contMDiff_inclusion fun z hz => by
                rcases hz with ⟨w, hw, hweq⟩
                exact ⟨⟨w.1, hP_sub n w.2⟩, ⟨eP.symm w, hw, rfl⟩, hweq⟩)⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }, fun _ _ _ => rfl⟩⟩
        inv := ⟨⟨fun V => AddCommGrpCat.ofHom
          { toFun := fun s => ⟨fun z => s.1 ⟨z.1, by
                rcases z.2 with ⟨w, ⟨u, hu, huw⟩, hweq⟩
                exact ⟨eP u, hu, (congrArg Subtype.val huw).trans hweq⟩⟩,
              ContMDiff.comp s.2 (contMDiff_inclusion fun z hz => by
                rcases hz with ⟨w, ⟨u, hu, huw⟩, hweq⟩
                exact ⟨eP u, hu, (congrArg Subtype.val huw).trans hweq⟩)⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }, fun _ _ _ => rfl⟩⟩
        hom_inv_id := by ext V s; rfl
        inv_hom_id := by ext V s; rfl }
    exact (subsingleton_H_pushforward_iff (TopCat.ofHom ⟨eP, eP.continuous⟩) eP.isClosedEmbedding q _).mp
      (subsingleton_H_of_iso isoP (q + 1) hP_amb_H)
  -- 2. Runge approximation from `P (n + 1)` to `P n`
  have hRunge : ∀ n (s : (holoRawSheaf d).obj.obj (op (P_amb (n + 1)))) (ε : ℝ), 0 < ε →
      ∃ g : (Fin d → ℂ) → ℂ, ContDiff ℂ ∞ g ∧
        ∀ z : ↥(P_amb (n + 1)), z.1 ∈ (P_amb n : Set (Fin d → ℂ)) → ‖s.1 z - g z.1‖ < ε := by
    intro n s ε hε
    obtain ⟨F_poly, hF_poly⟩ :=
      (discPolytope_vanishing_and_surj h1 hHad d (m (n + 1)) (L (n + 1)) (c (n + 1)) (r (n + 1))
        (hrpos (n + 1))).2 s
    -- Compactness of `closure (P_amb n)` inside `P_amb (n + 1)` gives smaller radii `r' j < r (n + 1) j`
    have hKcomp : IsCompact (closure (P_amb n : Set (Fin d → ℂ))) := by
      have hbd : Bornology.IsBounded (P_amb n : Set (Fin d → ℂ)) := by
        let R : ℝ := ∑ i : Fin d, (‖c n (Fin.castAdd (m n) i)‖ + |r n (Fin.castAdd (m n) i)|) + 1
        refine isBounded_iff_forall_norm_le.mpr ⟨R, fun z hz => ?_⟩
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have hi := hz (Fin.castAdd (m n) i)
        simp only [embed, Fin.addCases_left] at hi
        have h1' : ‖z i‖ ≤ ‖z i - c n (Fin.castAdd (m n) i)‖ + ‖c n (Fin.castAdd (m n) i)‖ := by
          simpa [sub_add_cancel] using norm_add_le (z i - c n (Fin.castAdd (m n) i)) (c n (Fin.castAdd (m n) i))
        have h2' : ‖c n (Fin.castAdd (m n) i)‖ + |r n (Fin.castAdd (m n) i)| ≤
            ∑ i' : Fin d, (‖c n (Fin.castAdd (m n) i')‖ + |r n (Fin.castAdd (m n) i')|) :=
          Finset.single_le_sum (f := fun i' => ‖c n (Fin.castAdd (m n) i')‖ + |r n (Fin.castAdd (m n) i')|)
            (fun _ _ => by positivity) (Finset.mem_univ i)
        have h3' : r n (Fin.castAdd (m n) i) ≤ |r n (Fin.castAdd (m n) i)| := le_abs_self _
        linarith
      exact isCompact_of_isClosed_isBounded isClosed_closure hbd.closure
    have hr'_exists : ∀ j : Fin (d + m (n + 1)),
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < r (n + 1) j ∧
          ∀ z ∈ closure (P_amb n : Set (Fin d → ℂ)), ‖embed (L (n + 1)) z j - c (n + 1) j‖ < ρ := by
      intro j
      by_cases hKne : (closure (P_amb n : Set (Fin d → ℂ))).Nonempty
      · have hcont : ContinuousOn (fun z => ‖embed (L (n + 1)) z j - c (n + 1) j‖)
            (closure (P_amb n : Set (Fin d → ℂ))) :=
          (((continuous_apply j).comp (continuous_embed (L (n + 1)))).sub continuous_const).norm.continuousOn
        obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcomp.exists_isMaxOn hKne hcont
        have hz₀_lt : ‖embed (L (n + 1)) z₀ j - c (n + 1) j‖ < r (n + 1) j :=
          hcl_sub n hz₀K j
        refine ⟨(‖embed (L (n + 1)) z₀ j - c (n + 1) j‖ + r (n + 1) j) / 2, ?_, ?_, ?_⟩
        · linarith [norm_nonneg (embed (L (n + 1)) z₀ j - c (n + 1) j), hrpos (n + 1) j]
        · linarith
        · intro z hz
          have hle : ‖embed (L (n + 1)) z j - c (n + 1) j‖ ≤ ‖embed (L (n + 1)) z₀ j - c (n + 1) j‖ := hz₀max hz
          linarith
      · refine ⟨r (n + 1) j / 2, half_pos (hrpos (n + 1) j), half_lt_self (hrpos (n + 1) j), ?_⟩
        intro z hz; exact False.elim (hKne ⟨z, hz⟩)
    choose r' hr'pos hr'lt hr'mem using hr'_exists
    let Fext : (Fin (d + m (n + 1)) → ℂ) → ℂ := fun w =>
      if h : w ∈ (polydisc (c (n + 1)) (r (n + 1)) : Set (Fin (d + m (n + 1)) → ℂ)) then F_poly.1 ⟨w, h⟩ else 0
    have hFext_cd : ContDiffOn ℂ ∞ Fext (polydisc (c (n + 1)) (r (n + 1)) : Set (Fin (d + m (n + 1)) → ℂ)) :=
      (contMDiff_iff_contDiffOn_open F_poly.1).mp F_poly.2
    obtain ⟨G, hGCD, hGapprox⟩ := hApprox (d + m (n + 1)) (c (n + 1)) (r (n + 1)) r' hr'pos hr'lt Fext hFext_cd ε hε
    refine ⟨G ∘ embed (L (n + 1)), hGCD.comp (contDiff_embed (L (n + 1))), fun z hz => ?_⟩
    have h1' : embed (L (n + 1)) z.1 ∈ (polydisc (c (n + 1)) r' : Set (Fin (d + m (n + 1)) → ℂ)) :=
      fun j => hr'mem j z.1 (subset_closure hz)
    have h2' := hGapprox (embed (L (n + 1)) z.1) h1'
    have h3' : Fext (embed (L (n + 1)) z.1) = s.1 z := by
      have hz' : embed (L (n + 1)) z.1 ∈ (polydisc (c (n + 1)) (r (n + 1)) : Set (Fin (d + m (n + 1)) → ℂ)) := z.2
      simp only [Fext, hz', ↓reduceDIte]
      exact hF_poly z
    simpa [h3'] using h2'
  -- 3. Mittag-Leffler surjectivity on `F (P n)`
  have hML : ∀ b : ∀ n, F.obj.obj (op (P n)), ∃ a : ∀ n, F.obj.obj (op (P n)),
      ∀ n, a n - F.obj.map (homOfLE (hmono n)).op (a (n + 1)) = b n := by
    intro b
    -- Convert `b (n + 1)` to a section on `P_amb (n + 1)` and approximate by entire `p (n + 1)`
    let bAmb : ∀ n, (holoRawSheaf d).obj.obj (op (P_amb n)) := fun n =>
      (holoRawSheaf d).obj.map (homOfLE (hImgP n).symm.le).op (b n)
    have hp_exists : ∀ n, ∃ p : (Fin d → ℂ) → ℂ, ContDiff ℂ ∞ p ∧
        ∀ z : ↥(P_amb (n + 1)), z.1 ∈ (P_amb n : Set (Fin d → ℂ)) →
          ‖(bAmb (n + 1)).1 z - p z.1‖ < (1 / 2 : ℝ) ^ n :=
      fun n => hRunge n (bAmb (n + 1)) ((1 / 2 : ℝ) ^ n) (by positivity)
    choose p_succ hp_cd hp_approx using hp_exists
    let p : ℕ → (Fin d → ℂ) → ℂ := fun n => match n with
      | 0 => fun _ => 0
      | k + 1 => p_succ k
    have hp_cd_all : ∀ n, ContDiff ℂ ∞ (p n) := fun n => by cases n with | zero => exact contDiff_const | succ k => exact hp_cd k
    -- Remainder `rem k` on `P_amb k` is `bAmb k - p k`, bounded by `(1/2)^(k-1)` on `P_amb (k-1)` (hence on `P_amb n` for `k ≥ n + 1`)
    let rem : ∀ k, (Fin d → ℂ) → ℂ := fun k z =>
      if h : z ∈ (P_amb k : Set (Fin d → ℂ)) then (bAmb k).1 ⟨z, h⟩ - p k z else 0
    have hP_mono_amb : ∀ {i j : ℕ}, i ≤ j → (P_amb i : Set (Fin d → ℂ)) ⊆ (P_amb j : Set (Fin d → ℂ)) := by
      intro i j hij
      induction hij with
      | refl => exact Subset.rfl
      | @step k _ ih => exact ih.trans (subset_closure.trans (hcl_sub k))
    have hrem_cd : ∀ n k, ContDiffOn ℂ ∞ (rem (n + 1 + k)) (P_amb n : Set (Fin d → ℂ)) := by
      intro n k
      have hsub : (P_amb n : Set (Fin d → ℂ)) ⊆ (P_amb (n + 1 + k) : Set (Fin d → ℂ)) :=
        hP_mono_amb (by omega)
      have hb_cd : ContDiffOn ℂ ∞
          (fun z => if h : z ∈ (P_amb (n + 1 + k) : Set (Fin d → ℂ)) then (bAmb (n + 1 + k)).1 ⟨z, h⟩ else 0)
          (P_amb (n + 1 + k) : Set (Fin d → ℂ)) :=
        (contMDiff_iff_contDiffOn_open (bAmb (n + 1 + k)).1).mp (bAmb (n + 1 + k)).2
      refine ((hb_cd.sub (hp_cd_all (n + 1 + k)).contDiffOn).mono hsub).congr fun z hz => ?_
      have hz' : z ∈ (P_amb (n + 1 + k) : Set (Fin d → ℂ)) := hsub hz
      simp only [rem, hz', ↓reduceDIte]
    have hrem_bd : ∀ n k, ∀ z ∈ (P_amb n : Set (Fin d → ℂ)), ‖rem (n + 1 + k) z‖ ≤ (1 / 2 : ℝ) ^ (n + k) := by
      intro n k z hz
      have hnk : n + 1 + k = (n + k) + 1 := by omega
      have hz_prev : z ∈ (P_amb (n + k) : Set (Fin d → ℂ)) := hP_mono_amb (by omega) hz
      have hz_cur : z ∈ (P_amb (n + 1 + k) : Set (Fin d → ℂ)) := hP_mono_amb (by omega) hz
      simp only [rem, hz_cur, ↓reduceDIte]
      have happrox := hp_approx (n + k) ⟨z, hnk ▸ hz_cur⟩ hz_prev
      have heq_b : ∀ (a b : ℕ) (hab : a = b) (hza : z ∈ (P_amb a : Set (Fin d → ℂ))),
          (bAmb a).1 ⟨z, hza⟩ - p a z = (bAmb b).1 ⟨z, hab ▸ hza⟩ - p b z := by
        rintro a _ rfl _; rfl
      rw [heq_b (n + 1 + k) ((n + k) + 1) hnk hz_cur]
      exact happrox.le
    have hsum_u : ∀ n, Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k)) := fun n => by
      have : (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k)) = fun k => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
        ext k; rw [pow_add]
      rw [this]
      exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have htail_cd : ∀ n, ContDiffOn ℂ ∞ (fun z => ∑' k, rem (n + 1 + k) z) (P_amb n : Set (Fin d → ℂ)) :=
      fun n => hTsum d (P_amb n) (fun k => rem (n + 1 + k)) (fun k => (1 / 2 : ℝ) ^ (n + k))
        (hsum_u n) (hrem_cd n) (hrem_bd n)
    -- Define `a_fn n z := rem n z + (∑' k, rem (n + 1 + k) z) - ∑ j ∈ Finset.range n, p j z` on `P_amb n`
    let aAmb : ∀ n, (holoRawSheaf d).obj.obj (op (P_amb n)) := fun n =>
      ⟨fun z => rem n z.1 + (∑' k, rem (n + 1 + k) z.1) - ∑ j ∈ Finset.range n, p j z.1, by
        refine (contMDiff_iff_contDiffOn_open _).mpr ?_
        have h1' : ContDiffOn ℂ ∞ (rem n) (P_amb n : Set (Fin d → ℂ)) := by
          have hb_cd := (contMDiff_iff_contDiffOn_open (bAmb n).1).mp (bAmb n).2
          exact (hb_cd.sub (hp_cd_all n).contDiffOn).congr fun z hz => by
            have hz' : z ∈ (P_amb n : Set (Fin d → ℂ)) := hz
            simp only [rem, hz', ↓reduceDIte]
        have h3' : ContDiffOn ℂ ∞ (fun z => ∑ j ∈ Finset.range n, p j z) (P_amb n : Set (Fin d → ℂ)) :=
          ContDiffOn.sum fun j _ => (hp_cd_all j).contDiffOn
        exact ((h1'.add (htail_cd n)).sub h3').congr fun z hz => by
          have hz' : z ∈ (P_amb n : Set (Fin d → ℂ)) := hz
          simp only [hz', ↓reduceDIte]⟩
    let a : ∀ n, F.obj.obj (op (P n)) := fun n =>
      (holoRawSheaf d).obj.map (homOfLE (hImgP n).le).op (aAmb n)
    refine ⟨a, fun n => ?_⟩
    apply ContMDiffMap.ext; intro z
    have hzP : z.1 ∈ (P_amb n : Set (Fin d → ℂ)) := by
      rcases z.2 with ⟨w, hw, hweq⟩
      rw [← show w.1 = z.1 from hweq]
      exact hw
    have hzP1 : z.1 ∈ (P_amb (n + 1) : Set (Fin d → ℂ)) := hcl_sub n (subset_closure hzP)
    have hsum_z : Summable (fun k : ℕ => rem (n + 1 + k) z.1) :=
      Summable.of_norm_bounded (hsum_u n) fun k => hrem_bd n k z.1 hzP
    have htsum_split : (∑' k, rem (n + 1 + k) z.1) =
        rem (n + 1) z.1 + ∑' k, rem (n + 1 + 1 + k) z.1 := by
      have h := hsum_z.tsum_eq_zero_add
      refine h.trans ?_
      congr 1; congr 1; funext k; congr 1; omega
    have hfin_split : ∑ j ∈ Finset.range (n + 1), p j z.1 = (∑ j ∈ Finset.range n, p j z.1) + p n z.1 :=
      Finset.sum_range_succ _ n
    change (rem n z.1 + (∑' k, rem (n + 1 + k) z.1) - ∑ j ∈ Finset.range n, p j z.1) -
      (rem (n + 1) z.1 + (∑' k, rem (n + 1 + 1 + k) z.1) - ∑ j ∈ Finset.range (n + 1), p j z.1) = (b n).1 z
    rw [htsum_split, hfin_split]
    have hrem_n : rem n z.1 = (b n).1 z - p n z.1 := by
      simp only [rem, hzP, ↓reduceDIte]
      rfl
    rw [hrem_n]
    ring
  exact milnor_lim1_vanishing P hmono hcov k F hF_acyc hML

end Helpers

/-- Main reduction theorem: `H1 → H2 → H3 → OMA.R_mo_346293_R1_H2_R1_H2_R1.H1`. -/
theorem main : H1 → H2 → H3 → OMA.R_mo_346293_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 d _ X _ _ _ _ _ U x hsub hconv k
  refine subsingleton_H'_of_iso (holoManifoldSheafIso d X) U (k + 1) ?_
  by_cases hne : (U : Set X).Nonempty
  · let e := chartAt (Fin d → ℂ) x
    let Ω : Opens (Fin d → ℂ) := ⟨e '' (U : Set X), e.isOpen_image_of_subset_source U.isOpen hsub⟩
    have hΩne : (Ω : Set (Fin d → ℂ)).Nonempty := hne.image e
    have hΩ_H : Subsingleton (((restrictSh (X := TopCat.of (Fin d → ℂ)) Ω).obj (holoRawSheaf d)).H (k + 1)) :=
      convex_domain_vanishing h1 h2 h3 d Ω hΩne hconv k
    let φ : ↥U ≃ₜ ↥Ω := e.homeomorphOfImageSubsetSource hsub rfl
    let pfφ := pushSh (TopCat.ofHom ⟨φ, φ.continuous⟩)
    have he_md : ContMDiffOn (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, Fin d → ℂ)) ∞ e e.source :=
      contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (x := x)
    have hes_md : ContMDiffOn (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, Fin d → ℂ)) ∞ e.symm e.target :=
      contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin d → ℂ)) (x := x)
    have hφ_val : ∀ u : ↥U, (φ u).1 = e u.1 := fun _ => rfl
    have hφs_val : ∀ w : ↥Ω, (φ.symm w).1 = e.symm w.1 := fun w => by
      have h1 : e (φ.symm w).1 = w.1 := congrArg Subtype.val (φ.apply_symm_apply w)
      rw [← h1, e.left_inv (hsub (φ.symm w).2)]
    let isoChart : pfφ.obj ((restrictSh (X := TopCat.of X) U).obj (holoManifoldRawSheaf d X)) ≅
        (restrictSh (X := TopCat.of (Fin d → ℂ)) Ω).obj (holoRawSheaf d) :=
      { hom := ⟨⟨fun V => AddCommGrpCat.ofHom
          { toFun := fun f => ⟨fun z => f.1 ⟨e.symm z.1, by
                rcases z.2 with ⟨w, hw, hweq⟩
                refine ⟨φ.symm w, by change φ (φ.symm w) ∈ unop V; rw [φ.apply_symm_apply]; exact hw, ?_⟩
                change (φ.symm w).1 = e.symm z.1
                rw [hφs_val, show w.1 = z.1 from hweq]⟩,
              ContMDiff.comp f.2 ((ContMDiff.subtypeVal_comp_iff _ _).mp (fun z => by
                have hz_t : z.1 ∈ e.target := by
                  rcases z.2 with ⟨w, _, hweq⟩
                  rcases w.2 with ⟨u, huU, huEq⟩
                  rw [← show w.1 = z.1 from hweq, ← huEq]
                  exact e.map_source (hsub huU)
                exact (hes_md.contMDiffAt (e.open_target.mem_nhds hz_t)).comp z
                  contMDiff_subtype_val.contMDiffAt))⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }, fun _ _ _ => rfl⟩⟩
        inv := ⟨⟨fun V => AddCommGrpCat.ofHom
          { toFun := fun g => ⟨fun u => g.1 ⟨e u.1, by
                rcases u.2 with ⟨w, hw, hweq⟩
                refine ⟨φ w, hw, ?_⟩
                change (φ w).1 = e u.1
                rw [hφ_val, show w.1 = u.1 from hweq]⟩,
              ContMDiff.comp g.2 ((ContMDiff.subtypeVal_comp_iff _ _).mp (fun u => by
                have hu_s : u.1 ∈ e.source := by
                  rcases u.2 with ⟨w, _, hweq⟩
                  rw [← show w.1 = u.1 from hweq]
                  exact hsub w.2
                exact (he_md.contMDiffAt (e.open_source.mem_nhds hu_s)).comp u
                  contMDiff_subtype_val.contMDiffAt))⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }, fun _ _ _ => rfl⟩⟩
        hom_inv_id := by
          ext V f; apply ContMDiffMap.ext; intro u
          have hu_s : u.1 ∈ e.source := by
            rcases u.2 with ⟨w, _, hweq⟩; rw [← show w.1 = u.1 from hweq]; exact hsub w.2
          exact congrArg (fun p => f.1 p) (Subtype.ext (e.left_inv hu_s))
        inv_hom_id := by
          ext V g; apply ContMDiffMap.ext; intro z
          have hz_t : z.1 ∈ e.target := by
            rcases z.2 with ⟨w, _, hweq⟩
            rcases w.2 with ⟨u, huU, huEq⟩
            rw [← show w.1 = z.1 from hweq, ← huEq]
            exact e.map_source (hsub huU)
          exact congrArg (fun p => g.1 p) (Subtype.ext (e.right_inv hz_t)) }
    have hpfH : Subsingleton ((pfφ.obj ((restrictSh (X := TopCat.of X) U).obj (holoManifoldRawSheaf d X))).H (k + 1)) :=
      subsingleton_H_of_iso isoChart (k + 1) hΩ_H
    have hUH : Subsingleton (((restrictSh (X := TopCat.of X) U).obj (holoManifoldRawSheaf d X)).H (k + 1)) :=
      (subsingleton_H_pushforward_iff (TopCat.ofHom ⟨φ, φ.continuous⟩) φ.isClosedEmbedding k _).mp hpfH
    exact (subsingleton_H'_iff_subsingleton_H_restrict (X := TopCat.of X) U k (holoManifoldRawSheaf d X)).mpr hUH
  · have hEmpty : IsEmpty ↥U := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    exact empty_case (holoManifoldRawSheaf d X) U hEmpty k

end OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1
