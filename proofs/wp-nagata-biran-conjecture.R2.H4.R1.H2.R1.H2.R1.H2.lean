import OMAReductions.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1_H2_R1
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
-/

namespace OAI
section -- MOD 238: OAI.AlgebraicGeometry.Seshadri.Cohomology.TripleFree
section
namespace MaximalSeshadri.ModuleMayerVietoris
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ModuleFlasque
universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
lemma freeOpen_hom_ext {A B Q : Opens X} (hA : A ≤ Q) (hB : B ≤ Q) (h : A ⊔ B = Q)
    {N : SheafOfModules R} {f g : freeOpen R Q ⟶ N}
    (ha : freeOpenMap R (homOfLE hA) ≫ f = freeOpenMap R (homOfLE hA) ≫ g)
    (hb : freeOpenMap R (homOfLE hB) ≫ f = freeOpenMap R (homOfLE hB) ≫ g) : f = g := by
  subst Q
  apply CategoryTheory.IsPushout.hom_ext (freeOpen_isPushout R A B) ha hb
lemma freeOpen_glue3 {U V W : Opens X} {N : SheafOfModules R}
    (f : freeOpen R U ⟶ N) (g : freeOpen R V ⟶ N) (h : freeOpen R W ⟶ N)
    (hfg : freeOpenMap R (homOfLE (show U ⊓ V ≤ U from inf_le_left)) ≫ f =
      freeOpenMap R (homOfLE (show U ⊓ V ≤ V from inf_le_right)) ≫ g)
    (hfh : freeOpenMap R (homOfLE (show U ⊓ W ≤ U from inf_le_left)) ≫ f =
      freeOpenMap R (homOfLE (show U ⊓ W ≤ W from inf_le_right)) ≫ h)
    (hgh : freeOpenMap R (homOfLE (show V ⊓ W ≤ V from inf_le_left)) ≫ g =
      freeOpenMap R (homOfLE (show V ⊓ W ≤ W from inf_le_right)) ≫ h) :
    ∃ l : freeOpen R ((U ⊔ V) ⊔ W) ⟶ N,
      freeOpenMap R (homOfLE (le_sup_left.trans le_sup_left)) ≫ l = f ∧
      freeOpenMap R (homOfLE (le_sup_right.trans le_sup_left)) ≫ l = g ∧
      freeOpenMap R (homOfLE le_sup_right) ≫ l = h := by
  let p : freeOpen R (U ⊔ V) ⟶ N := CategoryTheory.IsPushout.desc (freeOpen_isPushout R U V) f g hfg
  have hpU : freeOpenMap R (homOfLE (show U ≤ U ⊔ V from le_sup_left)) ≫ p = f :=
    CategoryTheory.IsPushout.inl_desc (freeOpen_isPushout R U V) f g hfg
  have hpV : freeOpenMap R (homOfLE (show V ≤ U ⊔ V from le_sup_right)) ≫ p = g :=
    CategoryTheory.IsPushout.inr_desc (freeOpen_isPushout R U V) f g hfg
  have hp : freeOpenMap R (homOfLE (show (U ⊔ V) ⊓ W ≤ U ⊔ V from inf_le_left)) ≫ p =
      freeOpenMap R (homOfLE (show (U ⊔ V) ⊓ W ≤ W from inf_le_right)) ≫ h := by
    apply freeOpen_hom_ext R (A := U ⊓ W) (B := V ⊓ W)
      (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl) (inf_sup_right U V W).symm
    · simp only [← Category.assoc,freeOpenMap_comp]
      change freeOpenMap R (homOfLE (inf_le_left.trans le_sup_left)) ≫ p = freeOpenMap R (homOfLE inf_le_right) ≫ h
      rw [show freeOpenMap R (homOfLE (show U ⊓ W ≤ U ⊔ V from inf_le_left.trans le_sup_left)) =
        freeOpenMap R (homOfLE (show U ⊓ W ≤ U from inf_le_left)) ≫
          freeOpenMap R (homOfLE (show U ≤ U ⊔ V from le_sup_left)) from
        (freeOpenMap_comp R _ _).symm,Category.assoc,hpU]
      exact hfh
    · simp only [← Category.assoc,freeOpenMap_comp]
      change freeOpenMap R (homOfLE (inf_le_left.trans le_sup_right)) ≫ p = freeOpenMap R (homOfLE inf_le_right) ≫ h
      rw [show freeOpenMap R (homOfLE (show V ⊓ W ≤ U ⊔ V from inf_le_left.trans le_sup_right)) =
        freeOpenMap R (homOfLE (show V ⊓ W ≤ V from inf_le_left)) ≫
          freeOpenMap R (homOfLE (show V ≤ U ⊔ V from le_sup_right)) from
        (freeOpenMap_comp R _ _).symm,Category.assoc,hpV]
      exact hgh
  let l : freeOpen R ((U ⊔ V) ⊔ W) ⟶ N := CategoryTheory.IsPushout.desc (freeOpen_isPushout R (U ⊔ V) W) p h hp
  have hl : freeOpenMap R (homOfLE (show U ⊔ V ≤ (U ⊔ V) ⊔ W from le_sup_left)) ≫ l = p :=
    CategoryTheory.IsPushout.inl_desc (freeOpen_isPushout R (U ⊔ V) W) p h hp
  refine ⟨l,?_,?_,CategoryTheory.IsPushout.inr_desc (freeOpen_isPushout R (U ⊔ V) W) p h hp⟩
  · rw [show freeOpenMap R (homOfLE (show U ≤ (U ⊔ V) ⊔ W from le_sup_left.trans le_sup_left)) =
      freeOpenMap R (homOfLE (show U ≤ U ⊔ V from le_sup_left)) ≫
        freeOpenMap R (homOfLE (show U ⊔ V ≤ (U ⊔ V) ⊔ W from le_sup_left)) from
      (freeOpenMap_comp R _ _).symm,Category.assoc,hl,hpU]
  · rw [show freeOpenMap R (homOfLE (show V ≤ (U ⊔ V) ⊔ W from le_sup_right.trans le_sup_left)) =
      freeOpenMap R (homOfLE (show V ≤ U ⊔ V from le_sup_right)) ≫
        freeOpenMap R (homOfLE (show U ⊔ V ≤ (U ⊔ V) ⊔ W from le_sup_left)) from
      (freeOpenMap_comp R _ _).symm,Category.assoc,hl,hpV]
end
end MaximalSeshadri.ModuleMayerVietoris
end
end
section -- MOD 239: OAI.AlgebraicGeometry.Seshadri.Cohomology.TripleComplex
section
namespace MaximalSeshadri.ModuleMayerVietoris
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ModuleFlasque
universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
public abbrev tripleVertices (U V W : Opens X) := freeOpen R U ⊞ (freeOpen R V ⊞ freeOpen R W)
public abbrev triplePairs (U V W : Opens X) := freeOpen R (U ⊓ V) ⊞ (freeOpen R (U ⊓ W) ⊞ freeOpen R (V ⊓ W))
public def tripleD (U V W : Opens X) : triplePairs R U V W ⟶ tripleVertices R U V W :=
  biprod.desc
    (freeOpenMap R (homOfLE inf_le_left) ≫ biprod.inl -
      freeOpenMap R (homOfLE inf_le_right) ≫ biprod.inl ≫ biprod.inr)
    (biprod.desc
      (-freeOpenMap R (homOfLE inf_le_left) ≫ biprod.inl +
        freeOpenMap R (homOfLE inf_le_right) ≫ biprod.inr ≫ biprod.inr)
      (freeOpenMap R (homOfLE inf_le_left) ≫ biprod.inl ≫ biprod.inr -
        freeOpenMap R (homOfLE inf_le_right) ≫ biprod.inr ≫ biprod.inr))
public def tripleG (U V W : Opens X) : tripleVertices R U V W ⟶ freeOpen R ((U ⊔ V) ⊔ W) :=
  biprod.desc (freeOpenMap R (homOfLE (le_sup_left.trans le_sup_left)))
    (biprod.desc (freeOpenMap R (homOfLE (le_sup_right.trans le_sup_left)))
      (freeOpenMap R (homOfLE le_sup_right)))
lemma tripleDG (U V W : Opens X) : tripleD R U V W ≫ tripleG R U V W = 0 := by
  apply biprod.hom_ext'
  · simp [tripleD,tripleG,Preadditive.sub_comp,Category.assoc,freeOpenMap_comp]
  · apply biprod.hom_ext' <;>
      simp [tripleD,tripleG,Preadditive.sub_comp,Preadditive.add_comp,Preadditive.neg_comp,
        Category.assoc,freeOpenMap_comp]
public instance tripleG_epi (U V W : Opens X) : Epi (tripleG R U V W) := by
  constructor
  intro N f g h
  apply freeOpen_hom_ext R (A := U ⊔ V) (B := W) le_sup_left le_sup_right rfl
  · apply freeOpen_hom_ext R (A := U) (B := V) le_sup_left le_sup_right rfl
    · have hh := congrArg (fun z => biprod.inl ≫ z) h
      simp only [← Category.assoc,freeOpenMap_comp]
      simpa [tripleG,Category.assoc] using hh
    · have hh := congrArg (fun z => biprod.inl ≫ biprod.inr ≫ z) h
      simp only [← Category.assoc,freeOpenMap_comp]
      simpa [tripleG,Category.assoc] using hh
  · have hh := congrArg (fun z => biprod.inr ≫ biprod.inr ≫ z) h
    simpa [tripleG,Category.assoc] using hh
public def tripleG_isCokernel (U V W : Opens X) :
    IsColimit (CokernelCofork.ofπ (tripleG R U V W) (tripleDG R U V W)) := by
  apply CokernelCofork.IsColimit.ofπ'
  intro N k hk
  have hab := congrArg (fun z => biprod.inl ≫ z) hk
  have hac := congrArg (fun z => biprod.inl ≫ biprod.inr ≫ z) hk
  have hbc := congrArg (fun z => biprod.inr ≫ biprod.inr ≫ z) hk
  simp only [tripleD,Category.assoc,biprod.inl_desc_assoc,biprod.inr_desc_assoc,
    Preadditive.sub_comp,Preadditive.add_comp,Preadditive.neg_comp,Limits.comp_zero] at hab hac hbc
  apply Classical.indefiniteDescription
  obtain ⟨l,hl0,hl1,hl2⟩ := freeOpen_glue3 R (biprod.inl ≫ k)
    (biprod.inl ≫ biprod.inr ≫ k) (biprod.inr ≫ biprod.inr ≫ k)
    (sub_eq_zero.mp hab) (by simpa only [Preadditive.neg_comp,neg_add_eq_sub] using (sub_eq_zero.mp (by simpa only [Preadditive.neg_comp,neg_add_eq_sub] using hac)).symm)
    (sub_eq_zero.mp hbc)
  refine ⟨l,?_⟩
  apply biprod.hom_ext'
  · simpa [tripleG,Category.assoc] using hl0
  · apply biprod.hom_ext'
    · simpa [tripleG,Category.assoc] using hl1
    · simpa [tripleG,Category.assoc] using hl2
public abbrev tripleRelations (U V W : Opens X) := kernel (tripleG R U V W)
public def tripleToRelations (U V W : Opens X) : triplePairs R U V W ⟶ tripleRelations R U V W :=
  kernel.lift (tripleG R U V W) (tripleD R U V W) (tripleDG R U V W)
public instance tripleToRelations_epi (U V W : Opens X) : Epi (tripleToRelations R U V W) := by
  let S := ShortComplex.mk (tripleD R U V W) (tripleG R U V W) (tripleDG R U V W)
  exact S.exact_iff_epi_kernel_lift.mp (S.exact_of_g_is_cokernel (tripleG_isCokernel R U V W))
lemma tripleToRelations_cycle {U V W T : Opens X} (hU : T ≤ U) (hV : T ≤ V) (hW : T ≤ W) :
    freeOpenMap R (homOfLE (le_inf hU hV)) ≫ biprod.inl ≫ tripleToRelations R U V W +
    freeOpenMap R (homOfLE (le_inf hU hW)) ≫ biprod.inl ≫ biprod.inr ≫ tripleToRelations R U V W +
    freeOpenMap R (homOfLE (le_inf hV hW)) ≫ biprod.inr ≫ biprod.inr ≫ tripleToRelations R U V W = 0 := by
  apply (cancel_mono (kernel.ι (tripleG R U V W))).mp
  simp only [Preadditive.add_comp,Category.assoc,tripleToRelations,kernel.lift_ι,Limits.zero_comp]
  apply biprod.hom_ext
  · simp [tripleD,Category.assoc,Preadditive.comp_sub,Preadditive.comp_add,
      Preadditive.comp_neg,freeOpenMap_comp]
  · apply biprod.hom_ext <;> simp [tripleD,Category.assoc,Preadditive.comp_sub,
      Preadditive.comp_add,Preadditive.comp_neg,freeOpenMap_comp]
public abbrev tripleKernelComplex (U V W : Opens X) :=
  ShortComplex.mk (kernel.ι (tripleG R U V W)) (tripleG R U V W) (kernel.condition _)
lemma tripleKernelComplex_shortExact (U V W : Opens X) :
    (tripleKernelComplex R U V W).ShortExact := by
  exact ⟨(tripleKernelComplex R U V W).exact_of_f_is_kernel (kernelIsKernel _)⟩
end
end MaximalSeshadri.ModuleMayerVietoris
end
end
section -- MOD 240: OAI.AlgebraicGeometry.Seshadri.Cohomology.TripleExt
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian
open ModuleFlasque ModuleMayerVietoris
variable {X : Scheme.{0}}
local instance tripleExtLinear : Linear Γ(X,⊤) X.Modules := sheafLinear X
local instance tripleExtHasExt : HasExt.{1} X.Modules := schemeHasExt
public def tripleHomExtEquiv [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V W : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W) :
    let complex : ShortComplex X.Modules :=
      tripleKernelComplex (X := X.carrier) X.ringCatSheaf U V W
    ((complex.X₁ ⟶ M) ⧸ (Linear.leftComp Γ(X,⊤) M complex.f).range) ≃ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) complex.X₃ M 1 := by
  let complex : ShortComplex X.Modules :=
    tripleKernelComplex (X := X.carrier) X.ringCatSheaf U V W
  let exactness : complex.ShortExact :=
    tripleKernelComplex_shortExact (X := X.carrier) X.ringCatSheaf U V W
  refine ExtCokernel.quotientEquiv (C := X.Modules) (K := Γ(X,⊤))
    (S := complex) exactness M ?_
  change ∀ middleClass : Ext.{1} (C := X.Modules)
    (FiniteCoverCohomology.freeOpenModule U ⊞
      (FiniteCoverCohomology.freeOpenModule V ⊞ FiniteCoverCohomology.freeOpenModule W))
    M 1, middleClass = 0
  intro middleClass
  apply (Ext.biprodAddEquiv (C := X.Modules)).injective
  apply Prod.ext
  · simpa only [map_zero,Ext.biprodAddEquiv_apply_fst,Prod.fst_zero] using
       FiniteCoverCohomology.affine_open_ext_zero (X := X) U hU M 0
        ((Ext.mk₀ biprod.inl).comp middleClass (zero_add _))
  · have h (z : Ext.{1} (C := X.Modules)
        (FiniteCoverCohomology.freeOpenModule V ⊞ FiniteCoverCohomology.freeOpenModule W)
        M 1) : z = 0 := by
      apply (Ext.biprodAddEquiv (C := X.Modules)).injective
      apply Prod.ext
      · simpa only [map_zero,Ext.biprodAddEquiv_apply_fst,Prod.fst_zero] using
           FiniteCoverCohomology.affine_open_ext_zero (X := X) V hV M 0
            ((Ext.mk₀ biprod.inl).comp z (zero_add _))
      · simpa only [map_zero,Ext.biprodAddEquiv_apply_snd,Prod.snd_zero] using
           FiniteCoverCohomology.affine_open_ext_zero (X := X) W hW M 0
            ((Ext.mk₀ biprod.inr).comp z (zero_add _))
    simpa only [map_zero,Ext.biprodAddEquiv_apply_snd,Prod.snd_zero] using
      h ((Ext.mk₀ biprod.inr).comp middleClass (zero_add _))
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 241: OAI.AlgebraicGeometry.Seshadri.Cohomology.TripleTopExt
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian
open ModuleFlasque ModuleMayerVietoris
variable {X : Scheme.{0}}
local instance tripleTopExtLinear : Linear Γ(X,⊤) X.Modules := sheafLinear X
local instance tripleTopExtHasExt : HasExt.{1} X.Modules := schemeHasExt
public def tripleTopHomExtEquiv [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V W : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hc : (U ⊔ V) ⊔ W = ⊤) :
    let complex : ShortComplex X.Modules :=
      tripleKernelComplex (X := X.carrier) X.ringCatSheaf U V W
    ((complex.X₁ ⟶ M) ⧸ (Linear.leftComp Γ(X,⊤) M complex.f).range) ≃ₗ[Γ(X,⊤)]
      cohomology M 1 := by
  let complex : ShortComplex X.Modules :=
    tripleKernelComplex (X := X.carrier) X.ringCatSheaf U V W
  let topIso : complex.X₃ ≅ structureSheaf X :=
    eqToIso (congrArg (FiniteCoverCohomology.freeOpenModule (X := X)) hc) ≪≫
      FreeOpenUnit.freeTopIso X.ringCatSheaf
  exact (tripleHomExtEquiv (X := X) M U V W hU hV hW).trans
    (extSourceIso (X := X) topIso M 1)
public def tripleTopHomCohomologyOne [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V W : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hc : (U ⊔ V) ⊔ W = ⊤) :
    let complex : ShortComplex X.Modules :=
      tripleKernelComplex (X := X.carrier) X.ringCatSheaf U V W
    (complex.X₁ ⟶ M) →ₗ[Γ(X,⊤)] cohomology M 1 := by
  let complex : ShortComplex X.Modules :=
    tripleKernelComplex (X := X.carrier) X.ringCatSheaf U V W
  exact (tripleTopHomExtEquiv (X := X) M U V W hU hV hW hc).toLinearMap.comp
    (Linear.leftComp Γ(X,⊤) M complex.f).range.mkQ
lemma tripleTopHomCohomologyOne_surjective [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V W : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hc : (U ⊔ V) ⊔ W = ⊤) : Function.Surjective
      (tripleTopHomCohomologyOne M U V W hU hV hW hc) :=
  (tripleTopHomExtEquiv (X := X) M U V W hU hV hW hc).surjective.comp
    (Submodule.mkQ_surjective _)
lemma tripleTopHomCohomologyOne_zero [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V W : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hc : (U ⊔ V) ⊔ W = ⊤) :
    let complex : ShortComplex X.Modules :=
      tripleKernelComplex (X := X.carrier) X.ringCatSheaf U V W
    ∀ (x : complex.X₁ ⟶ M),
      x ∈ (Linear.leftComp Γ(X,⊤) M complex.f).range →
      tripleTopHomCohomologyOne M U V W hU hV hW hc x = 0 := by
  intro complex relation inRange
  let quotientEquiv := tripleTopHomExtEquiv (X := X) M U V W hU hV hW hc
  have class_zero : (Linear.leftComp Γ(X,⊤) M complex.f).range.mkQ relation = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr inRange
  exact (congrArg quotientEquiv class_zero).trans quotientEquiv.map_zero
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 242: OAI.AlgebraicGeometry.Seshadri.Cohomology.TripleEvaluation
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ModuleFlasque
variable {K : Type} [Field K] {X : Scheme.{0}}
local instance : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) := sheafLinear X
public def BaseHom (_k : K →+* Γ(X,⊤)) (A B : X.Modules) := A ⟶ B
public instance baseHomGroup (baseMap : K →+* Γ(X,⊤)) (source target : X.Modules) :
    AddCommGroup (BaseHom baseMap source target) :=
  Preadditive.homGroup (C := X.Modules) _ _
local instance baseHomModule (k : K →+* Γ(X,⊤)) (A B : X.Modules) :
    Module K (BaseHom k A B) := Module.compHom (A ⟶ B) k
local instance (target : X.Modules) (chart : X.Opens) :
    AddCommGroup ((freeOpen X.ringCatSheaf chart : X.Modules) ⟶ target) :=
  Preadditive.homGroup (C := X.Modules) _ _
local instance (target : X.Modules) (chart : X.Opens) :
    Module Γ(X,⊤) ((freeOpen X.ringCatSheaf chart : X.Modules) ⟶ target) :=
  sheafHomModule X _ _
public instance freeBaseHomGroup (baseMap : K →+* Γ(X,⊤)) (target : X.Modules)
    (chart : X.Opens) : AddCommGroup (BaseHom baseMap (freeOpen X.ringCatSheaf chart) target) :=
  baseHomGroup baseMap _ _
public instance freeBaseHomModule (baseMap : K →+* Γ(X,⊤)) (target : X.Modules)
    (chart : X.Opens) : Module K (BaseHom baseMap (freeOpen X.ringCatSheaf chart) target) :=
  baseHomModule baseMap _ _
public def freeBaseEquiv (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    BaseHom k (freeOpen X.ringCatSheaf U) M ≃ₗ[K] Sections k M U where
  toEquiv := (freeOpenLinearEquiv M U).toEquiv
  map_add' := (freeOpenLinearEquiv M U).map_add
  map_smul' r m := (freeOpenLinearEquiv M U).map_smul (k r) m
public def homChart (k : K →+* Γ(X,⊤)) (M : X.Modules) {U T : X.Opens} (h : T ≤ U) :
    BaseHom k (freeOpen X.ringCatSheaf U) M →ₗ[K]
      Sections (T.ι.appTop.hom.comp k) (M.restrict T.ι) ⊤ :=
  (chartTop k M T).symm.toLinearMap.comp ((res k M h).comp (freeBaseEquiv k M U).toLinearMap)
lemma homChart_natural (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V T : X.Opens}
    (h : T ≤ V) (g : V ≤ U) (f : freeOpen X.ringCatSheaf U ⟶ M) :
    homChart k M h (freeOpenMap X.ringCatSheaf (homOfLE g) ≫ f) =
      homChart k M (h.trans g) f := by
  change (chartTop k M T).symm
      (res k M h (freeBaseEquiv k M V (freeOpenMap X.ringCatSheaf (homOfLE g) ≫ f))) =
    (chartTop k M T).symm (res k M (h.trans g) (freeBaseEquiv k M U f))
  apply congrArg (chartTop k M T).symm
  change res k M h (freeOpenLinearEquiv M V (freeOpenMap X.ringCatSheaf (homOfLE g) ≫ f)) = _
  rw [freeOpenLinearEquiv_naturality]
  exact res_comp k M h g _
lemma homChart_range (k : K →+* Γ(X,⊤)) (M : X.Modules) {U T : X.Opens} (h : T ≤ U) :
    (homChart k M h).range = (chartRes k M h).range := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    refine ⟨(chartTop k M U).symm (freeBaseEquiv k M U f),?_⟩
    apply (chartTop k M T).injective
    rw [chartTop_nested,LinearEquiv.apply_symm_apply]
    exact ((chartTop k M T).apply_symm_apply _).symm
  · rintro _ ⟨m,rfl⟩
    refine ⟨(freeBaseEquiv k M U).symm (chartTop k M U m),?_⟩
    apply (chartTop k M T).injective
    simp only [homChart,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rw [chartTop_nested]
lemma homChart_injective [IsIntegral X] (k : K →+* Γ(X,⊤)) (L : LineBundle X)
    {U T : X.Opens} (h : T ≤ U) [Nonempty T] : Function.Injective (homChart k L.sheaf h) := by
  intro f g he
  apply (freeBaseEquiv k L.sheaf U).injective
  apply L.restriction_injective (homOfLE h)
  change res k L.sheaf h (freeBaseEquiv k L.sheaf U f) = res k L.sheaf h (freeBaseEquiv k L.sheaf U g)
  exact (chartTop k L.sheaf T).symm.injective he
end
end MaximalSeshadri.Geometry.BaseSections
end
end
section -- MOD 243: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlaneRelationCycles
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames ModuleFlasque ModuleMayerVietoris MaximalSeshadri.Projective MaximalSeshadri.PlaneCech
variable {K : Type} [Field K] {X : Scheme.{0}}
local instance planeRelationCyclesLinear : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) :=
  sheafLinear X
local instance {K : Type} [Field K] {X : Scheme.{0}} (k : K →+* Γ(X,⊤)) (A B : X.Modules) : Module K (BaseHom k A B) := Module.compHom (A ⟶ B) k
public def basePrecomp (k : K →+* Γ(X,⊤)) {A B : X.Modules} (M : X.Modules) (f : A ⟶ B) :
    BaseHom k B M →ₗ[K] BaseHom k A M where
  toFun g := f ≫ g
  map_add' := Preadditive.comp_add (C := X.Modules) _ _ _ f
  map_smul' r g := Linear.comp_smul _ _ _ f (k r) g
public abbrev planeRelations {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) : X.Modules :=
  tripleRelations X.ringCatSheaf (SectionOpens.isoOpen (s 0))
    (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2))
public abbrev planeVertices {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) : X.Modules :=
  tripleVertices X.ringCatSheaf (SectionOpens.isoOpen (s 0))
    (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2))
public abbrev planeRelIota {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) :
    planeRelations s ⟶ planeVertices s :=
  kernel.ι (tripleG X.ringCatSheaf (SectionOpens.isoOpen (s 0))
    (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2)))
public abbrev planeRelPi {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) :
    (show X.Modules from triplePairs X.ringCatSheaf (SectionOpens.isoOpen (s 0))
      (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2))) ⟶ planeRelations s :=
  tripleToRelations X.ringCatSheaf (SectionOpens.isoOpen (s 0))
    (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2))
public def relationA (k : K →+* Γ(X,⊤)) {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    BaseHom k (planeRelations s) L.sheaf →ₗ[K] planePair k s L 0 1 :=
  ((homChart k L.sheaf (le_inf (planeTriple_le s 0) (planeTriple_le s 1))).comp
    (basePrecomp k L.sheaf (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s))).codRestrict _ (by
      intro f; change _ ∈ (chartRes k L.sheaf _).range; rw [← homChart_range]; exact ⟨_,rfl⟩)
public def relationB (k : K →+* Γ(X,⊤)) {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    BaseHom k (planeRelations s) L.sheaf →ₗ[K] planePair k s L 0 2 :=
  ((homChart k L.sheaf (le_inf (planeTriple_le s 0) (planeTriple_le s 2))).comp
    (basePrecomp k L.sheaf (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫
      biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s))).codRestrict _ (by
      intro f; change _ ∈ (chartRes k L.sheaf _).range; rw [← homChart_range]; exact ⟨_,rfl⟩)
public def relationC (k : K →+* Γ(X,⊤)) {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    BaseHom k (planeRelations s) L.sheaf →ₗ[K] planePair k s L 1 2 :=
  ((homChart k L.sheaf (le_inf (planeTriple_le s 1) (planeTriple_le s 2))).comp
    (basePrecomp k L.sheaf (biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫
      biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s))).codRestrict _ (by
      intro f; change _ ∈ (chartRes k L.sheaf _).range; rw [← homChart_range]; exact ⟨_,rfl⟩)
public def relationCycles (k : K →+* Γ(X,⊤)) {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    BaseHom k (planeRelations s) L.sheaf →ₗ[K]
      cycles (planePair k s L 0 1) (planePair k s L 0 2) (planePair k s L 1 2) :=
  ((relationA k s L).prod ((relationB k s L).prod (relationC k s L))).codRestrict _ (by
    intro f
    let morphism : planeRelations s ⟶ L.sheaf := f
    have h := tripleToRelations_cycle X.ringCatSheaf (planeTriple_le s 0) (planeTriple_le s 1) (planeTriple_le s 2)
    let post : (freeOpen X.ringCatSheaf (planeTriple s) ⟶ planeRelations s) →+
        BaseHom k (freeOpen X.ringCatSheaf (planeTriple s)) L.sheaf :=
      { toFun := fun arrow => arrow ≫ morphism
        map_zero' := Limits.zero_comp
        map_add' := fun first second => Preadditive.add_comp _ _ _ first second morphism }
    let evaluate := (homChart k L.sheaf (le_rfl : planeTriple s ≤ planeTriple s)).toAddMonoidHom.comp post
    have evaluate_map {chart : X.Opens} (restriction : planeTriple s ≤ chart)
        (arrow : freeOpen X.ringCatSheaf chart ⟶ planeRelations s) :
        evaluate (freeOpenMap X.ringCatSheaf (homOfLE restriction) ≫ arrow) =
          homChart k L.sheaf restriction (arrow ≫ morphism) :=
      (congrArg (homChart k L.sheaf (le_rfl : planeTriple s ≤ planeTriple s))
        (Category.assoc _ _ _)).trans (homChart_natural k L.sheaf le_rfl restriction _)
    have he := congrArg evaluate h
    simp only [map_add, map_zero, evaluate_map] at he
    exact he)
lemma relationCycles_injective [IsIntegral X] (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Fin 3 → (O X ⟶ M)) [Nonempty (planeTriple s)] (L : LineBundle X) :
    Function.Injective (relationCycles k s L) := by
  intro f g h
  let : Epi (planeRelPi s) := tripleToRelations_epi X.ringCatSheaf
    (SectionOpens.isoOpen (s 0)) (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2))
  apply (cancel_epi (planeRelPi s)).mp
  apply biprod.hom_ext' (C := SheafOfModules X.ringCatSheaf)
  · have component : (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ f =
        (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ g :=
      homChart_injective k L (le_inf (planeTriple_le s 0) (planeTriple_le s 1))
        (congrArg (fun z => z.val.1.val) h)
    exact (Category.assoc _ _ _).symm.trans (component.trans (Category.assoc _ _ _))
  · apply biprod.hom_ext' (C := SheafOfModules X.ringCatSheaf)
    · have component : (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫
          biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ f =
          (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫
            biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ g :=
        homChart_injective k L (le_inf (planeTriple_le s 0) (planeTriple_le s 2))
          (congrArg (fun z => z.val.2.1.val) h)
      exact ((Category.assoc _ _ _).trans
        (congrArg (fun arrow => biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ arrow)
          (Category.assoc _ _ _))).symm.trans (component.trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun arrow => biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ arrow)
                (Category.assoc _ _ _))))
    · have component : (biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫
          biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ f =
          (biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫
            biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ g :=
        homChart_injective k L (le_inf (planeTriple_le s 1) (planeTriple_le s 2))
          (congrArg (fun z => z.val.2.2.val) h)
      exact ((Category.assoc _ _ _).trans
        (congrArg (fun arrow => biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ arrow)
          (Category.assoc _ _ _))).symm.trans (component.trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun arrow => biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ arrow)
                (Category.assoc _ _ _))))
end
end MaximalSeshadri.Geometry.BaseSections
end
end
section -- MOD 244: OAI.AlgebraicGeometry.Seshadri.Geometry.PlaneBoundaries
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames ModuleFlasque ModuleMayerVietoris MaximalSeshadri.Projective MaximalSeshadri.PlaneCech
section
variable {space : TopCat.{0}}
  (ringSheaf : Sheaf (Opens.grothendieckTopology space) RingCat.{0})
  (first second third : Opens space) {target : SheafOfModules ringSheaf}
  (morphism : tripleVertices ringSheaf first second third ⟶ target)
lemma s_p244_tripleBoundary_first :
    (biprod.inl ≫ tripleToRelations ringSheaf first second third) ≫
        (kernel.ι (tripleG ringSheaf first second third) ≫ morphism) =
      freeOpenMap ringSheaf (homOfLE inf_le_left) ≫ (biprod.inl ≫ morphism) -
        freeOpenMap ringSheaf (homOfLE inf_le_right) ≫
          (biprod.inl ≫ biprod.inr ≫ morphism) := by
  simp only [tripleToRelations, Category.assoc, kernel.lift_ι_assoc, tripleD,
    biprod.inl_desc_assoc, Preadditive.sub_comp]
lemma s_p244_tripleBoundary_second :
    (biprod.inl ≫ biprod.inr ≫ tripleToRelations ringSheaf first second third) ≫
        (kernel.ι (tripleG ringSheaf first second third) ≫ morphism) =
      -(freeOpenMap ringSheaf (homOfLE inf_le_left) ≫ (biprod.inl ≫ morphism)) +
        freeOpenMap ringSheaf (homOfLE inf_le_right) ≫
          (biprod.inr ≫ biprod.inr ≫ morphism) := by
  simp only [tripleToRelations, Category.assoc, kernel.lift_ι_assoc, tripleD,
    biprod.inl_desc_assoc, biprod.inr_desc_assoc, Preadditive.add_comp,
    Preadditive.neg_comp]
lemma s_p244_tripleBoundary_third :
    (biprod.inr ≫ biprod.inr ≫ tripleToRelations ringSheaf first second third) ≫
        (kernel.ι (tripleG ringSheaf first second third) ≫ morphism) =
      freeOpenMap ringSheaf (homOfLE inf_le_left) ≫
          (biprod.inl ≫ biprod.inr ≫ morphism) -
        freeOpenMap ringSheaf (homOfLE inf_le_right) ≫
          (biprod.inr ≫ biprod.inr ≫ morphism) := by
  simp only [tripleToRelations, Category.assoc, kernel.lift_ι_assoc, tripleD,
    biprod.inr_desc_assoc, Preadditive.sub_comp]
end
variable {K : Type} [Field K] {X : Scheme.{0}}
local instance planeBoundariesLinear : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) := sheafLinear X
local instance planeBoundariesFreeHomGroup (target : X.Modules) (chart : X.Opens) :
    AddCommGroup (freeOpen X.ringCatSheaf chart ⟶ target) :=
  Preadditive.homGroup (C := SheafOfModules X.ringCatSheaf) _ _
local instance {K : Type} [Field K] {X : Scheme.{0}} (k : K →+* Γ(X,⊤)) (A B : X.Modules) : Module K (BaseHom k A B) := Module.compHom (A ⟶ B) k
variable (k : K →+* Γ(X,⊤)) {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X)
lemma relation_boundary_A (g : planeVertices s ⟶ L.sheaf) :
    ((relationCycles k s L (planeRelIota s ≫ g)).val.1 : _) =
      homChart k L.sheaf (planeTriple_le s 0) (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ g) -
      homChart k L.sheaf (planeTriple_le s 1) (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ g) := by
  change homChart k L.sheaf _ ((biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ (planeRelIota s ≫ g)) = _
  have composite := s_p244_tripleBoundary_first X.ringCatSheaf
    (SectionOpens.isoOpen (s 0)) (SectionOpens.isoOpen (s 1))
    (SectionOpens.isoOpen (s 2)) g
  exact (congrArg (homChart k L.sheaf _) composite).trans
    ((map_sub (homChart k L.sheaf _) _ _).trans
      (congrArg₂ (· - ·) (homChart_natural k L.sheaf _ _ _)
        (homChart_natural k L.sheaf _ _ _)))
lemma relation_boundary_B (g : planeVertices s ⟶ L.sheaf) :
    ((relationCycles k s L (planeRelIota s ≫ g)).val.2.1 : _) =
      -homChart k L.sheaf (planeTriple_le s 0) (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ g) +
      homChart k L.sheaf (planeTriple_le s 2) (biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ g) := by
  change homChart k L.sheaf _ ((biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ (planeRelIota s ≫ g)) = _
  have composite := s_p244_tripleBoundary_second X.ringCatSheaf
    (SectionOpens.isoOpen (s 0)) (SectionOpens.isoOpen (s 1))
    (SectionOpens.isoOpen (s 2)) g
  refine (congrArg (homChart k L.sheaf _) composite).trans ?_
  refine (map_add (homChart k L.sheaf _) _ _).trans ?_
  refine (congrArg₂ (· + ·) (map_neg (homChart k L.sheaf _) _) rfl).trans ?_
  exact congrArg₂ (· + ·) (congrArg Neg.neg (homChart_natural k L.sheaf _ _ _))
    (homChart_natural k L.sheaf _ _ _)
lemma relation_boundary_C (g : planeVertices s ⟶ L.sheaf) :
    ((relationCycles k s L (planeRelIota s ≫ g)).val.2.2 : _) =
      homChart k L.sheaf (planeTriple_le s 1) (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ g) -
      homChart k L.sheaf (planeTriple_le s 2) (biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ g) := by
  change homChart k L.sheaf _ ((biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫ (planeRelIota s ≫ g)) = _
  have composite := s_p244_tripleBoundary_third X.ringCatSheaf
    (SectionOpens.isoOpen (s 0)) (SectionOpens.isoOpen (s 1))
    (SectionOpens.isoOpen (s 2)) g
  exact (congrArg (homChart k L.sheaf _) composite).trans
    ((map_sub (homChart k L.sheaf _) _ _).trans
      (congrArg₂ (· - ·) (homChart_natural k L.sheaf _ _ _)
        (homChart_natural k L.sheaf _ _ _)))
public abbrev relationBoundaries := (basePrecomp k L.sheaf (planeRelIota s)).range
lemma planeCycles_ext {x y : cycles (planePair k s L 0 1) (planePair k s L 0 2) (planePair k s L 1 2)}
    (ha : x.val.1.val = y.val.1.val) (hb : x.val.2.1.val = y.val.2.1.val)
    (hc : x.val.2.2.val = y.val.2.2.val) : x = y :=
  Subtype.ext (Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hc)))
lemma s_p244_homChart_desc_first (target : X.Modules) {first second third chart : X.Opens}
    (containment : chart ≤ first)
    (firstMap : BaseHom k (freeOpen X.ringCatSheaf first) target)
    (secondMap : BaseHom k (freeOpen X.ringCatSheaf second) target)
    (thirdMap : BaseHom k (freeOpen X.ringCatSheaf third) target) :
    homChart k target containment
      (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫
        biprod.desc (C := SheafOfModules X.ringCatSheaf) firstMap
          (biprod.desc (C := SheafOfModules X.ringCatSheaf) secondMap thirdMap)) =
      homChart k target containment firstMap :=
  congrArg (homChart k target containment) (biprod.inl_desc (C := SheafOfModules X.ringCatSheaf) _ _)
lemma s_p244_homChart_desc_second (target : X.Modules) {first second third chart : X.Opens}
    (containment : chart ≤ second)
    (firstMap : BaseHom k (freeOpen X.ringCatSheaf first) target)
    (secondMap : BaseHom k (freeOpen X.ringCatSheaf second) target)
    (thirdMap : BaseHom k (freeOpen X.ringCatSheaf third) target) :
    homChart k target containment
      (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫
        biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫
        biprod.desc (C := SheafOfModules X.ringCatSheaf) firstMap
          (biprod.desc (C := SheafOfModules X.ringCatSheaf) secondMap thirdMap)) =
      homChart k target containment secondMap :=
  congrArg (homChart k target containment)
    ((congrArg (biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ ·) (biprod.inr_desc (C := SheafOfModules X.ringCatSheaf) _ _)).trans (biprod.inl_desc (C := SheafOfModules X.ringCatSheaf) _ _))
lemma s_p244_homChart_desc_third (target : X.Modules) {first second third chart : X.Opens}
    (containment : chart ≤ third)
    (firstMap : BaseHom k (freeOpen X.ringCatSheaf first) target)
    (secondMap : BaseHom k (freeOpen X.ringCatSheaf second) target)
    (thirdMap : BaseHom k (freeOpen X.ringCatSheaf third) target) :
    homChart k target containment
      (biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫
        biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫
        biprod.desc (C := SheafOfModules X.ringCatSheaf) firstMap
          (biprod.desc (C := SheafOfModules X.ringCatSheaf) secondMap thirdMap)) =
      homChart k target containment thirdMap :=
  congrArg (homChart k target containment)
    ((congrArg (biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ ·) (biprod.inr_desc (C := SheafOfModules X.ringCatSheaf) _ _)).trans (biprod.inr_desc (C := SheafOfModules X.ringCatSheaf) _ _))
lemma relationCycles_edge0_A (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 0 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 0))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 0) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) f (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 0))).val.1.val = x.val := by
  refine (relation_boundary_A k s L _).trans ?_
  refine (congrArg₂ (· - ·)
    (s_p244_homChart_desc_first k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 0) f 0 0)
    (s_p244_homChart_desc_second k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 1) f 0 0)).trans ?_
  simp only [map_zero, sub_zero]
  exact hf
lemma relationCycles_edge0_B (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 0 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 0))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 0) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) f (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 0))).val.2.1.val = -x.val := by
  refine (relation_boundary_B k s L _).trans ?_
  refine (congrArg₂ (· + ·) (congrArg Neg.neg
    (s_p244_homChart_desc_first k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 0) f 0 0))
    (s_p244_homChart_desc_third k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 2) f 0 0)).trans ?_
  simp only [map_zero, add_zero]
  exact congrArg Neg.neg hf
lemma relationCycles_edge0_C (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 0 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 0))) L.sheaf)
    (_hf : homChart k L.sheaf (planeTriple_le s 0) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) f (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 0))).val.2.2.val = 0 := by
  refine (relation_boundary_C k s L _).trans ?_
  refine (congrArg₂ (· - ·)
    (s_p244_homChart_desc_second k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 1) f 0 0)
    (s_p244_homChart_desc_third k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 2) f 0 0)).trans ?_
  simp only [map_zero, sub_zero]
lemma relationCycles_edge0 (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 0 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 0))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 0) f = x.val) :
    relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) f (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 0)) = edgeAB _ _ _ x :=
  planeCycles_ext k s L (relationCycles_edge0_A k s L x f hf)
    (relationCycles_edge0_B k s L x f hf) (relationCycles_edge0_C k s L x f hf)
lemma relationCycles_edge1_A (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 1))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 1) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) (-f) 0))).val.1.val = x.val := by
  refine (relation_boundary_A k s L _).trans ?_
  refine (congrArg₂ (· - ·)
    (s_p244_homChart_desc_first k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 0) 0 (-f) 0)
    (s_p244_homChart_desc_second k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 1) 0 (-f) 0)).trans ?_
  simp only [map_zero, map_neg, zero_sub, neg_neg]
  exact hf
lemma relationCycles_edge1_B (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 1))) L.sheaf)
    (_hf : homChart k L.sheaf (planeTriple_le s 1) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) (-f) 0))).val.2.1.val = 0 := by
  refine (relation_boundary_B k s L _).trans ?_
  refine (congrArg₂ (· + ·) (congrArg Neg.neg
    (s_p244_homChart_desc_first k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 0) 0 (-f) 0))
    (s_p244_homChart_desc_third k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 2) 0 (-f) 0)).trans ?_
  simp only [map_zero, neg_zero, add_zero]
lemma relationCycles_edge1_C (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 1))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 1) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) (-f) 0))).val.2.2.val = -x.val := by
  refine (relation_boundary_C k s L _).trans ?_
  refine (congrArg₂ (· - ·)
    (s_p244_homChart_desc_second k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 1) 0 (-f) 0)
    (s_p244_homChart_desc_third k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 2) 0 (-f) 0)).trans ?_
  simp only [map_zero, map_neg, sub_zero]
  exact congrArg Neg.neg hf
lemma relationCycles_edge1 (x : ↥(planePair k s L 0 1 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 1))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 1) f = x.val) :
    relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) (-f) 0)) = edgeAC _ _ _ x :=
  planeCycles_ext k s L (relationCycles_edge1_A k s L x f hf)
    (relationCycles_edge1_B k s L x f hf) (relationCycles_edge1_C k s L x f hf)
lemma relationCycles_edge2_A (x : ↥(planePair k s L 0 2 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 2))) L.sheaf)
    (_hf : homChart k L.sheaf (planeTriple_le s 2) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f))).val.1.val = 0 := by
  refine (relation_boundary_A k s L _).trans ?_
  refine (congrArg₂ (· - ·)
    (s_p244_homChart_desc_first k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 0) 0 0 f)
    (s_p244_homChart_desc_second k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 1) 0 0 f)).trans ?_
  simp only [map_zero, sub_zero]
lemma relationCycles_edge2_B (x : ↥(planePair k s L 0 2 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 2))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 2) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f))).val.2.1.val = x.val := by
  refine (relation_boundary_B k s L _).trans ?_
  refine (congrArg₂ (· + ·) (congrArg Neg.neg
    (s_p244_homChart_desc_first k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 0) 0 0 f))
    (s_p244_homChart_desc_third k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 2) 0 0 f)).trans ?_
  simp only [map_zero, neg_zero, zero_add]
  exact hf
lemma relationCycles_edge2_C (x : ↥(planePair k s L 0 2 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 2))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 2) f = x.val) :
    (relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f))).val.2.2.val = -x.val := by
  refine (relation_boundary_C k s L _).trans ?_
  refine (congrArg₂ (· - ·)
    (s_p244_homChart_desc_second k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 1) 0 0 f)
    (s_p244_homChart_desc_third k L.sheaf (first := SectionOpens.isoOpen (s 0)) (second := SectionOpens.isoOpen (s 1)) (third := SectionOpens.isoOpen (s 2))
      (planeTriple_le s 2) 0 0 f)).trans ?_
  simp only [map_zero, zero_sub]
  exact congrArg Neg.neg hf
lemma relationCycles_edge2 (x : ↥(planePair k s L 0 2 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 2))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 2) f = x.val) :
    relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f)) = edgeBC _ _ _ x :=
  planeCycles_ext k s L (relationCycles_edge2_A k s L x f hf)
    (relationCycles_edge2_B k s L x f hf) (relationCycles_edge2_C k s L x f hf)
lemma plane_boundaries_lift :
    vertexBoundaries (planePair k s L 0 1) (planePair k s L 0 2) (planePair k s L 1 2)
      (planeVertex k s L) ≤ (relationBoundaries k s L).map (relationCycles k s L) := by
  unfold vertexBoundaries boundaries
  apply sup_le
  · apply sup_le
    · rintro _ ⟨x,hx,rfl⟩
      change x.val ∈ planeVertex k s L 0 at hx
      rw [planeVertex,← homChart_range] at hx
      obtain ⟨f,hf⟩ := hx
      exact ⟨_,⟨biprod.desc (C := SheafOfModules X.ringCatSheaf) f (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 0),rfl⟩,relationCycles_edge0 k s L x f hf⟩
    · rintro _ ⟨x,hx,rfl⟩
      change x.val ∈ planeVertex k s L 1 at hx
      rw [planeVertex,← homChart_range] at hx
      obtain ⟨f,hf⟩ := hx
      exact ⟨_,⟨biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) (-f) 0),rfl⟩,relationCycles_edge1 k s L x f hf⟩
  · rintro _ ⟨x,hx,rfl⟩
    change x.val ∈ planeVertex k s L 2 at hx
    rw [planeVertex,← homChart_range] at hx
    obtain ⟨f,hf⟩ := hx
    exact ⟨_,⟨biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f),rfl⟩,relationCycles_edge2 k s L x f hf⟩
end
end MaximalSeshadri.Geometry.BaseSections
end
end
section -- MOD 245: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceH1Finite
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames BaseSections ModuleFlasque ModuleMayerVietoris
open MaximalSeshadri.PlaneCech
variable {K : Type} [Field K] {X : Scheme.{0}}
local instance : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) := sheafLinear X
local instance : HasExt.{1} (SheafOfModules X.ringCatSheaf) := schemeHasExt
local instance {K : Type} [Field K] {X : Scheme.{0}} (k : K →+* Γ(X,⊤)) (A B : X.Modules) : Module K (BaseHom k A B) := Module.compHom (A ⟶ B) k
lemma finite_plane_relation_quotient [IsIntegral X] (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] [Nonempty (planeTriple s)] (L : LineBundle X) :
    Module.Finite K (BaseHom k (planeRelations s) L.sheaf ⧸ relationBoundaries k s L) := by
  let Q := vertexBoundaries (planePair k s L 0 1) (planePair k s L 0 2) (planePair k s L 1 2)
    (planeVertex k s L)
  let : Module.Finite K
      (cycles (planePair k s L 0 1) (planePair k s L 0 2) (planePair k s L 1 2) ⧸ Q) :=
    finite_plane_H1 k s hs L
  apply finite_quotient_of_kernel_le (Q.mkQ.comp (relationCycles k s L))
  intro x hx
  have hx' : relationCycles k s L x ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hx
  obtain ⟨y,hy,he⟩ := plane_boundaries_lift k s L hx'
  have hxy : y = x := relationCycles_injective k s L he
  rwa [hxy] at hy
public def planeBaseCohomologyOneMap [IsNoetherian X] (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (h : ∀ i, IsAffineOpen (SectionOpens.isoOpen (s i))) (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 1) k
    (BaseHom k (planeRelations s) L.sheaf ⧸ relationBoundaries k s L) →ₗ[K]
      cohomology L.sheaf 1 := by
  letI : Algebra K Γ(X,⊤) := k.toAlgebra
  letI := Module.compHom (cohomology L.sheaf 1) k
  letI : IsScalarTower K Γ(X,⊤) (cohomology L.sheaf 1) := .of_algebraMap_smul (fun _ _ => rfl)
  letI : Module K (planeRelations s ⟶ L.sheaf) := Module.compHom (planeRelations s ⟶ L.sheaf) k
  letI : IsScalarTower K Γ(X,⊤) (planeRelations s ⟶ L.sheaf) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  have hc : (SectionOpens.isoOpen (s 0) ⊔ SectionOpens.isoOpen (s 1)) ⊔
      SectionOpens.isoOpen (s 2) = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hs ▸ hx)
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  let F := (tripleTopHomCohomologyOne L.sheaf (SectionOpens.isoOpen (s 0))
    (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2)) (h 0) (h 1) (h 2) hc).restrictScalars K
  refine (relationBoundaries k s L).liftQ F ?_
  intro x hx
  exact tripleTopHomCohomologyOne_zero L.sheaf _ _ _ (h 0) (h 1) (h 2) hc x hx
lemma planeBaseCohomologyOneMap_surjective [IsNoetherian X] (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (h : ∀ i, IsAffineOpen (SectionOpens.isoOpen (s i))) (L : LineBundle X) :
    Function.Surjective (planeBaseCohomologyOneMap k s hs h L) := by
  intro y
  have hc : (SectionOpens.isoOpen (s 0) ⊔ SectionOpens.isoOpen (s 1)) ⊔
      SectionOpens.isoOpen (s 2) = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hs ▸ hx)
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  obtain ⟨x,hx⟩ := tripleTopHomCohomologyOne_surjective L.sheaf
    (SectionOpens.isoOpen (s 0)) (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2))
      (h 0) (h 1) (h 2) hc y
  exact ⟨(relationBoundaries k s L).mkQ x,hx⟩
theorem finite_projection_H1_finite [IsIntegral X] [IsNoetherian X]
    (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] [Nonempty (planeTriple s)] (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 1) k
    Module.Finite K (cohomology L.sheaf 1) := by
  let := Module.compHom (cohomology L.sheaf 1) k
  let : Module.Finite K
      (BaseHom k (planeRelations s) L.sheaf ⧸ relationBoundaries k s L) :=
    finite_plane_relation_quotient k s hs L
  exact Module.Finite.of_surjective (planeBaseCohomologyOneMap k s hs
    (fun i => (finite_sectionsMorphism_chart k s hs i).1) L)
    (planeBaseCohomologyOneMap_surjective k s hs
      (fun i => (finite_sectionsMorphism_chart k s hs i).1) L)
theorem Surface.H1_finite (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) :
    letI := Module.compHom (cohomology L.sheaf 1) (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology L.sheaf 1) := by
  obtain ⟨n,hn,σ,hσ,t,ht,hclosed⟩ := S.ample_embedding A hA
  let x : S.scheme := Classical.choice inferInstance
  obtain ⟨s,hs,hf,hx⟩ := @surface_finite_projection_through ℂ σ _ _ hσ S.scheme _ _
    S.structureMap _ _ (A.pow n) t ht hclosed x
  let : IsFinite (sectionsMorphism (baseScalars S.structureMap) s hs) := hf
  let : Nonempty (planeTriple s) := ⟨⟨x,⟨⟨hx 1,hx 0⟩,⟨hx 2,hx 0⟩⟩⟩⟩
  exact finite_projection_H1_finite (baseScalars S.structureMap) s hs L
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 246: OAI.AlgebraicGeometry.Seshadri.Geometry.SurfaceProjection
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Infinite K] [Fintype σ] {X : Scheme}
theorem surface_finite_projection [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] [SmoothOfRelativeDimension 2 p]
    (L : LineBundle X) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)] :
    ∃ t : Fin 3 → (O X ⟶ L.sheaf), ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
      IsFinite (sectionsMorphism
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  obtain ⟨v,hv⟩ := surface_three_sections p L s hs
  let t : Fin 3 → (O X ⟶ L.sheaf) := fun i => sectionCombination k s (v i)
  have ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤ := hv
  refine ⟨t,ht,?_⟩
  let f := sectionsMorphism k t ht
  let : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k)) := by
    dsimp only [k]
    rw [toSpec_scalarMap]
    infer_instance
  let : IsProper f := sectionsMorphism_proper k t ht
  let : IsAffineHom f := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro y
    have hy : y ∈ ⨆ i : Fin 3, Proj.basicOpen (PolyGrade K (Fin 3)) (MvPolynomial.X i) := by
      rw [projective_coordinate_cover]
      trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    refine ⟨Proj.basicOpen (PolyGrade K (Fin 3)) (MvPolynomial.X i),hi,
      Proj.isAffineOpen_basicOpen _ _ (poly_X_mem i) (by decide),?_⟩
    rw [show f = sectionsMorphism k t ht from rfl, sectionsMorphism_preimage]
    dsimp only [t]
    rw [← sectionsMorphism_hyperplane _ s hs]
    exact (Proj.isAffineOpen_basicOpen (PolyGrade K σ) _
      (linearEquation_homogeneous (v i)) (by decide)).preimage _
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
theorem Surface.exists_finite_projection (S : Surface) (A : LineBundle S.scheme)
    (hA : A.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin 3 → (O S.scheme ⟶ (A.pow n).sheaf),
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsFinite (sectionsMorphism (baseScalars S.structureMap) t ht) := by
  obtain ⟨n,hn,σ,hσ,s,hs,hclosed⟩ := S.ample_embedding A hA
  obtain ⟨t,ht,hf⟩ := @surface_finite_projection ℂ σ _ _ hσ S.scheme _ _
    S.structureMap _ _ (A.pow n) s hs hclosed
  exact ⟨n,hn,t,ht,hf⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 247: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceH2Finite
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}}
theorem finite_projection_H2_finite [X.IsSeparated] [IsNoetherian X]
    (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 2) k
    Module.Finite K (cohomology L.sheaf 2) := by
  let := Module.compHom (cohomology L.sheaf 2) k
  let U := SectionOpens.isoOpen (s 1)
  let V := SectionOpens.isoOpen (s 2)
  let W := SectionOpens.isoOpen (s 0)
  have hU : IsAffineOpen U := (finite_sectionsMorphism_chart k s hs 1).1
  have hV : IsAffineOpen V := (finite_sectionsMorphism_chart k s hs 2).1
  have hW : IsAffineOpen W := (finite_sectionsMorphism_chart k s hs 0).1
  have hc : (U ⊔ V) ⊔ W = ⊤ := by
    apply top_unique
    intro x hx
    have hx' : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := hs ▸ hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx'
    fin_cases i
    · exact Or.inr hi
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
  let : Module.Finite K (Sections k L.sheaf (planeTriple s) ⧸
      tripleBaseImage k L.sheaf U V W) := finite_plane_cokernel k s hs L
  exact Module.Finite.of_surjective (tripleBaseCohomologyTwo k L.sheaf U V W hc)
    (tripleBaseCohomologyTwo_surjective k L.sheaf U V W hU hV hW
      (hU.inf hV) (hU.inf hW) (hV.inf hW) hc)
theorem Surface.H2_finite (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) :
    letI := Module.compHom (cohomology L.sheaf 2) (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology L.sheaf 2) := by
  let : S.scheme.IsSeparated := by
    constructor
    have separatedComposite : IsSeparated
        (S.structureMap ≫ Limits.terminal.from (Spec (CommRingCat.of ℂ))) := inferInstance
    simpa using separatedComposite
  obtain ⟨n,hn,s,hs,hf⟩ := S.exists_finite_projection A hA
  let : IsFinite (sectionsMorphism (baseScalars S.structureMap) s hs) := hf
  exact finite_projection_H2_finite (baseScalars S.structureMap) s hs L
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 248: OAI.AlgebraicGeometry.Seshadri.Sheaves.ClosedPushforwardExact
section
namespace MaximalSeshadri.ClosedPushforward
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
lemma sections_empty (M : X.Modules) (U : X.Opens) (hU : U = ⊥) :
    Subsingleton (M.val.obj (op U)) := by
  exact AddCommGrpCat.subsingleton_of_isZero
    (TopCat.Sheaf.isTerminalOfEqEmpty ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).obj M) hU).isZero
lemma map_epi (f : X ⟶ Y) [IsClosedImmersion f] {M N : X.Modules}
    (φ : M ⟶ N) [Epi φ] : Epi ((Scheme.Modules.pushforward f).map φ) := by
  let FX := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  let FY := SheafOfModules.toSheaf.{0} Y.ringCatSheaf
  let S := ShortComplex.mk _ _ (kernel.condition φ)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel φ }
  have hEpi : Epi (FX.map φ) := (ModuleSheafExact.shortExact_map X.ringCatSheaf hS).epi_g
  have hφ : TopCat.Presheaf.IsLocallySurjective (FX.map φ).hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr hEpi
  have hloc : TopCat.Presheaf.IsLocallySurjective
      (FY.map ((Scheme.Modules.pushforward f).map φ)).hom := by
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U t y hy
    by_cases him : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := him
      obtain ⟨W,hWU,⟨s,hs⟩,hxW⟩ :=
        (TopCat.Presheaf.isLocallySurjective_iff _).mp hφ (f ⁻¹ᵁ U) t x hy
      obtain ⟨V',hV',hpre⟩ := f.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp W.isOpen
      let V : Y.Opens := ⟨V', hV'⟩ ⊓ U
      have hV : f ⁻¹ᵁ V = W := by
        ext z
        change (f z ∈ V' ∧ f z ∈ U) ↔ z ∈ W
        have hh : f z ∈ V' ↔ z ∈ W := Set.ext_iff.mp hpre z
        exact ⟨fun h => hh.mp h.1, fun h => ⟨hh.mpr h,hWU h⟩⟩
      refine ⟨V,inf_le_right,?_,?_,⟩
      · change ∃ s, (φ.val.app (op (f ⁻¹ᵁ V))) s =
          N.val.map ((Opens.map f.base).map (homOfLE inf_le_right)).op t
        subst W
        exact ⟨s,hs⟩
      · exact ⟨(Set.ext_iff.mp hpre x).mpr hxW,hy⟩
    · let V : Y.Opens := U ⊓ ⟨(Set.range f)ᶜ, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
      have hV : f ⁻¹ᵁ V = ⊥ := by
        ext x
        change (f x ∈ U ∧ f x ∉ Set.range f) ↔ False
        simp
      refine ⟨V,inf_le_left,⟨0,?_⟩,⟨hy,him⟩⟩
      exact @Subsingleton.elim (N.val.obj (op (f ⁻¹ᵁ V))) (sections_empty N _ hV) _ _
  let : Epi (FY.map ((Scheme.Modules.pushforward f).map φ)) :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp hloc
  exact FY.epi_of_epi_map inferInstance
public instance preservesEpis (f : X ⟶ Y) [IsClosedImmersion f] :
    (Scheme.Modules.pushforward f).PreservesEpimorphisms where
  preserves φ _ := map_epi f φ
public instance preservesHomology (f : X ⟶ Y) [IsClosedImmersion f] :
    (Scheme.Modules.pushforward f).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _
public instance preservesFiniteColimits (f : X ⟶ Y) [IsClosedImmersion f] :
    PreservesFiniteColimits (Scheme.Modules.pushforward f) :=
  Functor.preservesFiniteColimits_of_preservesHomology _
end
end MaximalSeshadri.ClosedPushforward
end
end
section -- MOD 249: OAI.AlgebraicGeometry.Seshadri.Cohomology.ClosedPushforwardCohomology
section
namespace MaximalSeshadri.ClosedPushforward
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.FlasqueCohomology MaximalSeshadri.Frames
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f]
local instance : HasExt.{1} X.Modules := schemeHasExt
local instance : HasExt.{1} Y.Modules := schemeHasExt
local instance : EnoughInjectives X.Modules := ModuleGrothendieck.enoughInjectives X.ringCatSheaf
public def cohomologyMap (M : X.Modules) (n : ℕ) :
    Ext.{1} (O X) M n →+ Ext.{1} (O Y) ((Scheme.Modules.pushforward f).obj M) n :=
  ((Ext.mk₀ (IdealModule.structureMap f)).precomp _ (zero_add n)).comp
    ((Scheme.Modules.pushforward f).mapExtAddHom (O X) M n)
omit [IsClosedImmersion f] in
lemma globalHom_push (M : X.Modules) (g : O X ⟶ M) :
    globalHomEquiv Y.ringCatSheaf ((Scheme.Modules.pushforward f).obj M)
      (IdealModule.structureMap f ≫ (Scheme.Modules.pushforward f).map g) =
    globalHomEquiv X.ringCatSheaf M g := by
  change (g.val.app (op ⊤)) ((f.app ⊤) 1) = (g.val.app (op ⊤)) (1 : Γ(X,⊤))
  rw [map_one]
  rfl
lemma cohomologyMap_zero_bijective (M : X.Modules) :
    Function.Bijective (cohomologyMap f M 0) := by
  have hhom : Function.Bijective (fun g : O X ⟶ M =>
      IdealModule.structureMap f ≫ (Scheme.Modules.pushforward f).map g) := by
    constructor
    · intro a b h
      apply (globalHomEquiv X.ringCatSheaf M).injective
      exact (globalHom_push f M a).symm.trans
        ((congrArg (globalHomEquiv Y.ringCatSheaf _) h).trans (globalHom_push f M b))
    · intro b
      obtain ⟨a,ha⟩ := (globalHomEquiv X.ringCatSheaf M).surjective
        (globalHomEquiv Y.ringCatSheaf ((Scheme.Modules.pushforward f).obj M) b)
      refine ⟨a,?_⟩
      apply (globalHomEquiv Y.ringCatSheaf _).injective
      exact (globalHom_push f M a).trans ha
  have he : (cohomologyMap f M 0) ∘ Ext.mk₀ = Ext.mk₀ ∘
      (fun g : O X ⟶ M => IdealModule.structureMap f ≫ (Scheme.Modules.pushforward f).map g) := by
    funext g
    change (Ext.mk₀ (IdealModule.structureMap f)).comp
      ((Ext.mk₀ g).mapExactFunctor (Scheme.Modules.pushforward f)) (zero_add 0) = _
    rw [Ext.mapExactFunctor_mk₀]
    exact Ext.mk₀_comp_mk₀ (IdealModule.structureMap f) ((Scheme.Modules.pushforward f).map g)
  exact (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).mp (by
    rw [he]
    exact (Ext.mk₀_bijective _ _).comp hhom)
omit [IsClosedImmersion f] in
lemma pushforward_flasque (M : X.Modules)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).obj M)] :
    TopCat.Sheaf.IsFlasque
      ((SheafOfModules.toSheaf.{0} Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M)) := by
  exact TopCat.Sheaf.IsFlasque.pushforward_isFlasque
    ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).obj M) f.base
lemma cohomologyMap_comp {M N : X.Modules} {n m k : ℕ}
    (a : Ext (O X) M n) (b : Ext M N m) (h : n+m=k) :
    cohomologyMap f N k (a.comp b h) =
      (cohomologyMap f M n a).comp
        (b.mapExactFunctor (Scheme.Modules.pushforward f)) h := by
  change (Ext.mk₀ (IdealModule.structureMap f)).comp
    ((a.comp b h).mapExactFunctor _) (zero_add _) = _
  rw [Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add _) h (by omega)).symm
theorem cohomologyMap_bijective (M : X.Modules) (n : ℕ) :
    Function.Bijective (cohomologyMap f M n) := by
  induction n generalizing M with
  | zero => exact cohomologyMap_zero_bijective f M
  | succ n ih =>
    let I : InjectivePresentation M := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    let F := Scheme.Modules.pushforward f
    let : Injective S.X₂ := I.injective
    let : TopCat.Sheaf.IsFlasque
        ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).obj S.X₂) :=
      @ModuleFlasque.injective_isFlasque _ X.ringCatSheaf S.X₂ I.injective
    let hfl : TopCat.Sheaf.IsFlasque
        ((SheafOfModules.toSheaf.{0} Y.ringCatSheaf).obj ((S.map F).X₂)) :=
      pushforward_flasque f S.X₂
    refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (cohomologyMap f S.X₂ n) (cohomologyMap f S.X₃ n) (cohomologyMap f S.X₁ (n+1))
      ?_ ?_
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (O X) hS n (n+1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (O Y) (hS.map F) n (n+1) rfl))
      (ih _).surjective (ih _) ?_ ?_
    · ext a
      change (cohomologyMap f S.X₂ n a).comp (Ext.mk₀ (F.map S.g)) (add_zero n) =
        cohomologyMap f S.X₃ n (a.comp (Ext.mk₀ S.g) (add_zero n))
      rw [cohomologyMap_comp, Ext.mapExactFunctor_mk₀]
    · ext a
      change (cohomologyMap f S.X₃ n a).comp (hS.map F).extClass rfl =
        cohomologyMap f S.X₁ (n+1) (a.comp hS.extClass rfl)
      rw [cohomologyMap_comp, Ext.mapExactFunctor_extClass]; rfl
    · intro a
      exact Ext.covariant_sequence_exact₁ _ hS a (Ext.eq_zero_of_injective _) rfl
    · intro a
      exact Ext.covariant_sequence_exact₁ _ (hS.map F) a
        (@flasque_ext_zero.{0} (Y : TopCat) Y.ringCatSheaf n _ hfl _) rfl
end
end MaximalSeshadri.ClosedPushforward
end
end
section -- MOD 250: OAI.AlgebraicGeometry.Seshadri.Sheaves.ClosedPushforwardEuler
section
namespace MaximalSeshadri.ClosedPushforward
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.FlasqueCohomology MaximalSeshadri.Frames
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local instance : HasExt.{1} X.Modules := schemeHasExt
local instance : HasExt.{1} Y.Modules := schemeHasExt
lemma scalar_naturality (p : Y ⟶ Spec (CommRingCat.of ℂ)) (U : Y.Opens) (r : ℂ) :
    restrictScalar X (f ⁻¹ᵁ U) (baseScalars (f ≫ p) r) =
      f.app U (restrictScalar Y U (baseScalars p r)) := by
  rw [baseScalars_comp_actual]
  change X.presheaf.map (homOfLE le_top).op (f.appTop (baseScalars p r)) = _
  exact (CategoryTheory.congr_fun (f.naturality (homOfLE le_top).op) (baseScalars p r)).symm
theorem complexLinearPushforward (p : Y ⟶ Spec (CommRingCat.of ℂ)) :
    letI := sheafComplexLinear (f ≫ p)
    letI := sheafComplexLinear p
    (Scheme.Modules.pushforward f).Linear ℂ := by
  let := sheafComplexLinear (f ≫ p)
  let := sheafComplexLinear p
  constructor
  intro M N g r
  ext U m
  change Γ(M, f ⁻¹ᵁ U) at m
  change restrictScalar X (f ⁻¹ᵁ U) (baseScalars (f ≫ p) r) • g.app (f ⁻¹ᵁ U) m =
    f.app U (restrictScalar Y U (baseScalars p r)) • g.app (f ⁻¹ᵁ U) m
  rw [scalar_naturality]
variable [IsClosedImmersion f]
lemma cohomologyMap_base_smul (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ)
    (r : ℂ) (x : Ext.{1} (O X) M n) :
    cohomologyMap f M n ((baseScalars (f ≫ p) r) • x) =
      (baseScalars p r) • cohomologyMap f M n x := by
  rw [Ext.smul_eq_comp_mk₀, cohomologyMap_comp, Ext.smul_eq_comp_mk₀,
    Ext.mapExactFunctor_mk₀]
  congr 2
  ext U m
  change Γ(M, f ⁻¹ᵁ U) at m
  change restrictScalar X (f ⁻¹ᵁ U) (baseScalars (f ≫ p) r) • m =
    f.app U (restrictScalar Y U (baseScalars p r)) • m
  rw [scalar_naturality]
public def cohomologyLinearMap (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    letI := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
    cohomology M n →ₗ[ℂ] cohomology ((Scheme.Modules.pushforward f).obj M) n := by
  letI := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
  letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
  exact { toFun := cohomologyMap f M n
          map_add' := (cohomologyMap f M n).map_add
          map_smul' := by
            intro r x
            exact cohomologyMap_base_smul f p M n r x }
lemma cohomologyLinearMap_eq (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    ⇑(cohomologyLinearMap f p M n) = cohomologyMap f M n := rfl
public def cohomologyEquiv (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    letI := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
    cohomology M n ≃ₗ[ℂ] cohomology ((Scheme.Modules.pushforward f).obj M) n := by
  exact LinearEquiv.ofBijective (cohomologyLinearMap f p M n)
    (by rw [cohomologyLinearMap_eq]; exact cohomologyMap_bijective f M n)
theorem euler_pushforward (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d : ℕ) :
    eulerCharacteristic p d ((Scheme.Modules.pushforward f).obj M) =
      eulerCharacteristic (f ≫ p) d M := by
  apply Finset.sum_congr rfl
  intro n hn
  congr 2
  let := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
  exact (cohomologyEquiv f p M n).finrank_eq.symm
end
end MaximalSeshadri.ClosedPushforward
end
end
section -- MOD 251: OAI.AlgebraicGeometry.Seshadri.Intersection.SurfaceEuler
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem Surface.cohomology_finite (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) (n : ℕ) :
    letI := Module.compHom (cohomology L.sheaf n) (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology L.sheaf n) := by
  cases n with
  | zero => exact S.H0_finite A hA L
  | succ n => cases n with
    | zero => exact S.H1_finite A hA L
    | succ n => cases n with
      | zero => exact S.H2_finite A hA L
      | succ n =>
        let := Module.compHom (cohomology L.sheaf (n+3)) (baseScalars S.structureMap)
        let : Subsingleton (cohomology L.sheaf (n+3)) := ⟨fun x y =>
          (S.lineBundle_cohomology_zero_above_two A hA L n x).trans
            (S.lineBundle_cohomology_zero_above_two A hA L n y).symm⟩
        infer_instance
theorem IntegralCurve.cohomology_zero_above_one (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle C.scheme)
    (n : ℕ) (x : cohomology L.sheaf (n+2)) : x = 0 := by
  obtain ⟨σ,hσ,M,a,ha,hc⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := L.quasicoherent
  let : IsClosedImmersion (sectionsMorphism
    ((C.embedding ≫ S.structureMap).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a ha) := hc
  exact projective_curve_ext_zero (C.embedding ≫ S.structureMap) C.dimension a ha L.sheaf n x
lemma IntegralCurve.euler_two_eq_one (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle C.scheme) :
    eulerCharacteristic (C.embedding ≫ S.structureMap) 2 L.sheaf =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1 L.sheaf := by
  have hz : Subsingleton (cohomology L.sheaf 2) := ⟨fun x y =>
    (C.cohomology_zero_above_one S A hA L 0 x).trans
      (C.cohomology_zero_above_one S A hA L 0 y).symm⟩
  let := hz
  have hd : cohomologyDimension (C.embedding ≫ S.structureMap) L.sheaf 2 = 0 := by
    simp [cohomologyDimension,Module.finrank_zero_of_subsingleton]
  change (∑ n ∈ Finset.range (2+1), (-1 : ℤ)^n *
    (cohomologyDimension (C.embedding ≫ S.structureMap) L.sheaf n : ℤ)) = _
  rw [Finset.sum_range_succ,hd]
  simp only [Nat.cast_zero,mul_zero,add_zero]
  rfl
theorem IntegralCurve.pushforward_cohomology_finite (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle C.scheme) (n : ℕ) :
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward C.embedding).obj L.sheaf) n)
      (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology ((Scheme.Modules.pushforward C.embedding).obj L.sheaf) n) := by
  let := Module.compHom (cohomology L.sheaf n) (baseScalars (C.embedding ≫ S.structureMap))
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward C.embedding).obj L.sheaf) n)
    (baseScalars S.structureMap)
  let := C.cohomology_finite S A hA L n
  exact Module.Finite.equiv (ClosedPushforward.cohomologyEquiv C.embedding S.structureMap L.sheaf n)
lemma IntegralCurve.euler_pushforward (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle C.scheme) :
    eulerCharacteristic S.structureMap 2 ((Scheme.Modules.pushforward C.embedding).obj L.sheaf) =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1 L.sheaf := by
  rw [ClosedPushforward.euler_pushforward,C.euler_two_eq_one S A hA]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 252: OAI.AlgebraicGeometry.Seshadri.Intersection.ArbitraryCartierEuler
section
namespace MaximalSeshadri.CartierSequence
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
variable {X Y : Scheme.{0}}
lemma restriction_principal_closed (f : Y ⟶ X) [IsClosedImmersion f] (U : X.affineOpens)
    (r : Γ(U.1.toScheme,⊤))
    (hI : f.ker.ideal U = Ideal.span {U.1.topIso.hom r}) :
    (f ∣_ U.1).ker.ideal ⟨⊤,isAffineOpen_top U.1.toScheme⟩ = Ideal.span {r} := by
  ext z
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  change (f ∣_ U.1).appTop z = 0 ↔ z ∈ Ideal.span {r}
  have hz : (f ∣_ U.1).appTop z = 0 ↔ U.1.topIso.hom z ∈ f.ker.ideal U := by
    rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
    rw [← chart_topIso_naturality]
    simp only [CommRingCat.comp_apply]
    change (f ⁻¹ᵁ U.1).topIso.inv ((f.app U.1) (U.1.topIso.hom z)) = 0 ↔
      (f.app U.1) (U.1.topIso.hom z) = 0
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ U.1).topIso.inv).injective)
  rw [hz,hI,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.inv a,?_⟩
    have h := congrArg U.1.topIso.inv ha
    simpa only [map_mul,U.1.topIso.hom_inv_id_apply] using h
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.hom a,?_⟩
    simpa only [map_mul] using congrArg U.1.topIso.hom ha
theorem exact_closed {Y : Scheme.{0}} (f : Y ⟶ X) [IsClosedImmersion f]
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
        (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        f.ker.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :
    ∃ hz : φ ≫ LineClosedUnit.map f N = 0,
      (ShortComplex.mk φ (LineClosedUnit.map f N) hz).ShortExact := by
  have local_exact (U : X.affineOpens)
      (e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (hI : f.ker.ideal U = Ideal.span {U.1.topIso.hom
        (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :=
    PrincipalSequence.exact (f ∣_ U.1)
      (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
      (restriction_principal_closed f U _ hI)
  have hz : φ ≫ LineClosedUnit.map f N = 0 := by
    apply ModuleLocal.eq_zero_of_local
    intro x
    obtain ⟨U,hx,e,d,hI⟩ := heq x
    obtain ⟨hzero,hex⟩ := local_exact U e d hI
    refine ⟨U.1,hx,?_⟩
    apply (cancel_epi e.inv).mp
    apply (cancel_mono (LineClosedUnit.frame f N U.1 d).hom).mp
    rw [Functor.map_comp,comp_zero,zero_comp]
    rw [Category.assoc,Category.assoc]
    rw [← d.hom_inv_id_assoc ((Scheme.Modules.restrictFunctor U.1.ι).map
      (LineClosedUnit.map f N))]
    simp only [Category.assoc]
    rw [LineClosedUnit.framed_map]
    exact ((Category.assoc e.inv _ _).trans
      (congrArg (e.inv ≫ ·) (Category.assoc _ _ _))).symm.trans hzero
  refine ⟨hz,{ exact := ?_, epi_g := LineClosedUnit.epi _ _ }⟩
  apply ModuleLocal.exact_of_local
  intro x
  obtain ⟨U,hx,e,d,hI⟩ := heq x
  obtain ⟨hzero,hex⟩ := local_exact U e d hI
  refine ⟨U.1,hx,?_⟩
  let S := (ShortComplex.mk φ (LineClosedUnit.map f N) hz).map
    (Scheme.Modules.restrictFunctor U.1.ι)
  let T := ShortComplex.mk (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
    (IdealModule.structureMap (f ∣_ U.1)) hzero
  let ee : S ≅ T := ShortComplex.isoMk e d (LineClosedUnit.frame f N U.1 d)
    (by dsimp only [S, T]; exact e.hom_inv_id_assoc _) (by
      change d.hom ≫ IdealModule.structureMap (f ∣_ U.1) =
        (Scheme.Modules.restrictFunctor U.1.ι).map (LineClosedUnit.map f N) ≫ _
      rw [← LineClosedUnit.framed_map f N U.1 d]
      exact d.hom_inv_id_assoc _)
  exact ShortComplex.exact_of_iso ee.symm hex.exact
end
end MaximalSeshadri.CartierSequence
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem IntegralCurve.cartier_euler_difference (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (M N : LineBundle S.scheme) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (C : IntegralCurve S)
    (heq : ∀ x : S.scheme, ∃ U : S.scheme.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        C.embedding.ker.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :
    eulerCharacteristic S.structureMap 2 N.sheaf - eulerCharacteristic S.structureMap 2 M.sheaf =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1
        ((Scheme.Modules.pullback C.embedding).obj N.sheaf) := by
  let P := N.pullback C.embedding
  let : Subsingleton (cohomology M.sheaf (2+1)) := ⟨fun x y =>
    (S.lineBundle_cohomology_zero_above_two A hA M 0 x).trans
      (S.lineBundle_cohomology_zero_above_two A hA M 0 y).symm⟩
  obtain ⟨hz,hseq⟩ := CartierSequence.exact_closed C.embedding M N φ heq
  have he := eulerCharacteristic_add S.structureMap hseq 2
    (fun n _ => S.cohomology_finite A hA M n)
    (fun n _ => S.cohomology_finite A hA N n)
    (fun n _ => C.pushforward_cohomology_finite S A hA P n)
  change eulerCharacteristic S.structureMap 2 N.sheaf =
    eulerCharacteristic S.structureMap 2 M.sheaf +
      eulerCharacteristic S.structureMap 2 ((Scheme.Modules.pushforward C.embedding).obj P.sheaf) at he
  rw [C.euler_pushforward S A hA P] at he
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 253: OAI.AlgebraicGeometry.Seshadri.Configurations.RationalPoint
section
noncomputable section
section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma exists_point_finite_type {K R : Type} [Field K] [IsAlgClosed K]
    [CommRing R] [Nontrivial R] [Algebra K R] [Algebra.FiniteType K R] :
    Nonempty (R →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : m.IsMaximal := hm
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩
lemma linearEquation_ne_zero {K σ : Type} [Field K] [Fintype σ]
    (v : σ → K) (i : σ) (hi : v i ≠ 0) : linearEquation v ≠ 0 := by
  classical
  intro h
  have := congrArg (MvPolynomial.aeval (Pi.single i (1 : K))) h
  simp [linearEquation, Pi.single_apply, Finset.sum_ite_eq', hi] at this
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
end
section -- MOD 254: OAI.AlgebraicGeometry.Seshadri.Divisors.IntegralSectionIdeal
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
lemma ideal_prime_of_integral_subscheme {X : Scheme} (I : X.IdealSheafData)
    [IsIntegral I.subscheme] (U : X.affineOpens) (x : X)
    (hx : x ∈ U.1) (hI : x ∈ I.support) : (I.ideal U).IsPrime := by
  have hmem : x ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι]
    exact hI
  obtain ⟨z,hz⟩ := hmem
  let : Nonempty (I.subschemeι ⁻¹ᵁ U.1) := ⟨⟨z,by change I.subschemeι z ∈ U.1; rwa [hz]⟩⟩
  rw [← I.ker_subschemeι_app U]
  exact RingHom.ker_isPrime _
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 255: OAI.AlgebraicGeometry.Seshadri.Nodal.BranchDimension
section
noncomputable section
section
namespace MaximalSeshadri.NodalLocal
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
theorem formal_branch_dimension_eq_one {K R : Type*} [Field K] [CommRing R] [IsDomain R]
    (hd : ringKrullDim R ≤ 2) (g : R) (hg : g ≠ 0)
    [hgp : (Ideal.span {g}).IsPrime]
    (φ : R →+* PowerSeries K) (hφg : φ g = 0)
    (hbranch : ∃ a : R, PowerSeries.constantCoeff (φ a) = 0 ∧ φ a ≠ 0) :
    ringKrullDim (R ⧸ Ideal.span {g}) = 1 := by
  apply le_antisymm (principal_curve_dimension_le_one hd g hg)
  have hI : Ideal.span {g} ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hφg
  let ψ := Ideal.Quotient.lift (Ideal.span {g}) φ hI
  let m := RingHom.ker (PowerSeries.constantCoeff.comp ψ)
  have hm : m ≠ ⊥ := by
    obtain ⟨a, ha, han⟩ := hbranch
    intro he
    have ha' : Ideal.Quotient.mk (Ideal.span {g}) a ∈ m := ha
    rw [he, Ideal.mem_bot] at ha'
    have : φ a = 0 := by
      change ψ (Ideal.Quotient.mk (Ideal.span {g}) a) = 0
      rw [ha', map_zero]
    exact han this
  apply Order.one_le_krullDim_iff.mpr
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨m, RingHom.ker_isPrime _⟩, ?_⟩
  change (⊥ : Ideal (R ⧸ Ideal.span {g})) < m
  exact bot_lt_iff_ne_bot.mpr hm
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.FormalCoordinates
open scoped Topology
lemma nodal_principal_dimension_eq_one {R : Type*} [CommRing R] [Algebra ℂ R]
    [IsDomain R] (hd : ringKrullDim R ≤ 2)
    (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ)) (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hs : Function.Surjective ((Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^2)).comp
      (analyticTaylor q hq).toRingHom))
    (g : R) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2) :
    ringKrullDim (R ⧸ Ideal.span {g}) = 1 := by
  obtain ⟨U,hU,hgU⟩ := bivariateTaylor_node q hq g u hu hu0 hg
  have hw := (bivariate_branch_witnesses (analyticTaylor q hq) hs).1
  have he (a : R) : (binaryEquiv ℂ) (analyticTaylor q hq a) = bivariateTaylor q hq a := by
    rw [bivariateTaylor_eq]; rfl
  simp only [he] at hw
  apply formal_branch_dimension_eq_one hd g hg0
    ((restrictX ℂ).comp (bivariateTaylor q hq)).toRingHom _ hw
  change restrictX ℂ (bivariateTaylor q hq g) = 0
  simp [hgU, nodeEquation]
end
end MaximalSeshadri.NodalLocal
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry TopologicalSpace
lemma subscheme_dimension_ge_affine_chart {X : Scheme}
    (I : X.IdealSheafData) (U : X.affineOpens) :
    ringKrullDim (Γ(X,U.1) ⧸ I.ideal U) ≤ topologicalKrullDim I.subscheme := by
  let := I.subschemeCover.map_prop U
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (I.subschemeCover.f U).isOpenEmbedding.isInducing.topologicalKrullDim_le
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 256: OAI.AlgebraicGeometry.Seshadri.Intersection.IntegralSectionDimension
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ τ : Type} [Field K] [IsAlgClosed K] [Fintype σ] {X : Scheme}
theorem sectionIdeal_dimension_eq_one [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K τ)) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (L : LineBundle X) (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → K)
    (hv : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme] :
    topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1 := by
  apply le_antisymm (sectionIdeal_dimension_le_one g h hbase L k s hs v hv)
  let I := sectionIdeal k s hs v
  obtain ⟨z⟩ : Nonempty I.subscheme := inferInstance
  let y := I.subschemeι z
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hs.ge (show y ∈ (⊤ : X.Opens) from trivial))
  obtain ⟨C,hy,hU⟩ := exists_etale_projective_neighborhood g h hbase
    (SectionOpens.isoOpen (s i)) y hi
  let := C.nonempty
  let := C.finite
  let : Fintype C.κ := Fintype.ofFinite _
  let : Algebra K Γ(X,C.U.1) := (openScalars g C.U.1).toAlgebra
  let : Algebra (MvPolynomial C.κ K) Γ(X,C.U.1) :=
    (MvPolynomial.eval₂Hom (openScalars g C.U.1)
      (fun j => -C.φ (chartCoordinate C.coord (C.a j).1))).toAlgebra
  let : IsScalarTower K (MvPolynomial C.κ K) Γ(X,C.U.1) := by
    apply IsScalarTower.of_algebraMap_eq'
    ext k
    exact (MvPolynomial.eval₂Hom_C _ _ k).symm
  let : Algebra.Etale (MvPolynomial C.κ K) Γ(X,C.U.1) := C.etale
  let : Algebra.FiniteType K Γ(X,C.U.1) :=
    Algebra.FiniteType.trans (R := K) (S := MvPolynomial C.κ K)
      (A := Γ(X,C.U.1)) inferInstance inferInstance
  let e := sectionFrameOn (s i) C.U.1 hU
  let r := C.U.1.topIso.hom (coefficient e
    (restrictSection C.U.1.ι (sectionCombination k s v)))
  have hI : I.ideal C.U = Ideal.span {r} := sectionIdeal_on_any_frame k s hs v C.U e
  have hp : (Ideal.span {r}).IsPrime := by
    rw [← hI]
    apply ideal_prime_of_integral_subscheme I C.U y hy
    change y ∈ (I.support : Set X)
    rw [← I.range_subschemeι]
    exact ⟨z,rfl⟩
  let := hp
  obtain ⟨f⟩ := exists_point_finite_type (K := K) (R := Γ(X,C.U.1) ⧸ Ideal.span {r})
  have H := MaximalSeshadri.EtaleDimension.etale_principal_dimension_lower K Γ(X,C.U.1) C.κ
    (f.comp (Ideal.Quotient.mkₐ K (Ideal.span {r}))) r (by
      change f (Ideal.Quotient.mk _ r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton r)),map_zero])
  have hcard : Fintype.card C.κ = 2 := by rw [← Nat.card_eq_fintype_card]; exact C.card
  rw [hcard] at H
  have H' : (1 : WithBot ℕ∞) ≤ ringKrullDim (Γ(X,C.U.1) ⧸ Ideal.span {r}) := by
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa only [Nat.cast_ofNat,one_add_one_eq_two] using H
  have H'' := subscheme_dimension_ge_affine_chart I C.U
  rw [hI] at H''
  exact H'.trans H''
end
end MaximalSeshadri.Projective
end
end
section -- MOD 257: OAI.AlgebraicGeometry.Seshadri.Projective.BertiniEquations
section
noncomputable section
section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open MaximalSeshadri.Projective
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
local instance {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (Polynomial R) (Polynomial S) := Polynomial.algebra R S
local instance (priority := 1100) {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : Algebra R (Polynomial A) := Polynomial.algebraOfAlgebra
theorem smooth_integral_zero_family_with_equations
    {K α : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable α] (X : Scheme.{0}) (g : X ⟶ Spec (CommRingCat.of K))
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    [∀ j, IsDomain Γ(X, (U j).1)]
    [∀ j, Algebra K Γ(X, (U j).1)] [∀ j, Algebra.FiniteType K Γ(X, (U j).1)]
    (hOver : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, (U j).1))) =
      (U j).2.fromSpec ≫ g)
    (σ : α → Type) [∀ j, Algebra (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    (v : ∀ j, Fin n → Γ(X, (U j).1)) (i₁ i₂ : α → Fin n) (a b : ∀ j, σ j)
    (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, v j (i₁ j) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (a j)))
    (hvb : ∀ j, v j (i₂ j) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (b j)))
    (e : α → (Option (Fin n) ≃ Option (Fin n)))
    (D : (Option (Fin n) → K) → X.Opens)
    (hD : ∀ t j, (U j).2.fromSpec ⁻¹ᵁ D t = PrimeSpectrum.basicOpen
      (algebraMap K Γ(X, (U j).1) (t (e j none)) -
        ∑ k, algebraMap K Γ(X, (U j).1) (t (e j (some k))) * v j k))
    (j₀ : α) (overlap : α → α)
    (hleft : ∀ j, (U (overlap j)).1 ≤ (U j₀).1)
    (hright : ∀ j, (U (overlap j)).1 ≤ (U j).1)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal (D t).compl).subscheme ∧
      Smooth ((Scheme.IdealSheafData.vanishingIdeal (D t).compl).subschemeι ≫ g) ∧
      ∀ j, (Scheme.IdealSheafData.vanishingIdeal (D t).compl).ideal (U j) =
        Ideal.span {algebraMap K Γ(X, (U j).1) (t (e j none)) -
          ∑ k, algebraMap K Γ(X, (U j).1) (t (e j (some k))) * v j k} := by
  obtain ⟨T, _, hqT, f, hf, hh⟩ := simultaneous_reindexed_smooth_integral_hyperplanes
    (fun j => Γ(X, (U j).1)) σ v i₁ i₂ a b hab hva hvb e
    (q.coeffs : Set K) q.coeffs.countable_toSet
  let t : Option (Fin n) → K := fun o => f (hyperplaneVariable o)
  have hqv : MvPolynomial.aeval t q ≠ 0 := by
    have ht : t = (fun o => o.elim (f Polynomial.X)
        (fun i => f (C (MvPolynomial.X i)))) := by
      funext o
      cases o <;> rfl
    rw [ht]
    exact hyperplane_parameter_polynomial_ne_zero T q hq hqT f hf
  let I := Scheme.IdealSheafData.vanishingIdeal (D t).compl
  have hI (j : α) : I.ideal (U j) = Ideal.span
      {algebraMap K Γ(X, (U j).1) (t (e j none)) -
        ∑ k, algebraMap K Γ(X, (U j).1) (t (e j (some k))) * v j k} := by
    let := (hh j).1
    exact vanishingIdeal_compl_eq_span (D t) (U j) _ (hD t j)
  have hDom (j : α) : IsDomain (Γ(X, (U j).1) ⧸ I.ideal (U j)) := by
    rw [hI]
    exact (hh j).1
  have hS (j : α) : Algebra.Smooth K (Γ(X, (U j).1) ⧸ I.ideal (U j)) := by
    rw [hI]
    exact (hh j).2
  let : ∀ j, IsDomain (Γ(X, (U j).1) ⧸ I.ideal (U j)) := hDom
  let : ∀ j, Algebra.Smooth K (Γ(X, (U j).1) ⧸ I.ideal (U j)) := hS
  exact ⟨t, hqv,
    integral_subscheme_of_affine_overlap_quotients X U hcover I j₀ overlap hleft hright,
    MaximalSeshadri.SchemeBertini.smooth_subscheme_of_affine_quotients
      X g U hcover hOver I, hI⟩
theorem smooth_integral_hyperplane_of_etale_atlas_with_equations
    {K α : Type} {n : ℕ} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable α] (X : Scheme.{0}) (g : X ⟶ Spec (CommRingCat.of K))
    (h : X ⟶ Proj (PolyGrade K (Option (Fin n))))
    (hbase : h ≫ projectiveToSpec = g)
    (U : α → X.affineOpens) (hcover : ∀ x : X, ∃ j, x ∈ (U j).1)
    [∀ j, IsDomain Γ(X, (U j).1)]
    [∀ j, Algebra K Γ(X, (U j).1)] [∀ j, Algebra.FiniteType K Γ(X, (U j).1)]
    (hOver : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, (U j).1))) =
      (U j).2.fromSpec ≫ g)
    (e : α → (Option (Fin n) ≃ Option (Fin n)))
    (φ : ∀ j, PolyChart (R := K) (e j none) →+* Γ(X, (U j).1))
    (hφ : ∀ j, Spec.map (CommRingCat.ofHom (φ j)) ≫
      Proj.awayι (PolyGrade K (Option (Fin n))) (MvPolynomial.X (e j none))
        (poly_X_mem (e j none)) (by decide) = (U j).2.fromSpec ≫ h)
    (σ : α → Type) [∀ j, Algebra (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, IsScalarTower K (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    [∀ j, Algebra.Etale (MvPolynomial (σ j) K) Γ(X, (U j).1)]
    (i₁ i₂ : α → Fin n) (a b : ∀ j, σ j) (hab : ∀ j, a j ≠ b j)
    (hva : ∀ j, -φ j (chartCoordinate (e j none) (e j (some (i₁ j)))) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (a j)))
    (hvb : ∀ j, -φ j (chartCoordinate (e j none) (e j (some (i₂ j)))) =
      algebraMap (MvPolynomial (σ j) K) Γ(X, (U j).1) (MvPolynomial.X (b j)))
    (j₀ : α) (overlap : α → α)
    (hleft : ∀ j, (U (overlap j)).1 ≤ (U j₀).1)
    (hright : ∀ j, (U (overlap j)).1 ≤ (U j).1)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (projectiveHyperplane h t).subscheme ∧
      Smooth ((projectiveHyperplane h t).subschemeι ≫ g) ∧
      ∀ j, (projectiveHyperplane h t).ideal (U j) =
        Ideal.span {∑ k, φ j (chartConstants (e j none) (t k)) *
          φ j (chartCoordinate (e j none) k)} := by
  obtain ⟨t, ht, hI, hS, heq⟩ := smooth_integral_zero_family_with_equations X g U hcover hOver σ
    (fun j k => -φ j (chartCoordinate (e j none) (e j (some k))))
    i₁ i₂ a b hab hva hvb e
    (fun t => h ⁻¹ᵁ Proj.basicOpen (PolyGrade K (Option (Fin n))) (linearEquation t))
    (fun t j => hyperplane_affine_preimage_reindexed h (U j) (e j) (φ j) (hφ j)
      (projective_affine_constants h g hbase (U j) (hOver j) _ (φ j) (hφ j)) t)
    j₀ overlap hleft hright q hq
  refine ⟨t, ht, hI, hS, fun j => ?_⟩
  unfold projectiveHyperplane
  rw [heq j]
  congr 1
  rw [← (e j).sum_comp]
  simp only [Fintype.sum_option, chartCoordinate_self, map_one, mul_one,
    projective_affine_constants h g hbase (U j) (hOver j) _ (φ j) (hφ j),
    mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
end
end MaximalSeshadri.BertiniIntegral
end
end
end
end
section -- MOD 258: OAI.AlgebraicGeometry.Seshadri.Projective.BertiniSection
section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.BertiniIntegral MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem exists_smooth_integral_cartier_section
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    {n : ℕ} (X : Scheme) [IsIntegral X] [CompactSpace X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (M : X.Modules) (k : K →+* Γ(X, ⊤))
    (s : Option (Fin n) → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (h : X ⟶ Proj (PolyGrade K (Option (Fin n))))
    (hh : h = sectionsMorphism k s hs) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (projectiveHyperplane h t).subscheme ∧
      Smooth ((projectiveHyperplane h t).subschemeι ≫ g) ∧
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X, U.1),
        IsRegular r ∧ (projectiveHyperplane h t).ideal U = Ideal.span {r} ∧
        ∃ e : M.restrict U.1.ι ≅ O U.1.toScheme,
          U.1.topIso.hom (coefficient e (restrictSection U.1.ι
            (sectionCombination k s t))) = r := by
  classical
  let A := Classical.choice (exists_finite_etale_projective_atlas g h hbase)
  let C := A.chart
  let : Finite A.ι := A.finite
  let : ∀ j, Nonempty (C j).U.1 := fun j => (C j).nonempty
  let : ∀ j, IsDomain Γ(X, (C j).U.1) := fun j => inferInstance
  let : ∀ j, Algebra K Γ(X, (C j).U.1) :=
    fun j => (openScalars g (C j).U.1).toAlgebra
  let : ∀ j, Finite (C j).κ := fun j => (C j).finite
  let : ∀ j, Algebra (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (MvPolynomial.eval₂Hom (openScalars g (C j).U.1)
      (fun k => -(C j).φ (chartCoordinate (C j).coord ((C j).a k).1))).toAlgebra
  let : ∀ j, IsScalarTower K (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) := by
    intro j
    apply IsScalarTower.of_algebraMap_eq'
    ext k
    exact (MvPolynomial.eval₂Hom_C _ _ k).symm
  let : ∀ j, Algebra.Etale (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (C j).etale
  let : ∀ j, Algebra.FiniteType K Γ(X, (C j).U.1) := fun j =>
    Algebra.FiniteType.trans (R := K) (S := MvPolynomial (C j).κ K)
      (A := Γ(X, (C j).U.1)) inferInstance inferInstance
  let : Fintype A.ι := Fintype.ofFinite _
  let ψ (j : A.ι) : Γ(X, (C j).U.1) →ₐ[K] K :=
    Classical.choice (exists_point_finite_type (K := K) (R := Γ(X, (C j).U.1)))
  let v (j : A.ι) (k : Option (Fin n)) : K :=
    ψ j ((C j).φ (chartCoordinate (C j).coord k))
  let P (j : A.ι) : MvPolynomial (Option (Fin n)) K := linearEquation (v j)
  have hP (j : A.ι) : P j ≠ 0 :=
    linearEquation_ne_zero (v j) (C j).coord (by
      simp [v, chartCoordinate_self])
  let Q := q * ∏ j, P j
  have hQ : Q ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun j _ => hP j))
  let δ (j : A.ι) : Fin n ≃ ChartVariables (C j).coord :=
    Equiv.optionSubtype (C j).coord ⟨Equiv.swap none (C j).coord, by simp⟩
  let e (j : A.ι) : Option (Fin n) ≃ Option (Fin n) :=
    ((Equiv.optionSubtype (C j).coord).symm (δ j)).1
  have hp (j : A.ι) : ∃ a b : (C j).κ, a ≠ b := by
    let : Fintype (C j).κ := Fintype.ofFinite _
    have hcard : Fintype.card (C j).κ = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact (C j).card
    let : Nontrivial (C j).κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne _
  choose a b hab using hp
  have hc : ∀ j, ∀ c, (C j).φ (chartConstants (C j).coord c) =
      openScalars g (C j).U.1 c := fun j =>
    projective_affine_constants h g hbase (C j).U (spec_openScalars g (C j).U)
      _ (C j).φ (C j).factor
  obtain ⟨t, ht, hI, hS, heq⟩ :=
    smooth_integral_hyperplane_of_etale_atlas_with_equations X g h hbase
    (fun j => (C j).U) A.cover (fun j => spec_openScalars g (C j).U)
    e (fun j => (C j).φ) (fun j => (C j).factor) (fun j => (C j).κ)
    (fun j => (δ j).symm ((C j).a (a j)))
    (fun j => (δ j).symm ((C j).a (b j))) a b hab
    (by
      intro j
      change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (a j)))).1) =
        MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (a j))
      rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X'])
    (by
      intro j
      change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (b j)))).1) =
        MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (b j))
      rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X'])
    A.base A.overlap A.left A.right Q hQ
  have htq : MvPolynomial.aeval t q ≠ 0 :=
    (mul_ne_zero_iff.mp (by simpa only [Q, map_mul] using ht)).1
  have htP (j : A.ι) : MvPolynomial.aeval t (P j) ≠ 0 := by
    have hh := (mul_ne_zero_iff.mp (by simpa only [Q, map_mul] using ht)).2
    rw [map_prod] at hh
    exact Finset.prod_ne_zero_iff.mp hh j (Finset.mem_univ j)
  refine ⟨t, htq, hI, hS, fun x => ?_⟩
  obtain ⟨j, hj⟩ := A.cover x
  let r : Γ(X, (C j).U.1) := ∑ k, (C j).φ (chartConstants (C j).coord (t k)) *
    (C j).φ (chartCoordinate (C j).coord k)
  have hψr : ψ j r = MvPolynomial.aeval t (P j) := by
    simp only [r, map_sum, map_mul, hc, P, linearEquation, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    apply Finset.sum_congr rfl
    intro k hk
    have hh : ψ j (openScalars g (C j).U.1 (t k)) = t k := (ψ j).commutes _
    rw [hh, mul_comm]
    rfl
  have hr : r ≠ 0 := by
    intro hz
    apply htP j
    rw [← hψr, hz, map_zero]
  obtain ⟨e, he⟩ := sectionsMorphism_affine_equation k s hs (C j).U
    (C j).coord (C j).φ (by simpa only [← hh] using (C j).factor)
  exact ⟨(C j).U, hj, r, isRegular_iff_ne_zero.mpr hr, heq j, e, he t⟩
end
end MaximalSeshadri.ProjectiveBertini
end
end
section -- MOD 259: OAI.AlgebraicGeometry.Seshadri.Projective.MixedEmbedding
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.TensorPure MaximalSeshadri.Projective
variable {X : Scheme.{0}} {K ι : Type} [CommRing K] [Fintype ι]
theorem LineBundle.mixed_section_embedding [IsIntegral X] [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (L M : LineBundle X)
    (s : ι → GlobalSections X L.sheaf)
    (hc : (⨆ i, sectionOpen X (s i)) = ⊤)
    (haff : ∀ i, IsAffineOpen (sectionOpen X (s i)))
    (hne : ∀ i, (sectionOpen X (s i) : Set X).Nonempty)
    (d : ∀ i, M.sheaf.restrict (sectionOpen X (s i)).ι ≅ O (sectionOpen X (s i)).toScheme) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ t : σ → GlobalSections X ((L.pow n).tensor M).sheaf,
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  classical
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let U (i : ι) := sectionOpen X (s i)
  have hfinite (i : ι) : ∃ m : ℕ, ∃ b : Fin m → Γ((U i).toScheme,⊤),
      Function.Surjective (eval₂Hom ((U i).ι.appTop.hom.comp k) b) := by
    let : IsAffine (U i).toScheme := haff i
    obtain ⟨m,b,hb⟩ := affine_coordinate_generators ((U i).ι ≫ p)
    refine ⟨m,b,?_⟩
    simpa only [Scheme.Hom.comp_appTop,CommRingCat.hom_comp,RingHom.comp_assoc,k] using hb
  choose m b hb using hfinite
  choose N₀ hN₀ using fun i => L.mixed_frame_extension M (s i) (hne i) (d i)
  choose N hN using fun i j => L.divisible_mixed_extension M (s i) (hne i)
    (openSectionEquiv M.sheaf (U i) (scalarEnd (b i j) ≫ (d i).inv))
  let n := max (Finset.univ.sup N₀)
    (Finset.univ.sup (fun v : (i : ι) × Fin (m i) => N v.1 v.2))
  have hn₀ (i : ι) : N₀ i ≤ n :=
    (Finset.le_sup (f := N₀) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hn (i : ι) (j : Fin (m i)) : N i j ≤ n :=
    (Finset.le_sup (f := fun v : (i : ι) × Fin (m i) => N v.1 v.2)
      (Finset.mem_univ ⟨i,j⟩)).trans (le_max_right _ _)
  choose r hr hrv using fun i => hN₀ i n (hn₀ i)
  choose t ht htv using fun i j => hN i j n (hn i j)
  let P := (L.pow (n+1)).tensor M
  let σ := ι ⊕ ((i : ι) × Fin (m i))
  let S : σ → GlobalSections X P.sheaf := Sum.elim r (fun v => t v.1 v.2)
  have hU (i : ι) : SectionOpens.isoOpen (S (Sum.inl i)) = U i := hr i
  have hSn (i : ι) : IsIso (restrictSection (U i).ι (S (Sum.inl i))) :=
    isIso_restricted_section _ _ (hU i)
  let e (i : ι) : P.sheaf.restrict (U i).ι ≅ O (U i).toScheme :=
    (asIso (restrictSection (U i).ι (S (Sum.inl i)))).symm
  have hnorm (i : ι) : coefficient (e i) (restrictSection (U i).ι (S (Sum.inl i))) = 1 :=
    coefficient_frame (e i)
  have hratio (i : ι) (j : Fin (m i)) :
      restrictSection (U i).ι (t i j) = scalarEnd (b i j) ≫ restrictSection (U i).ι (r i) := by
    apply (openSectionEquiv P.sheaf (U i)).injective
    rw [openSectionEquiv_restrict,openSectionEquiv_scalar,openSectionEquiv_restrict]
    refine (htv i j).trans ?_
    have hw := openSectionEquiv_scalar M.sheaf (U i) (b i j) (d i).inv
    have hh := congrArg (pure (L.pow (n+1)).sheaf M.sheaf (U i)
      ((powerSection (s i) (n+1)).app (U i) (1 : Γ(X,U i)))) hw
    exact hh.trans ((pure_smul_right _ _ _ _ _ _).trans
      (congrArg (fun z : Γ(P.sheaf,U i) => (U i).topIso.hom (b i j) • z) (hrv i).symm))
  have hS : (⨆ v, SectionOpens.isoOpen (S v)) = ⊤ := by
    apply top_unique
    rw [← hc]
    apply iSup_le
    intro i
    exact (le_of_eq (hU i).symm).trans (le_iSup (fun v : σ => SectionOpens.isoOpen (S v)) (Sum.inl i))
  have hproper : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k)) := by
    rw [toSpec_scalarMap]
    infer_instance
  have hgen (i : ι) : Function.Surjective
      (eval₂Hom ((U i).ι.appTop.hom.comp k)
        (fun v => coefficient (e i) (restrictSection (U i).ι (S v)))) := by
    have heq : (fun v => coefficient (e i) (restrictSection (U i).ι (S v))) ∘
        (fun j : Fin (m i) => Sum.inr (⟨i,j⟩ : (i : ι) × Fin (m i))) = b i := by
      funext j
      exact coefficient_ratio (e i) (S (Sum.inl i)) (S (Sum.inr ⟨i,j⟩)) (b i j)
        (hnorm i) (hratio i j)
    intro z
    obtain ⟨q,hq⟩ := hb i z
    refine ⟨rename (fun j : Fin (m i) => Sum.inr (⟨i,j⟩ : (i : ι) × Fin (m i))) q,?_⟩
    rw [eval₂Hom_rename,heq]
    exact hq
  have hclosed := framedSectionsMorphism_closed k S U hc e Sum.inl hnorm hU (fun i => haff i) hgen
  rw [framedSectionsMorphism_eq_sectionsMorphism k S hS U hc e Sum.inl hnorm] at hclosed
  exact ⟨n+1,by omega,σ,inferInstance,S,hS,hclosed⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 260: OAI.AlgebraicGeometry.Seshadri.Projective.CoprimeEmbedding
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.TensorPure MaximalSeshadri.Projective
variable {X : Scheme.{0}} {K : Type} [CommRing K]
theorem LineBundle.coprime_projective_sections [IsIntegral X] [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (L : LineBundle X) (hL : L.IsAmple) (a : ℕ) (ha : 0 < a) :
    ∃ b : ℕ, 0 < b ∧ Nat.Coprime a b ∧ ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ s : σ → GlobalSections X (L.pow b).sheaf,
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs) := by
  classical
  obtain ⟨d,hd,had,ι,hi,s,hs,hsa,hsn,he⟩ := L.ample_framed_cover L hL a ha
  obtain ⟨n,hn,σ,hσ,t,ht,hc⟩ := (L.pow d).mixed_section_embedding p L s hs hsa hsn
    (fun i => Classical.choice (he i))
  let f : (((L.pow d).pow n).tensor L).sheaf ≅ (L.pow (d*n+1)).sheaf :=
    moduleTensorIso (linePowerMul L d n) (Iso.refl L.sheaf) ≪≫
      moduleTensorIso (Iso.refl _) (moduleTensorRightUnit L.sheaf).symm ≪≫
      (linePowerAdd L (d*n) 1).symm
  have ht' : (⨆ i, SectionOpens.isoOpen (t i ≫ f.hom)) = ⊤ := by
    exact (iSup_congr fun index => SectionOpens.isoOpen_postcomp (t index) f).trans ht
  have hcop : Nat.Coprime a (d*n+1) := by
    obtain ⟨q,rfl⟩ := had
    rw [Nat.mul_assoc,Nat.add_comm]
    exact (Nat.coprime_add_mul_left_right a 1 (q*n)).mpr (Nat.coprime_one_right a)
  refine ⟨d*n+1,by omega,hcop,σ,hσ,fun i => t i ≫ f.hom,ht',?_⟩
  exact (congrArg IsClosedImmersion (sectionsMorphism_transport
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht f ht')).mpr hc
theorem Surface.coprime_embedding_option (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (a : ℕ) (ha : 0 < a) :
    ∃ b : ℕ, 0 < b ∧ Nat.Coprime a b ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (L.pow b).sheaf,
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs) := by
  classical
  obtain ⟨b,hb,hcop,σ,hσ,s,hs,hc⟩ := L.coprime_projective_sections S.structureMap hL a ha
  have hne : Nonempty σ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty S.scheme)
    have hx : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := by rw [hs]; trivial
    obtain ⟨i,-⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr hne
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  let e : Option (Fin N) ≃ σ := (finSuccEquiv N).symm.trans
    (((Fintype.equivFin σ).trans (finCongr hN)).symm)
  have ht : (⨆ i, SectionOpens.isoOpen (s (e i))) = ⊤ :=
    (e.iSup_comp (g := fun j => SectionOpens.isoOpen (s j))).trans hs
  exact ⟨b,hb,hcop,N,s ∘ e,ht,sectionsMorphism_reindex_closed _ s hs e ht⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 261: OAI.AlgebraicGeometry.Seshadri.Projective.ProjectiveMapEvaluation
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal
universe u
variable {A B R σ τ : Type 0} [CommRing A] [CommRing B] [CommRing R]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {ℬ : ℕ → τ} [GradedRing ℬ]
lemma evalAway_map (F : 𝒜 →+*ᵍ ℬ) (f : B →+* R) {s : A} {d : ℕ}
    (hs : s ∈ 𝒜 d) (hu : IsUnit (f (F s))) :
    (evalAway f (F s) hu).comp (Away.map F s) =
      evalAway (f.comp F.toRingHom) s hu := by
  apply RingHom.ext
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs x
  apply (hu.pow n).mul_right_cancel
  simp only [RingHom.comp_apply, Away.map_mk]
  rw [evalAway_mk_clear]
  exact (evalAway_mk_clear (f.comp F.toRingHom) hs hu n a ha).symm
lemma fromUnitCoordinate_comp_Proj_map (F : 𝒜 →+*ᵍ ℬ)
    (hF : ℬ₊ ≤ 𝒜₊.map F) (f : B →+* R) {s : A} {d : ℕ}
    (hd : 0 < d) (hs : s ∈ 𝒜 d) (hu : IsUnit (f (F s))) :
    fromUnitCoordinate f hd (F.map_mem hs) hu ≫ Proj.map F hF =
      fromUnitCoordinate (f.comp F.toRingHom) hd hs hu := by
  rw [fromUnitCoordinate, Category.assoc]
  erw [Proj.awayι_comp_map F hF hd s hs,
    ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((evalAway f (F s) hu).comp (Away.map F s))) ≫ _ = _
  rw [evalAway_map F f hs]
  rfl
lemma fromUnitCoordinate_comp_Proj_map_eq (F : 𝒜 →+*ᵍ ℬ)
    (hF : ℬ₊ ≤ 𝒜₊.map F) (f : B →+* R) {s : A} {d : ℕ}
    (hd : 0 < d) (hs : s ∈ 𝒜 d) (t : B) (ht : F s = t)
    (htmem : t ∈ ℬ d) (hu : IsUnit (f t)) (g : A →+* R)
    (hg : f.comp F.toRingHom = g) (hv : IsUnit (g s)) :
    fromUnitCoordinate f hd htmem hu ≫ Proj.map F hF =
      fromUnitCoordinate g hd hs hv := by
  subst t
  subst g
  exact fromUnitCoordinate_comp_Proj_map F hF f hd hs hu
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 262: OAI.AlgebraicGeometry.Seshadri.Projective.ProjectiveTranslate
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open MvPolynomial
variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
lemma aeval_mem_grade (x : σ → A) (hx : ∀ i, x i ∈ 𝒜 1)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    aeval x p ∈ 𝒜 d := by
  classical
  rw [p.as_sum]
  simp only [map_sum, aeval_monomial]
  apply sum_mem
  intro m hm
  have h := SetLike.prod_pow_mem_graded 𝒜 (fun _ : σ => (1 : ℕ)) x
    (F := m.support) m (fun i _ => hx i)
  simp only [smul_eq_mul, mul_one] at h
  rw [← hp.degree_eq_sum_deg_support hm] at h
  simpa only [Algebra.smul_def, Finsupp.prod] using (𝒜 d).smul_mem (p.coeff m) h
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public def gradedPolynomialEval (x : σ → A) (hx : ∀ i, x i ∈ 𝒜 1) :
    homogeneousSubmodule σ R →+*ᵍ 𝒜 where
  toRingHom := (aeval x).toRingHom
  map_mem := fun hp => aeval_mem_grade 𝒜 x hx hp
end
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial
universe u
variable {K σ : Type u} [CommRing K]
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public def shiftedVariable (c : σ → K) : Option σ → MvPolynomial (Option σ) K
  | none => X none
  | some i => X (some i) + C (c i) * X none
lemma shiftedVariable_homogeneous (c : σ → K) (i : Option σ) :
    shiftedVariable c i ∈ PolyGrade K (Option σ) 1 := by
  cases i with
  | none => exact isHomogeneous_X _ _
  | some i =>
    exact (isHomogeneous_X _ _).add (by
      simpa using (isHomogeneous_C (Option σ) (c i)).mul (isHomogeneous_X K none))
public def projectiveShiftHom (c : σ → K) :
    PolyGrade K (Option σ) →+*ᵍ PolyGrade K (Option σ) :=
  gradedPolynomialEval _ (shiftedVariable c) (shiftedVariable_homogeneous c)
@[simp] lemma projectiveShiftHom_X (c : σ → K) (i : Option σ) :
    projectiveShiftHom c (X i) = shiftedVariable c i := aeval_X _ _
@[simp] lemma projectiveShiftHom_C (c : σ → K) (a : K) :
    projectiveShiftHom c (C a) = C a := aeval_C _ _
lemma projectiveShiftHom_inverse (c : σ → K) :
    (projectiveShiftHom (fun i => -c i)).comp (projectiveShiftHom c) =
      GradedRingHom.id (PolyGrade K (Option σ)) := by
  have h : ((projectiveShiftHom (fun i => -c i)).comp
      (projectiveShiftHom c)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      cases i <;> simp [shiftedVariable]
  exact GradedRingHom.ext (RingHom.congr_fun h)
lemma projectiveShiftHom_surjective (c : σ → K) :
    Function.Surjective (projectiveShiftHom c) := by
  intro p
  refine ⟨projectiveShiftHom (fun i => -c i) p, ?_⟩
  have h := projectiveShiftHom_inverse (fun i => -c i)
  simp only [neg_neg] at h
  exact DFunLike.congr_fun h p
lemma shift_irrelevant (c : σ → K) :
    (PolyGrade K (Option σ))₊ ≤
      (PolyGrade K (Option σ))₊.map (projectiveShiftHom c) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro d hd b hb
  have eqb : projectiveShiftHom c (projectiveShiftHom (fun i => -c i) b) = b := by
    have hh := projectiveShiftHom_inverse (fun i => -c i)
    simp only [neg_neg] at hh
    exact DFunLike.congr_fun hh b
  rw [← eqb]
  exact Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hd ((projectiveShiftHom _).map_mem hb))
public def projectiveShift (c : σ → K) :
    Proj (PolyGrade K (Option σ)) ≅ Proj (PolyGrade K (Option σ)) where
  hom := Proj.map (projectiveShiftHom c) (shift_irrelevant c)
  inv := Proj.map (projectiveShiftHom (fun i => -c i)) (shift_irrelevant _)
  hom_inv_id := by
    rw [← Proj.map_comp]
    have hh := projectiveShiftHom_inverse (fun i => -c i)
    simp only [neg_neg] at hh
    simpa only [hh] using (Proj.map_id (𝒜 := PolyGrade K (Option σ)))
  inv_hom_id := by
    rw [← Proj.map_comp]
    simpa only [projectiveShiftHom_inverse] using
      (Proj.map_id (𝒜 := PolyGrade K (Option σ)))
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 263: OAI.AlgebraicGeometry.Seshadri.Divisors.CenteredSections
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] [Fintype σ] {X : Scheme}
local instance : DecidableEq σ := Classical.decEq σ
@[simp] lemma scalarEnd_zero : scalarEnd (0 : Γ(X, ⊤)) = 0 := by
  apply endValue_injective
  rw [endValue_scalarEnd]
  rfl
@[simp] lemma scalarEnd_one : scalarEnd (1 : Γ(X, ⊤)) = 𝟙 (O X) := by
  apply endValue_injective
  simp
public def shiftCoefficients (c : σ → K) : Option σ → (Option σ → K)
  | none => Pi.single none 1
  | some i => Pi.single (some i) 1 + Pi.single none (c i)
lemma linearEquation_single (i : Option σ) (a : K) :
    linearEquation (Pi.single i a) = C a * MvPolynomial.X i := by
  classical
  rw [linearEquation, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · simp
lemma linearEquation_add (a b : Option σ → K) :
    linearEquation (a + b) = linearEquation a + linearEquation b := by
  classical
  simp [linearEquation, map_add, add_mul, Finset.sum_add_distrib]
lemma linearEquation_shiftCoefficients (c : σ → K) (i : Option σ) :
    linearEquation (shiftCoefficients c i) = shiftedVariable c i := by
  cases i <;> simp [shiftCoefficients, shiftedVariable, linearEquation_single,
    linearEquation_add]
public def shiftedSections {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (c : σ → K) (i : Option σ) : O X ⟶ M :=
  sectionCombination k s (shiftCoefficients c i)
lemma coefficient_shiftedSections {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (c : σ → K) (U : X.Opens)
    (e : M.restrict U.ι ≅ O U.toScheme) (i : Option σ) :
    coefficient e (restrictSection U.ι (shiftedSections k s c i)) =
      eval₂Hom (U.ι.appTop.hom.comp k)
        (fun j => coefficient e (restrictSection U.ι (s j))) (shiftedVariable c i) := by
  rw [← linearEquation_shiftCoefficients]
  simp only [shiftedSections, sectionCombination, restrictSection_sum,
    coefficient_sum, linearEquation, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  apply Finset.sum_congr rfl
  intro j hj
  exact coefficient_restrict_scalar_comp U.ι e _ _
lemma shiftedSections_none {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (c : σ → K) :
    shiftedSections k s c none = s none := by
  classical
  simp [shiftedSections, sectionCombination, shiftCoefficients, Pi.single_apply]
lemma shiftedSections_preimage {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (c : σ → K) (i : Option σ) :
    (sectionsMorphism k s hs ≫ (projectiveShift c).hom) ⁻¹ᵁ
      Proj.basicOpen (PolyGrade K (Option σ)) (MvPolynomial.X i) =
        SectionOpens.isoOpen (shiftedSections k s c i) := by
  rw [Scheme.Hom.comp_preimage]
  change sectionsMorphism k s hs ⁻¹ᵁ
    (Proj.map (projectiveShiftHom c) (shift_irrelevant c) ⁻¹ᵁ _) = _
  rw [Proj.map_preimage_basicOpen, projectiveShiftHom_X,
    ← linearEquation_shiftCoefficients, sectionsMorphism_hyperplane]
  rfl
lemma shiftedSections_cover {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (c : σ → K) : (⨆ i, SectionOpens.isoOpen (shiftedSections k s c i)) = ⊤ := by
  simp_rw [← shiftedSections_preimage k s hs c]
  rw [← Scheme.Hom.preimage_iSup, projective_coordinate_cover, Scheme.Hom.preimage_top]
omit [Fintype σ] in
lemma eval₂_comp_shift (k : K →+* Γ(X, ⊤)) (a : Option σ → Γ(X, ⊤)) (c : σ → K) :
    (eval₂Hom k a).comp (projectiveShiftHom c).toRingHom =
      eval₂Hom k (fun i => eval₂Hom k a (shiftedVariable c i)) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    simp
  · intro i
    simp
omit [Fintype σ] in
lemma coordinatesMap_comp_shift (k : K →+* Γ(X, ⊤)) (a : Option σ → Γ(X, ⊤))
    (h : a none = 1) (c : σ → K) :
    coordinatesMap X k a none h ≫ (projectiveShift c).hom =
      coordinatesMap X k (fun i => eval₂Hom k a (shiftedVariable c i)) none
        (by simpa [shiftedVariable] using h) := by
  unfold coordinatesMap
  rw [Category.assoc]
  congr 1
  exact fromUnitCoordinate_comp_Proj_map_eq (projectiveShiftHom c) (shift_irrelevant c)
    (eval₂Hom k a) (by decide : 0 < (1 : ℕ)) (coordinates_X_mem (K := K) none)
    (MvPolynomial.X none) (projectiveShiftHom_X c none) (coordinates_X_mem none)
    _ _ (eval₂_comp_shift k a c) _
theorem sectionsMorphism_shift [IsIntegral X] {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (h₀ : (SectionOpens.isoOpen (s none) : Set X).Nonempty) (c : σ → K) :
    sectionsMorphism k (shiftedSections k s c) (shiftedSections_cover k s hs c) =
      sectionsMorphism k s hs ≫ (projectiveShift c).hom := by
  let U := SectionOpens.isoOpen (s none)
  let : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense h₀)
  let b : Proj (PolyGrade K (Option σ)) ⟶ Spec (CommRingCat.of ℤ) :=
    projectiveBase ≫ specZIsTerminal.from (Spec (CommRingCat.of K))
  let : IsSeparated (specZIsTerminal.from (Spec (CommRingCat.of K))) := inferInstance
  let : IsSeparated b := inferInstance
  apply ext_of_isDominant_of_isSeparated b (specZIsTerminal.hom_ext _ _) U.ι
  have hU : U ≤ SectionOpens.isoOpen (shiftedSections k s c none) := by
    rw [shiftedSections_none]
  rw [sectionsMorphism_on k (shiftedSections k s c) (shiftedSections_cover k s hs c)
    none U hU, ← Category.assoc, sectionsMorphism_on k s hs none U le_rfl,
    coordinatesMap_comp_shift]
  congr 1
  funext i
  simpa only [shiftedSections_none] using
    coefficient_shiftedSections k s c U (sectionFrameOn (s none) U le_rfl) i
theorem shiftedSections_closed [IsIntegral X] {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (h₀ : (SectionOpens.isoOpen (s none) : Set X).Nonempty) (c : σ → K) :
    IsClosedImmersion (sectionsMorphism k (shiftedSections k s c)
      (shiftedSections_cover k s hs c)) := by
  rw [sectionsMorphism_shift k s hs h₀ c]
  infer_instance
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 264: OAI.AlgebraicGeometry.Seshadri.Divisors.MixedSections
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open MaximalSeshadri.Frames
variable {X : Scheme}
public def mixedPowMap {M N : X.Modules} :
    ∀ n, (Fin n → (M ⟶ N)) → (modulePow X M n ⟶ modulePow X N n)
  | 0, _ => 𝟙 _
  | n + 1, f => moduleTensorMap (f 0) (mixedPowMap n (fun i => f i.succ))
lemma mixedPowMap_const {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    mixedPowMap n (fun _ => f) = modulePowMap f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change moduleTensorMap f (mixedPowMap n (fun _ => f)) =
      moduleTensorMap f (modulePowMap f n)
    rw [ih]
lemma mixedPowMap_comp {M N P : X.Modules} (n : ℕ)
    (f : Fin n → (M ⟶ N)) (g : Fin n → (N ⟶ P)) :
    mixedPowMap n (fun i => f i ≫ g i) = mixedPowMap n f ≫ mixedPowMap n g := by
  induction n with
  | zero => exact (Category.id_comp _).symm
  | succ n ih =>
    change moduleTensorMap (f 0 ≫ g 0) (mixedPowMap n (fun i => f i.succ ≫ g i.succ)) =
      moduleTensorMap (f 0) (mixedPowMap n (fun i => f i.succ)) ≫
        moduleTensorMap (g 0) (mixedPowMap n (fun i => g i.succ))
    rw [ih, moduleTensorMap_comp]
lemma mixedPowMap_restrict (U : X.Opens) {M N : X.Modules} (n : ℕ)
    (f : Fin n → (M ⟶ N)) :
    (Scheme.Modules.restrictFunctor U.ι).map (mixedPowMap n f) ≫
      (modulePowRestrict U N n).hom =
    (modulePowRestrict U M n).hom ≫
      mixedPowMap n (fun i => (Scheme.Modules.restrictFunctor U.ι).map (f i)) := by
  induction n with
  | zero =>
    change (Scheme.Modules.restrictFunctor U.ι).map (𝟙 (structureSheaf X)) ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom =
      (Scheme.Modules.restrictUnitIso U.ι).hom ≫ 𝟙 (structureSheaf U.toScheme)
    exact (congrArg (fun morphism => morphism ≫ (Scheme.Modules.restrictUnitIso U.ι).hom)
      ((Scheme.Modules.restrictFunctor U.ι).map_id (structureSheaf X))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
  | succ n ih =>
    change (Scheme.Modules.restrictFunctor U.ι).map
        (moduleTensorMap (f 0) (mixedPowMap n (fun i => f i.succ))) ≫
      ((moduleTensorRestrict U N (modulePow X N n)).hom ≫
        (moduleTensorIso (Iso.refl _) (modulePowRestrict U N n)).hom) =
      ((moduleTensorRestrict U M (modulePow X M n)).hom ≫
        (moduleTensorIso (Iso.refl _) (modulePowRestrict U M n)).hom) ≫ _
    simp only [moduleTensorIso_hom, Iso.refl_hom]
    rw [← Category.assoc, moduleTensorRestrict_natural, Category.assoc,
      ← moduleTensorMap_comp, Category.comp_id, ih]
    simp only [mixedPowMap]
    rw [Category.assoc, ← moduleTensorMap_comp, Category.id_comp]
public def mixedEnd : ∀ n, (Fin n → (structureSheaf X ⟶ structureSheaf X)) → (structureSheaf X ⟶ structureSheaf X)
  | 0, _ => 𝟙 _
  | n + 1, f => f 0 ≫ mixedEnd n (fun i => f i.succ)
lemma mixedEnd_value (n : ℕ) (f : Fin n → (structureSheaf X ⟶ structureSheaf X)) :
    endValue (mixedEnd n f) = ∏ i, endValue (f i) := by
  induction n with
  | zero => exact (endValue_id (X := X))
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact (endValue_comp (f 0) (mixedEnd n (fun i => f i.succ))).trans
      (congrArg (fun value => endValue (f 0) * value) (ih (fun i => f i.succ)))
lemma mixedPowMap_unitPower (n : ℕ) (f : Fin n → (structureSheaf X ⟶ structureSheaf X)) :
    mixedPowMap n f ≫ (unitPowerIso n).hom =
      (unitPowerIso n).hom ≫ mixedEnd n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change moduleTensorMap (f 0) (mixedPowMap n (fun i => f i.succ)) ≫
        ((moduleTensorUnit (modulePow X (structureSheaf X) n)).hom ≫ (unitPowerIso n).hom) =
      ((moduleTensorUnit (modulePow X (structureSheaf X) n)).hom ≫ (unitPowerIso n).hom) ≫
        (f 0 ≫ mixedEnd n (fun i => f i.succ))
    calc
      _ = moduleTensorMap (f 0) (mixedPowMap n (fun i => f i.succ)) ≫
          moduleTensorMap (𝟙 (structureSheaf X)) (unitPowerIso n).hom ≫
            (moduleTensorUnit (structureSheaf X)).hom := by
        rw [moduleTensorUnit_natural]
      _ = moduleTensorMap (f 0) ((unitPowerIso n).hom ≫ mixedEnd n (fun i => f i.succ)) ≫
            (moduleTensorUnit (structureSheaf X)).hom := by
        rw [← Category.assoc, ← moduleTensorMap_comp, Category.comp_id, ih]
      _ = moduleTensorMap (𝟙 (structureSheaf X)) (unitPowerIso n).hom ≫
          moduleTensorMap (f 0) (mixedEnd n (fun i => f i.succ)) ≫
            (moduleTensorUnit (structureSheaf X)).hom := by
        rw [← Category.assoc, ← moduleTensorMap_comp, Category.id_comp]
      _ = (moduleTensorUnit (modulePow X (structureSheaf X) n)).hom ≫
          (unitPowerIso n).hom ≫ (f 0 ≫ mixedEnd n (fun i => f i.succ)) := by
        rw [moduleTensorUnit_scalar, ← Category.assoc, moduleTensorUnit_natural,
          Category.assoc]
      _ = _ := by simp only [Category.assoc]
public def mixedPowerSection {M : X.Modules} (n : ℕ) (s : Fin n → (structureSheaf X ⟶ M)) :
    structureSheaf X ⟶ modulePow X M n := (unitPowerIso n).inv ≫ mixedPowMap n s
lemma mixedPowerSection_const {M : X.Modules} (n : ℕ) (s : structureSheaf X ⟶ M) :
    mixedPowerSection n (fun _ => s) = powerSection s n := by
  simp only [mixedPowerSection, powerSection, mixedPowMap_const]
lemma mixedPowerSection_coefficient {M : X.Modules} (e : M ≅ structureSheaf X)
    (n : ℕ) (s : Fin n → (structureSheaf X ⟶ M)) :
    coefficient (globalPowerFrame e n) (mixedPowerSection n s) =
      ∏ i, coefficient e (s i) := by
  have section_power : mixedPowerSection n s ≫ (globalPowerFrame e n).hom =
      mixedEnd n (fun i => s i ≫ e.hom) := by
    change ((unitPowerIso n).inv ≫ mixedPowMap n s) ≫
      (modulePowMap e.hom n ≫ (unitPowerIso n).hom) = _
    rw [Category.assoc, ← mixedPowMap_const, ← Category.assoc (mixedPowMap n s),
      ← mixedPowMap_comp, mixedPowMap_unitPower, Iso.inv_hom_id_assoc]
  exact (congrArg (fun morphism : structureSheaf X ⟶ structureSheaf X =>
    endValue morphism) section_power).trans (mixedEnd_value n (fun i => s i ≫ e.hom))
lemma restrictMixedPowerSection_factor (U : X.Opens) {M : X.Modules}
    (n : ℕ) (s : Fin n → (structureSheaf X ⟶ M)) :
    restrictSection U.ι (mixedPowerSection n s) ≫ (modulePowRestrict U M n).hom =
      (powerRestrictionUnit U n).hom ≫
        mixedPowerSection n (fun i => restrictSection U.ι (s i)) := by
  let restriction : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
  let unitIso : restriction.obj (structureSheaf X) ≅ structureSheaf U.toScheme :=
    Scheme.Modules.restrictUnitIso U.ι
  change (unitIso.inv ≫ restriction.map ((unitPowerIso n).inv ≫ mixedPowMap n s)) ≫
      (modulePowRestrict U M n).hom =
    (unitIso.inv ≫ restriction.map (unitPowerIso n).inv ≫
      (modulePowRestrict U (structureSheaf X) n).hom ≫
      modulePowMap unitIso.hom n ≫ (unitPowerIso n).hom) ≫
        ((unitPowerIso n).inv ≫
          mixedPowMap n (fun i => unitIso.inv ≫ restriction.map (s i)))
  rw [restriction.map_comp]
  simp only [Category.assoc]
  rw [mixedPowMap_restrict, Iso.hom_inv_id_assoc, ← mixedPowMap_const,
    ← mixedPowMap_comp]
  simp only [Iso.hom_inv_id_assoc]
  rfl
lemma local_mixedPowerSection_coefficient (U : X.Opens) {M : X.Modules}
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) (n : ℕ) (s : Fin n → (structureSheaf X ⟶ M)) :
    coefficient (localPowerFrame U e n) (restrictSection U.ι (mixedPowerSection n s)) =
      endValue (powerRestrictionUnit U n).hom *
        ∏ i, coefficient e (restrictSection U.ι (s i)) := by
  change coefficient (globalPowerFrame e n)
    (restrictSection U.ι (mixedPowerSection n s) ≫ (modulePowRestrict U M n).hom) = _
  rw [restrictMixedPowerSection_factor]
  exact (coefficient_precompose (globalPowerFrame e n) (powerRestrictionUnit U n).hom
    (mixedPowerSection n (fun i => restrictSection U.ι (s i)))).trans
      (congrArg (fun value => endValue (powerRestrictionUnit U n).hom * value)
        (mixedPowerSection_coefficient e n (fun i => restrictSection U.ι (s i))))
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 265: OAI.AlgebraicGeometry.Seshadri.Geometry.NormalizedMixed
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme}
lemma normalized_mixed_coefficient {M : X.Modules} (s₀ : O X ⟶ M)
    (U : X.Opens) (hU : U ≤ SectionOpens.isoOpen s₀) (n : ℕ)
    (s : Fin n → (O X ⟶ M)) :
    coefficient (sectionFrameOn (powerSection s₀ n) U
        (hU.trans (sectionOpen_le_powerSection s₀ n)))
      (restrictSection U.ι (mixedPowerSection n s)) =
      ∏ i, coefficient (sectionFrameOn s₀ U hU) (restrictSection U.ι (s i)) := by
  let e := sectionFrameOn s₀ U hU
  let f := sectionFrameOn (powerSection s₀ n) U
    (hU.trans (sectionOpen_le_powerSection s₀ n))
  let c := frameChange (localPowerFrame U e n) f
  have hc : (c : Γ(U.toScheme, ⊤)) * endValue (powerRestrictionUnit U n).hom = 1 := by
    have hh := coefficient_change (localPowerFrame U e n) f
      (restrictSection U.ι (powerSection s₀ n))
    rw [local_powerSection_coefficient U e s₀ n,
      sectionFrameOn_normalized (powerSection s₀ n) U
        (hU.trans (sectionOpen_le_powerSection s₀ n)),
      sectionFrameOn_normalized s₀ U hU, one_pow, mul_one] at hh
    exact hh.symm
  change coefficient f _ = _
  rw [coefficient_change (localPowerFrame U e n) f,
    local_mixedPowerSection_coefficient U e n s, ← mul_assoc]
  exact (congrArg (fun value => value * ∏ i,
    coefficient e (restrictSection U.ι (s i))) hc).trans (one_mul _)
public def quarticSection {M : X.Modules} (a b c d : O X ⟶ M) :
    O X ⟶ modulePow X M 4 := mixedPowerSection 4 ![a,b,c,d]
lemma quarticSection_pure {M : X.Modules} (a : O X ⟶ M) :
    quarticSection a a a a = powerSection a 4 := by
  apply (congrArg (mixedPowerSection 4) (show ![a,a,a,a] = fun _ => a from by
    funext i; fin_cases i <;> rfl)).trans
  exact mixedPowerSection_const 4 a
lemma quarticSection_normalized {M : X.Modules} (s₀ a b c d : O X ⟶ M)
    (U : X.Opens) (hU : U ≤ SectionOpens.isoOpen s₀) :
    coefficient (sectionFrameOn (powerSection s₀ 4) U
        (hU.trans (sectionOpen_le_powerSection s₀ 4)))
      (restrictSection U.ι (quarticSection a b c d)) =
      coefficient (sectionFrameOn s₀ U hU) (restrictSection U.ι a) *
      coefficient (sectionFrameOn s₀ U hU) (restrictSection U.ι b) *
      coefficient (sectionFrameOn s₀ U hU) (restrictSection U.ι c) *
      coefficient (sectionFrameOn s₀ U hU) (restrictSection U.ι d) := by
  refine (normalized_mixed_coefficient s₀ U hU 4 ![a,b,c,d]).trans ?_
  simp [Fin.prod_univ_succ, mul_assoc]
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 266: OAI.AlgebraicGeometry.Seshadri.Geometry.SubsystemCoordinates
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Geometry
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K ι κ : Type} [CommRing K] {X : Scheme}
lemma eval₂_surjective_subfamily {R : Type} [CommRing R] (k : K →+* R)
    (a : ι → R) (b : κ → R) (j : ι → κ) (hj : ∀ i, b (j i) = a i)
    (hs : Function.Surjective (MvPolynomial.eval₂Hom k a)) :
    Function.Surjective (MvPolynomial.eval₂Hom k b) := by
  intro r
  obtain ⟨p, hp⟩ := hs r
  refine ⟨rename j p, ?_⟩
  change eval₂ k b (rename j p) = r
  rw [eval₂_rename]
  have h : b ∘ j = a := funext hj
  change eval₂ k a p = r at hp
  simpa only [h] using hp
lemma sections_local_coordinates {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : ι → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (i : ι) (U : X.affineOpens) (hU : U.1 ≤ SectionOpens.isoOpen (s i))
    (hgen : Function.Surjective (eval₂Hom (U.1.ι.appTop.hom.comp k)
      (fun j => coefficient (sectionFrameOn (s i) U.1 hU)
        (restrictSection U.1.ι (s j))))) :
    ∃ φ : PolyChart (R := K) i →+* Γ(X, U.1), Function.Surjective φ ∧
      Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι (PolyGrade K ι) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
          U.2.fromSpec ≫ sectionsMorphism k s hs := by
  let e := sectionFrameOn (s i) U.1 hU
  let k' := U.1.ι.appTop.hom.comp k
  let a (j : ι) := coefficient e (restrictSection U.1.ι (s j))
  have hai : a i = 1 := sectionFrameOn_normalized _ _ _
  let kU := U.1.topIso.hom.hom.comp k'
  let b (j : ι) := U.1.topIso.hom (a j)
  have hbi : b i = 1 := by simp [b, hai]
  have hsurj : Function.Surjective (eval₂Hom kU b) := by
    rw [show eval₂Hom kU b = U.1.topIso.hom.hom.comp (eval₂Hom k' a) from
      (coordinates_eval_natural U.1.topIso.hom.hom k' a).symm]
    exact U.1.topIso.commRingCatIsoToRingEquiv.surjective.comp hgen
  let φ : PolyChart (R := K) i →+* Γ(X, U.1) := evalAway (eval₂Hom kU b) (MvPolynomial.X i)
    (by simpa only [eval₂Hom_X', hbi] using (isUnit_one : IsUnit (1 : Γ(X, U.1))))
  refine ⟨φ, normalized_evalAway_surjective kU b i hbi hsurj, ?_⟩
  exact (affine_coordinates_factor U k' a i hai).symm.trans
    ((congrArg (fun morphism => U.2.isoSpec.inv ≫ morphism)
      (sectionsMorphism_on k s hs i U.1 hU).symm).trans
        (Category.assoc _ _ _).symm)
lemma quartic_generators {σ : Type} {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (i : σ) (U : X.Opens)
    (hU : U ≤ SectionOpens.isoOpen (s (some i)))
    (hgen : Function.Surjective (eval₂Hom (U.ι.appTop.hom.comp k)
      (fun j => coefficient (sectionFrameOn (s (some i)) U hU)
        (restrictSection U.ι (s j))))) :
    Function.Surjective (eval₂Hom (U.ι.appTop.hom.comp k)
      (fun j : σ × σ × Option σ × Option σ =>
        coefficient (sectionFrameOn (powerSection (s (some i)) 4) U
          (hU.trans (sectionOpen_le_powerSection (s (some i)) 4)))
          (restrictSection U.ι (quarticSection (s (some j.1)) (s (some j.2.1))
            (s j.2.2.1) (s j.2.2.2))))) := by
  apply eval₂_surjective_subfamily _ _ _ (fun j => (i, i, some i, j)) _ hgen
  intro j
  rw [quarticSection_normalized _ _ _ _ _ U hU, sectionFrameOn_normalized]
  simp
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 267: OAI.AlgebraicGeometry.Seshadri.Sheaves.RestrictedGenerators
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] {X Y : Scheme}
lemma section_chart_generators_frame {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] (i : σ)
    (φ : Y ⟶ X) [IsOpenImmersion φ]
    (hφ : φ.opensRange = SectionOpens.isoOpen (s i))
    (e : M.restrict φ ≅ O Y) (hi : coefficient e (restrictSection φ (s i)) = 1) :
    IsAffine Y ∧ Function.Surjective (eval₂Hom (φ.appTop.hom.comp k)
      (fun j => coefficient e (restrictSection φ (s j)))) := by
  let U := SectionOpens.isoOpen (s i)
  have hr : Set.range φ = Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun V : X.Opens => (V : Set X)) hφ
  let a := IsOpenImmersion.isoOfRangeEq φ U.ι hr
  have ha : a.hom ≫ U.ι = φ := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  obtain ⟨hu, hgen⟩ := sectionsMorphism_chart_generators k s hs i
  let : IsAffine U.toScheme := hu
  refine ⟨IsAffine.of_isIso a.hom, ?_⟩
  obtain ⟨c, hc⟩ := overlap_coefficients φ U.ι (𝟙 Y) a.hom
    (by simpa using ha.symm) e (sectionFrame (s i))
  have hci : (c : Γ(Y, ⊤)) = 1 := by
    have h := hc (s i)
    simpa only [U, sectionFrame_normalized, map_one, hi, Scheme.Hom.id_appTop,
      CommRingCat.id_apply, mul_one] using h.symm
  have hc' (j : σ) : a.hom.appTop (coefficient (sectionFrame (s i))
      (restrictSection U.ι (s j))) = coefficient e (restrictSection φ (s j)) := by
    simpa only [hci, Scheme.Hom.id_appTop, CommRingCat.id_apply, one_mul] using hc (s j)
  have hsurj := (ConcreteCategory.bijective_of_isIso
    (Scheme.Γ.mapIso a.op).hom).surjective.comp hgen
  have he : a.hom.appTop.hom.comp
      (eval₂Hom (U.ι.appTop.hom.comp k) (fun j => coefficient (sectionFrame (s i))
        (restrictSection U.ι (s j)))) =
      eval₂Hom (φ.appTop.hom.comp k) (fun j => coefficient e (restrictSection φ (s j))) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, eval₂Hom_C]
      change (U.ι.appTop ≫ a.hom.appTop) (k b) = φ.appTop (k b)
      rw [← Scheme.Hom.comp_appTop, ha]
    · intro j
      simp only [RingHom.comp_apply, eval₂Hom_X']
      exact hc' j
  change Function.Surjective (a.hom.appTop.hom.comp _) at hsurj
  rw [← he]
  exact hsurj
lemma restricted_chart_generators {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] (V : X.Opens) (i : σ)
    (hiV : SectionOpens.isoOpen (s i) ≤ V) :
    let t (j : σ) := restrictSection V.ι (s j)
    let U := SectionOpens.isoOpen (t i)
    IsAffine U.toScheme ∧ Function.Surjective
      (eval₂Hom (U.ι.appTop.hom.comp (V.ι.appTop.hom.comp k))
        (fun j => coefficient (sectionFrame (t i)) (restrictSection U.ι (t j)))) := by
  let t (j : σ) := restrictSection V.ι (s j)
  let U := SectionOpens.isoOpen (t i)
  let φ := U.ι ≫ V.ι
  let e := (Scheme.Modules.restrictFunctorComp U.ι V.ι).app M ≪≫ sectionFrame (t i)
  have hc (j : σ) : coefficient e (restrictSection φ (s j)) =
      coefficient (sectionFrame (t i)) (restrictSection U.ι (t j)) :=
    coefficient_composite_frame V.ι U.ι (sectionFrame (t i)) (s j)
  have hnorm : coefficient e (restrictSection φ (s i)) = 1 := by
    rw [hc, sectionFrame_normalized]
  have hr : φ.opensRange = SectionOpens.isoOpen (s i) := by
    ext x
    change (∃ y : U, φ y = x) ↔ x ∈ SectionOpens.isoOpen (s i)
    constructor
    · rintro ⟨y, rfl⟩
      have hy : y.val ∈ V.ι ⁻¹ᵁ SectionOpens.isoOpen (s i) := by
        rw [← isoOpen_restrictSection]
        exact y.property
      exact hy
    · intro hx
      have hxV : x ∈ V := hiV hx
      have hxU : (⟨x, hxV⟩ : V) ∈ U := by
        change (⟨x, hxV⟩ : V) ∈ SectionOpens.isoOpen (restrictSection V.ι (s i))
        rw [isoOpen_restrictSection]
        exact hx
      exact ⟨⟨⟨x, hxV⟩, hxU⟩, rfl⟩
  obtain ⟨haf, hgen⟩ := section_chart_generators_frame k s hs i φ hr e hnorm
  refine ⟨haf, ?_⟩
  have hk : φ.appTop.hom.comp k = U.ι.appTop.hom.comp (V.ι.appTop.hom.comp k) := by
    rw [show φ.appTop = V.ι.appTop ≫ U.ι.appTop from Scheme.Hom.comp_appTop _ _,
      CommRingCat.hom_comp, RingHom.comp_assoc]
  rw [hk] at hgen
  simpa only [hc] using hgen
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 268: OAI.AlgebraicGeometry.Seshadri.Projective.QuarticSubsystem
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Geometry
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] {X : Scheme}
public abbrev QuarticIndex (σ : Type) := σ × σ × Option σ × Option σ
public def doublePointQuartics {M : X.Modules} (s : Option σ → (O X ⟶ M))
    (j : QuarticIndex σ) : O X ⟶ modulePow X M 4 :=
  quarticSection (s (some j.1)) (s (some j.2.1)) (s j.2.2.1) (s j.2.2.2)
lemma doublePointQuartics_pure {M : X.Modules} (s : Option σ → (O X ⟶ M)) (i : σ) :
    doublePointQuartics s (i,i,some i,some i) = powerSection (s (some i)) 4 :=
  quarticSection_pure _
public def centeredOpen {M : X.Modules} (s : Option σ → (O X ⟶ M)) : X.Opens :=
  ⨆ i : σ, SectionOpens.isoOpen (s (some i))
lemma restricted_centered_cover {M : X.Modules} (s : Option σ → (O X ⟶ M)) :
    (⨆ i : σ, SectionOpens.isoOpen (restrictSection (centeredOpen s).ι (s (some i)))) = ⊤ := by
  simp_rw [isoOpen_restrictSection]
  rw [← Scheme.Hom.preimage_iSup]
  exact Scheme.Opens.ι_preimage_self _
lemma doublePointQuartics_cover {M : X.Modules} (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i : σ, SectionOpens.isoOpen (s (some i))) = ⊤) :
    (⨆ j, SectionOpens.isoOpen (doublePointQuartics s j)) = ⊤ := by
  apply top_unique
  rw [← hs]
  apply iSup_le
  intro i
  calc
    SectionOpens.isoOpen (s (some i)) ≤ SectionOpens.isoOpen (powerSection (s (some i)) 4) := sectionOpen_le_powerSection _ _
    _ = SectionOpens.isoOpen (doublePointQuartics s (i,i,some i,some i)) := by
      exact congrArg SectionOpens.isoOpen (doublePointQuartics_pure s i).symm
    _ ≤ (⨆ j : QuarticIndex σ, SectionOpens.isoOpen (doublePointQuartics s j)) :=
      le_iSup (fun j : QuarticIndex σ => SectionOpens.isoOpen (doublePointQuartics s j)) (i,i,some i,some i)
lemma sectionFrameOn_self_coefficient {M : X.Modules} (s t : O X ⟶ M) :
    coefficient (sectionFrameOn s (SectionOpens.isoOpen s) le_rfl)
      (restrictSection (SectionOpens.isoOpen s).ι t) =
    coefficient (sectionFrame s) (restrictSection (SectionOpens.isoOpen s).ι t) := by
  simpa only [Scheme.homOfLE_rfl, Scheme.Hom.id_appTop, CommRingCat.id_apply] using
    sectionFrameOn_coefficient s t (SectionOpens.isoOpen s) le_rfl
theorem doublePointQuartics_local_coordinates {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] :
    let V := centeredOpen s
    let t (j : Option σ) := restrictSection V.ι (s j)
    let q := doublePointQuartics t
    let hq := doublePointQuartics_cover t (restricted_centered_cover s)
    ∀ x : V, ∃ j : QuarticIndex σ, ∃ U : V.toScheme.affineOpens, x ∈ U.1 ∧
      ∃ φ : PolyChart (R := K) j →+* Γ(V.toScheme, U.1), Function.Surjective φ ∧
        Spec.map (CommRingCat.ofHom φ) ≫
          Proj.awayι (PolyGrade K (QuarticIndex σ)) (MvPolynomial.X j) (poly_X_mem j) (by decide) =
            U.2.fromSpec ≫ sectionsMorphism (V.ι.appTop.hom.comp k) q hq := by
  let V := centeredOpen s
  let t (j : Option σ) := restrictSection V.ι (s j)
  let q := doublePointQuartics t
  let hq := doublePointQuartics_cover t (restricted_centered_cover s)
  dsimp only
  intro x
  have hx : x ∈ ⨆ i : σ, SectionOpens.isoOpen (t (some i)) := by
    rw [show (⨆ i : σ, SectionOpens.isoOpen (t (some i))) = ⊤ from restricted_centered_cover s]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let U := SectionOpens.isoOpen (t (some i))
  obtain ⟨hU, hgen⟩ := restricted_chart_generators k s hs V (some i) (by
    exact le_iSup (fun j : σ => SectionOpens.isoOpen (s (some j))) i)
  have hU' : IsAffineOpen U := hU
  let A : V.toScheme.affineOpens := ⟨U, hU'⟩
  have hg : Function.Surjective (eval₂Hom (U.ι.appTop.hom.comp (V.ι.appTop.hom.comp k))
      (fun j => coefficient (sectionFrameOn (t (some i)) U le_rfl) (restrictSection U.ι (t j)))) := by
    have hr : (fun j => coefficient (sectionFrameOn (t (some i)) U le_rfl)
        (restrictSection U.ι (t j))) = (fun j => coefficient (sectionFrame (t (some i)))
        (restrictSection U.ι (t j))) := funext (fun j => sectionFrameOn_self_coefficient _ _)
    rw [hr]
    exact hgen
  have hquart := quartic_generators (V.ι.appTop.hom.comp k) t i U le_rfl hg
  let j : QuarticIndex σ := (i,i,some i,some i)
  have hj : U ≤ SectionOpens.isoOpen (q j) := by
    rw [show q j = powerSection (t (some i)) 4 from doublePointQuartics_pure t i]
    exact sectionOpen_le_powerSection _ _
  have hquart' : Function.Surjective (eval₂Hom (U.ι.appTop.hom.comp (V.ι.appTop.hom.comp k))
      (fun l => coefficient (sectionFrameOn (q j) U hj) (restrictSection U.ι (q l)))) := by
    simpa only [q, j, doublePointQuartics_pure, doublePointQuartics] using hquart
  obtain ⟨φ, hφ, heq⟩ := sections_local_coordinates (V.ι.appTop.hom.comp k) q hq j A hj hquart'
  exact ⟨j, A, hi, φ, hφ, heq⟩
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 269: OAI.AlgebraicGeometry.Seshadri.Projective.GlobalQuartic
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.IdealPullback
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme}
public def augmentedQuartics {M : X.Modules} (s : Option σ → (O X ⟶ M)) :
    Option (QuarticIndex σ) → (O X ⟶ modulePow X M 4)
  | none => powerSection (s none) 4
  | some j => doublePointQuartics s j
omit [Fintype σ] in
lemma augmentedQuartics_cover {M : X.Modules} (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) :
    (⨆ j, SectionOpens.isoOpen (augmentedQuartics s j)) = ⊤ := by
  apply top_unique
  rw [← hs]
  apply iSup_le
  intro i
  cases i with
  | none =>
    exact (sectionOpen_le_powerSection (s none) 4).trans
      (le_iSup (fun j => SectionOpens.isoOpen (augmentedQuartics s j)) none)
  | some i =>
    calc
      SectionOpens.isoOpen (s (some i)) ≤ SectionOpens.isoOpen (powerSection (s (some i)) 4) :=
        sectionOpen_le_powerSection _ _
      _ = SectionOpens.isoOpen (augmentedQuartics s (some (i,i,some i,some i))) := by
        exact congrArg SectionOpens.isoOpen (doublePointQuartics_pure s i).symm
      _ ≤ _ := le_iSup (fun j => SectionOpens.isoOpen (augmentedQuartics s j)) _
omit [Fintype σ] in
lemma restrict_doublePointQuartic {M : X.Modules} (s : Option σ → (O X ⟶ M))
    (U : X.Opens) (j : QuarticIndex σ) :
    restrictSection U.ι (doublePointQuartics s j) =
      (powerRestrictionUnit U 4).hom ≫
        doublePointQuartics (fun i => restrictSection U.ι (s i)) j ≫
          (modulePowRestrict U M 4).inv := by
  have restriction_factor : restrictSection U.ι (doublePointQuartics s j) ≫
      (modulePowRestrict U M 4).hom = (powerRestrictionUnit U 4).hom ≫
        doublePointQuartics (fun index => restrictSection U.ι (s index)) j := by
    change restrictSection U.ι (mixedPowerSection 4 _) ≫ _ = _
    exact restrictMixedPowerSection_factor U 4 _
  exact ((modulePowRestrict U M 4).eq_comp_inv.mpr restriction_factor).trans
    (Category.assoc _ _ _)
lemma sectionCombination_extend_zero {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (q : Option σ → (O X ⟶ M)) (v : σ → K) :
    sectionCombination k q (fun j => j.elim 0 v) = sectionCombination k (q ∘ some) v := by
  classical
  rw [sectionCombination, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, map_zero, scalarEnd_zero,
    Limits.zero_comp, zero_add, sectionCombination, Function.comp_apply]
public def doublePointQuarticIdeal {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : QuarticIndex σ → K) : X.IdealSheafData :=
  sectionIdeal k (augmentedQuartics s) (augmentedQuartics_cover s hs) (fun j => j.elim 0 v)
lemma doublePointQuarticIdeal_restrict {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : QuarticIndex σ → K) :
    let V := centeredOpen s
    let t := fun i => restrictSection V.ι (s i)
    (doublePointQuarticIdeal k s hs v).comap V.ι =
      sectionIdeal (V.ι.appTop.hom.comp k) (doublePointQuartics t)
        (doublePointQuartics_cover t (restricted_centered_cover s)) v := by
  let V := centeredOpen s
  let t := fun i => restrictSection V.ι (s i)
  let q := doublePointQuartics t
  let hq := doublePointQuartics_cover t (restricted_centered_cover s)
  let a := powerRestrictionUnit V 4
  let e := (modulePowRestrict V M 4).symm
  let raw := fun j => a.hom ≫ q j ≫ e.hom
  have hr (j : QuarticIndex σ) : raw j = restrictSection V.ι (doublePointQuartics s j) :=
    (restrict_doublePointQuartic s V j).symm
  dsimp only
  rw [doublePointQuarticIdeal, sectionIdeal_restrict]
  calc
    _ = sectionIdeal (V.ι.appTop.hom.comp k) raw (twistedSections_cover a e q hq) v := by
      apply sectionIdeal_eq_of_combination
      rw [sectionCombination_extend_zero]
      congr 1
      exact funext (fun j => (hr j).symm)
    _ = _ := sectionIdeal_twist (V.ι.appTop.hom.comp k) a e q hq v
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 270: OAI.AlgebraicGeometry.Seshadri.Geometry.LocalCoordinateAtlas
section
noncomputable section
section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open MaximalSeshadri.Projective MaximalSeshadri.AlgebraicJets
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme} {σ : Type}
theorem etale_chart_of_affine_coordinates [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K σ))
    (hbase : h ≫ projectiveToSpec = g)
    (i : σ) (V : X.affineOpens)
    (φ : PolyChart (R := K) i →+* Γ(X, V.1)) (hsurj : Function.Surjective φ)
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        V.2.fromSpec ≫ h)
    (W : X.Opens) (x : X) (hxW : x ∈ W) (hxV : x ∈ V.1) :
    ∃ C : EtaleProjectiveChart g h, x ∈ C.U.1 ∧ C.U.1 ≤ W ∧ C.coord = i := by
  classical
  obtain ⟨U, hxU, hUW, hstd⟩ := exists_standard_smooth_affine_inside g 2
    (W ⊓ V.1) x ⟨hxW, hxV⟩
  have e : U.1 ≤ V.1 := hUW.trans inf_le_right
  let : Nonempty V.1 := ⟨⟨x, hxV⟩⟩
  let : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  let : Algebra K Γ(X, V.1) := (openScalars g V.1).toAlgebra
  let : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
  let r : Γ(X, V.1) →+* Γ(X, U.1) := (X.presheaf.map (homOfLE e).op).hom
  let : Algebra Γ(X, V.1) Γ(X, U.1) := r.toAlgebra
  let : IsScalarTower K Γ(X, V.1) Γ(X, U.1) :=
    IsScalarTower.of_algebraMap_eq' (openScalars_restrict g e).symm
  let : Algebra.Etale Γ(X, V.1) Γ(X, U.1) := affine_restriction_etale U V e
  have hconst := projective_affine_constants h g hbase V (spec_openScalars g V) i φ hφ
  have hspan := differentials_span_projective_chart i φ hsurj hconst
  have hs := differentials_span_of_formallyEtale (T := Γ(X, U.1))
    (fun j : ChartVariables i => -φ (chartCoordinate i j.1)) hspan
  let φU := r.comp φ
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 K Γ(X, U.1) := hstd
  let p : PrimeSpectrum Γ(X, U.1) := U.2.isoSpec.hom ⟨x, hxU⟩
  obtain ⟨f, hfp, κ, hκ, a, hcard, het⟩ := exists_local_etale_from_spanning 2
    (fun j : ChartVariables i => -φU (chartCoordinate i j.1))
    (by simpa only [φU, RingHom.comp_apply, map_neg, RingHom.algebraMap_toAlgebra] using hs) p.asIdeal
  let T : X.affineOpens := ⟨X.basicOpen f, U.2.basicOpen f⟩
  have hxf : x ∈ T.1 := by
    have hp : U.2.fromSpec p = x := by
      change (U.2.isoSpec.hom ≫ U.2.fromSpec) ⟨x, hxU⟩ = x
      rw [U.2.isoSpec_hom_fromSpec]
      rfl
    have hm : p ∈ PrimeSpectrum.basicOpen f := hfp
    rw [← U.2.fromSpec_preimage_basicOpen f] at hm
    change U.2.fromSpec p ∈ X.basicOpen f at hm
    rwa [hp] at hm
  let r' : Γ(X, U.1) →+* Γ(X, T.1) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  let : Algebra K Γ(X, T.1) := (openScalars g T.1).toAlgebra
  let : IsScalarTower K Γ(X, U.1) Γ(X, T.1) :=
    IsScalarTower.of_algebraMap_eq' (openScalars_restrict g (X.basicOpen_le f)).symm
  let : IsLocalization.Away f Γ(X, T.1) := U.2.isLocalization_basicOpen f
  let ρ := (IsLocalization.algEquiv (Submonoid.powers f)
    (Localization.Away f) Γ(X, T.1)).restrictScalars K
  have het' := etale_aeval_equiv ρ _ het
  let φT := r'.comp φU
  have hφU := restrict_projective_factor h U V e i φ hφ
  refine ⟨{ U := T
            coord := i
            nonempty := ⟨⟨x, hxf⟩⟩
            φ := φT
            factor := restrict_projective_factor h T U (X.basicOpen_le f) i φU hφU
            κ := κ
            finite := hκ
            a := a
            card := hcard
            etale := ?_ }, hxf,
      (X.basicOpen_le f).trans (hUW.trans inf_le_left), rfl⟩
  convert het' using 1
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) =
      MvPolynomial.aeval _ (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
    rfl
  · intro k
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X k) =
      MvPolynomial.aeval _ (MvPolynomial.X k)
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    change -r' (φU (chartCoordinate i (a k).1)) =
      ρ (algebraMap Γ(X, U.1) (Localization.Away f) (-φU (chartCoordinate i (a k).1)))
    rw [← map_neg]
    exact ((IsLocalization.algEquiv (Submonoid.powers f)
      (Localization.Away f) Γ(X, T.1)).commutes
      (-φU (chartCoordinate i (a k).1))).symm
theorem finite_atlas_of_local_coordinates [IsIntegral X] [CompactSpace X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K σ))
    (hbase : h ≫ projectiveToSpec = g)
    (hlocal : ∀ x : X, ∃ i : σ, ∃ V : X.affineOpens, x ∈ V.1 ∧
      ∃ φ : PolyChart (R := K) i →+* Γ(X, V.1), Function.Surjective φ ∧
        Spec.map (CommRingCat.ofHom φ) ≫
          Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
            V.2.fromSpec ≫ h) :
    Nonempty (OverlappingEtaleProjectiveAtlas g h) := by
  classical
  have hchart (W : X.Opens) (x : X) (hxW : x ∈ W) :
      ∃ C : EtaleProjectiveChart g h, x ∈ C.U.1 ∧ C.U.1 ≤ W := by
    obtain ⟨i, V, hxV, φ, hsurj, hφ⟩ := hlocal x
    obtain ⟨C, hxC, hCW, _⟩ :=
      etale_chart_of_affine_coordinates g h hbase i V φ hsurj hφ W x hxW hxV
    exact ⟨C, hxC, hCW⟩
  choose C hC using (fun x : X => hchart ⊤ x
    (show x ∈ (⊤ : X.Opens) from trivial))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ((C x).U.1 : Set X))
    (fun x => (C x).U.1.isOpen) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, (hC x).1⟩)
  have hcover : ∀ x : X, ∃ j : s, x ∈ (C j.1).U.1 := by
    intro x
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨j, hj⟩, hx⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨j₀, _⟩ := hcover x₀
  have hov (j : s) : ∃ D : EtaleProjectiveChart g h,
      D.U.1 ≤ (C j₀.1).U.1 ∧ D.U.1 ≤ (C j.1).U.1 := by
    have hne (k : s) : ((C k.1).U.1 : Set X).Nonempty :=
      Set.nonempty_coe_sort.mp (C k.1).nonempty
    obtain ⟨x, hx₀, hx⟩ := nonempty_preirreducible_inter
      (C j₀.1).U.1.isOpen (C j.1).U.1.isOpen (hne j₀) (hne j)
    obtain ⟨D, _, hD⟩ := hchart
      ((C j₀.1).U.1 ⊓ (C j.1).U.1) x ⟨hx₀, hx⟩
    exact ⟨D, hD.trans inf_le_left, hD.trans inf_le_right⟩
  choose D hD₀ hD using hov
  refine ⟨{ ι := s ⊕ s
            finite := inferInstance
            chart := Sum.elim (fun j => C j.1) D
            cover := ?_
            base := Sum.inl j₀
            overlap := fun j => Sum.inr (Sum.elim id id j)
            left := ?_
            right := ?_ }⟩
  · intro x
    obtain ⟨j, hj⟩ := hcover x
    exact ⟨Sum.inl j, hj⟩
  · intro j
    cases j with
    | inl j => exact hD₀ j
    | inr j => exact hD₀ j
  · intro j
    cases j with
    | inl j => exact hD j
    | inr j => exact le_rfl
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
end
section -- MOD 271: OAI.AlgebraicGeometry.Seshadri.Projective.LocalBertiniSection
section
noncomputable section
section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.BertiniIntegral MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem exists_smooth_integral_cartier_section_of_local_coordinates
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    {n : ℕ} (X : Scheme) [IsIntegral X] [CompactSpace X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (M : X.Modules) (k : K →+* Γ(X, ⊤))
    (s : Option (Fin n) → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (h : X ⟶ Proj (PolyGrade K (Option (Fin n))))
    (hh : h = sectionsMorphism k s hs)
    (hbase : h ≫ projectiveToSpec = g)
    (hlocal : ∀ x : X, ∃ i : Option (Fin n), ∃ V : X.affineOpens, x ∈ V.1 ∧
      ∃ φ : PolyChart (R := K) i →+* Γ(X, V.1), Function.Surjective φ ∧
        Spec.map (CommRingCat.ofHom φ) ≫
          Proj.awayι (PolyGrade K (Option (Fin n))) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
            V.2.fromSpec ≫ h)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (projectiveHyperplane h t).subscheme ∧
      Smooth ((projectiveHyperplane h t).subschemeι ≫ g) ∧
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X, U.1),
        IsRegular r ∧ (projectiveHyperplane h t).ideal U = Ideal.span {r} ∧
        ∃ e : M.restrict U.1.ι ≅ O U.1.toScheme,
          U.1.topIso.hom (coefficient e (restrictSection U.1.ι
            (sectionCombination k s t))) = r := by
  classical
  let A := Classical.choice (finite_atlas_of_local_coordinates g h hbase hlocal)
  let C := A.chart
  let : Finite A.ι := A.finite
  let : ∀ j, Nonempty (C j).U.1 := fun j => (C j).nonempty
  let : ∀ j, IsDomain Γ(X, (C j).U.1) := fun j => inferInstance
  let : ∀ j, Algebra K Γ(X, (C j).U.1) :=
    fun j => (openScalars g (C j).U.1).toAlgebra
  let : ∀ j, Finite (C j).κ := fun j => (C j).finite
  let : ∀ j, Algebra (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (MvPolynomial.eval₂Hom (openScalars g (C j).U.1)
      (fun k => -(C j).φ (chartCoordinate (C j).coord ((C j).a k).1))).toAlgebra
  let : ∀ j, IsScalarTower K (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) := by
    intro j
    apply IsScalarTower.of_algebraMap_eq'
    ext k
    exact (MvPolynomial.eval₂Hom_C _ _ k).symm
  let : ∀ j, Algebra.Etale (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (C j).etale
  let : ∀ j, Algebra.FiniteType K Γ(X, (C j).U.1) := fun j =>
    Algebra.FiniteType.trans (R := K) (S := MvPolynomial (C j).κ K)
      (A := Γ(X, (C j).U.1)) inferInstance inferInstance
  let : Fintype A.ι := Fintype.ofFinite _
  let ψ (j : A.ι) : Γ(X, (C j).U.1) →ₐ[K] K :=
    Classical.choice (exists_point_finite_type (K := K) (R := Γ(X, (C j).U.1)))
  let v (j : A.ι) (k : Option (Fin n)) : K :=
    ψ j ((C j).φ (chartCoordinate (C j).coord k))
  let P (j : A.ι) : MvPolynomial (Option (Fin n)) K := linearEquation (v j)
  have hP (j : A.ι) : P j ≠ 0 :=
    linearEquation_ne_zero (v j) (C j).coord (by
      simp [v, chartCoordinate_self])
  let Q := q * ∏ j, P j
  have hQ : Q ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun j _ => hP j))
  let δ (j : A.ι) : Fin n ≃ ChartVariables (C j).coord :=
    Equiv.optionSubtype (C j).coord ⟨Equiv.swap none (C j).coord, by simp⟩
  let e (j : A.ι) : Option (Fin n) ≃ Option (Fin n) :=
    ((Equiv.optionSubtype (C j).coord).symm (δ j)).1
  have hp (j : A.ι) : ∃ a b : (C j).κ, a ≠ b := by
    let : Fintype (C j).κ := Fintype.ofFinite _
    have hcard : Fintype.card (C j).κ = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact (C j).card
    let : Nontrivial (C j).κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne _
  choose a b hab using hp
  have hc : ∀ j, ∀ c, (C j).φ (chartConstants (C j).coord c) =
      openScalars g (C j).U.1 c := fun j =>
    projective_affine_constants h g hbase (C j).U (spec_openScalars g (C j).U)
      _ (C j).φ (C j).factor
  obtain ⟨t, ht, hI, hS, heq⟩ :=
    smooth_integral_hyperplane_of_etale_atlas_with_equations X g h hbase
    (fun j => (C j).U) A.cover (fun j => spec_openScalars g (C j).U)
    e (fun j => (C j).φ) (fun j => (C j).factor) (fun j => (C j).κ)
    (fun j => (δ j).symm ((C j).a (a j)))
    (fun j => (δ j).symm ((C j).a (b j))) a b hab
    (by
      intro j
      change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (a j)))).1) =
        MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (a j))
      rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X'])
    (by
      intro j
      change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (b j)))).1) =
        MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (b j))
      rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X'])
    A.base A.overlap A.left A.right Q hQ
  have htq : MvPolynomial.aeval t q ≠ 0 :=
    (mul_ne_zero_iff.mp (by simpa only [Q, map_mul] using ht)).1
  have htP (j : A.ι) : MvPolynomial.aeval t (P j) ≠ 0 := by
    have hh := (mul_ne_zero_iff.mp (by simpa only [Q, map_mul] using ht)).2
    rw [map_prod] at hh
    exact Finset.prod_ne_zero_iff.mp hh j (Finset.mem_univ j)
  refine ⟨t, htq, hI, hS, fun x => ?_⟩
  obtain ⟨j, hj⟩ := A.cover x
  let r : Γ(X, (C j).U.1) := ∑ k, (C j).φ (chartConstants (C j).coord (t k)) *
    (C j).φ (chartCoordinate (C j).coord k)
  have hψr : ψ j r = MvPolynomial.aeval t (P j) := by
    simp only [r, map_sum, map_mul, hc, P, linearEquation, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    apply Finset.sum_congr rfl
    intro k hk
    have hh : ψ j (openScalars g (C j).U.1 (t k)) = t k := (ψ j).commutes _
    rw [hh, mul_comm]
    rfl
  have hr : r ≠ 0 := by
    intro hz
    apply htP j
    rw [← hψr, hz, map_zero]
  obtain ⟨e, he⟩ := sectionsMorphism_affine_equation k s hs (C j).U
    (C j).coord (C j).φ (by simpa only [← hh] using (C j).factor)
  exact ⟨(C j).U, hj, r, isRegular_iff_ne_zero.mpr hr, heq j, e, he t⟩
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
end
section -- MOD 272: OAI.AlgebraicGeometry.Seshadri.Projective.QuarticReindex
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Geometry
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ τ : Type} [CommRing K] {X : Scheme}
lemma sections_cover_reindex {M : X.Modules} (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (e : τ ≃ σ) :
    (⨆ i, SectionOpens.isoOpen (s (e i))) = ⊤ := by
  apply le_antisymm le_top
  rw [← hs]
  refine iSup_le (fun i => ?_)
  obtain ⟨j, rfl⟩ := e.surjective i
  exact le_iSup (fun j : τ => SectionOpens.isoOpen (s (e j))) j
theorem doublePointQuartics_reindexed_local_coordinates {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] (e : τ ≃ QuarticIndex σ) :
    let V := centeredOpen s
    let t (j : Option σ) := restrictSection V.ι (s j)
    let q := doublePointQuartics t
    let hq := sections_cover_reindex q (doublePointQuartics_cover t (restricted_centered_cover s)) e
    ∀ x : V, ∃ j : τ, ∃ U : V.toScheme.affineOpens, x ∈ U.1 ∧
      ∃ φ : PolyChart (R := K) j →+* Γ(V.toScheme, U.1), Function.Surjective φ ∧
        Spec.map (CommRingCat.ofHom φ) ≫
          Proj.awayι (PolyGrade K τ) (MvPolynomial.X j) (poly_X_mem j) (by decide) =
            U.2.fromSpec ≫ sectionsMorphism (V.ι.appTop.hom.comp k) (q ∘ e) hq := by
  intro V t q hq x
  have hx : x ∈ ⨆ i : σ, SectionOpens.isoOpen (t (some i)) := by
    rw [show (⨆ i : σ, SectionOpens.isoOpen (t (some i))) = ⊤ from restricted_centered_cover s]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let U := SectionOpens.isoOpen (t (some i))
  obtain ⟨hU, hgen⟩ := restricted_chart_generators k s hs V (some i) (by
    exact le_iSup (fun j : σ => SectionOpens.isoOpen (s (some j))) i)
  have hU' : IsAffineOpen U := hU
  let A : V.toScheme.affineOpens := ⟨U, hU'⟩
  have hg : Function.Surjective (eval₂Hom (U.ι.appTop.hom.comp (V.ι.appTop.hom.comp k))
      (fun j => coefficient (sectionFrameOn (t (some i)) U le_rfl) (restrictSection U.ι (t j)))) := by
    have hr : (fun j => coefficient (sectionFrameOn (t (some i)) U le_rfl)
        (restrictSection U.ι (t j))) = (fun j => coefficient (sectionFrame (t (some i)))
        (restrictSection U.ι (t j))) := funext (fun j => sectionFrameOn_self_coefficient _ _)
    rw [hr]
    exact hgen
  have hquart := quartic_generators (V.ι.appTop.hom.comp k) t i U le_rfl hg
  let j := e.symm (i,i,some i,some i)
  have hjq : q (e j) = powerSection (t (some i)) 4 := by
    exact (congrArg q (e.apply_symm_apply (i, i, some i, some i))).trans
      (doublePointQuartics_pure t i)
  have hj : U ≤ SectionOpens.isoOpen (q (e j)) := by
    rw [hjq]
    exact sectionOpen_le_powerSection _ _
  have hquart' : Function.Surjective (eval₂Hom (U.ι.appTop.hom.comp (V.ι.appTop.hom.comp k))
      (fun l => coefficient (sectionFrameOn (q (e j)) U hj) (restrictSection U.ι (q l)))) := by
    simpa only [hjq, q, doublePointQuartics] using hquart
  have hre := eval₂_surjective_reindex
    (U.ι.appTop.hom.comp (V.ι.appTop.hom.comp k))
    (fun index => coefficient (sectionFrameOn (q (e j)) U hj)
      (restrictSection U.ι (q index))) e hquart'
  obtain ⟨φ, hφ, heq⟩ := sections_local_coordinates (V.ι.appTop.hom.comp k) (q ∘ e) hq j A hj hre
  exact ⟨j, A, hi, φ, hφ, heq⟩
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 273: OAI.AlgebraicGeometry.Seshadri.Projective.QuarticBertini
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.BertiniIntegral
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
theorem doublePointQuartics_bertini {X : Scheme} {M : X.Modules}
    (g : X ⟶ Spec (CommRingCat.of K))
    (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)]
    {n : ℕ} (e : Option (Fin n) ≃ QuarticIndex σ)
    [IsIntegral (centeredOpen s).toScheme] [CompactSpace (centeredOpen s)]
    [SmoothOfRelativeDimension 2 ((centeredOpen s).ι ≫ g)]
    (P : MvPolynomial (Option (Fin n)) K) (hP : P ≠ 0) :
    let k := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    let V := centeredOpen s
    let t (j : Option σ) := restrictSection V.ι (s j)
    let q := (doublePointQuartics t) ∘ e
    let hq := sections_cover_reindex _ (doublePointQuartics_cover t (restricted_centered_cover s)) e
    let h := sectionsMorphism (V.ι.appTop.hom.comp k) q hq
    ∃ v : Option (Fin n) → K, MvPolynomial.aeval v P ≠ 0 ∧
      IsIntegral (projectiveHyperplane h v).subscheme ∧
      Smooth ((projectiveHyperplane h v).subschemeι ≫ V.ι ≫ g) ∧
      ∀ x : V, ∃ U : V.toScheme.affineOpens, x ∈ U.1 ∧
        ∃ f : Γ(V.toScheme, U.1), IsRegular f ∧
          (projectiveHyperplane h v).ideal U = Ideal.span {f} ∧
          ∃ b : (modulePow V.toScheme (M.restrict V.ι) 4).restrict U.1.ι ≅ O U.1.toScheme,
            U.1.topIso.hom (coefficient b (restrictSection U.1.ι
              (sectionCombination (V.ι.appTop.hom.comp k) q v))) = f := by
  let k := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let V := centeredOpen s
  let t (j : Option σ) := restrictSection V.ι (s j)
  let q := (doublePointQuartics t) ∘ e
  let hq := sections_cover_reindex _ (doublePointQuartics_cover t (restricted_centered_cover s)) e
  let h := sectionsMorphism (V.ι.appTop.hom.comp k) q hq
  have hbase : h ≫ projectiveToSpec = V.ι ≫ g := by
    change h ≫ projectiveBase = _
    rw [sectionsMorphism_over]
    have hk : V.ι.appTop.hom.comp k = (V.ι ≫ g).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom := by
      simp only [k, RingHom.comp_assoc, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
    rw [hk, toSpec_scalarMap]
  obtain ⟨v, hv, hi, hsm, heq⟩ :=
    MaximalSeshadri.ProjectiveBertini.exists_smooth_integral_cartier_section_of_local_coordinates
      V.toScheme (V.ι ≫ g) (modulePow V.toScheme (M.restrict V.ι) 4)
      (V.ι.appTop.hom.comp k) q hq h rfl hbase
      (doublePointQuartics_reindexed_local_coordinates k s hs e) P hP
  refine ⟨v, hv, hi, ?_, ?_⟩
  · exact hsm
  · exact heq
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 274: OAI.AlgebraicGeometry.Seshadri.Projective.QuarticIdealBertini
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.IdealPullback MaximalSeshadri.BertiniIntegral
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ τ : Type} [Field K] [Fintype σ] {X : Scheme}
lemma sectionIdeal_eq_of_local_equations {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) (J : X.IdealSheafData)
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : Γ(X, U.1), J.ideal U = Ideal.span {f} ∧
        ∃ b : M.restrict U.1.ι ≅ O U.1.toScheme,
          U.1.topIso.hom (coefficient b (restrictSection U.1.ι
            (sectionCombination k s v))) = f) :
    sectionIdeal k s hs v = J := by
  apply idealSheaf_ext_local
  intro x
  obtain ⟨U, hx, f, hf, b, hb⟩ := h x
  exact ⟨U, hx, (sectionIdeal_on_any_frame k s hs v U b).trans (by rw [hb, hf])⟩
lemma sectionCombination_reindex [Fintype τ] {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (v : τ → K) (e : τ ≃ σ) :
    sectionCombination k (s ∘ e) v = sectionCombination k s (v ∘ e.symm) := by
  classical
  unfold sectionCombination
  apply Fintype.sum_equiv e
  intro i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
lemma sectionIdeal_reindex [Fintype τ] {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : τ → K) (e : τ ≃ σ) :
    sectionIdeal k (s ∘ e) (sections_cover_reindex s hs e) v =
      sectionIdeal k s hs (v ∘ e.symm) :=
  sectionIdeal_eq_of_combination k _ _ _ _ _ _ (sectionCombination_reindex k s v e)
theorem exists_global_quartic_smooth_integral_away
    [CharZero K] [IsAlgClosed K] [Uncountable K] {M : X.Modules}
    (g : X ⟶ Spec (CommRingCat.of K))
    (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)]
    {n : ℕ} (e : Option (Fin n) ≃ QuarticIndex σ)
    [IsIntegral (centeredOpen s).toScheme] [CompactSpace (centeredOpen s)]
    [SmoothOfRelativeDimension 2 ((centeredOpen s).ι ≫ g)]
    (P : MvPolynomial (Option (Fin n)) K) (hP : P ≠ 0) :
    let k := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    let V := centeredOpen s
    ∃ v : Option (Fin n) → K, MvPolynomial.aeval v P ≠ 0 ∧
      let J := (doublePointQuarticIdeal k s hs (v ∘ e.symm)).comap V.ι
      IsIntegral J.subscheme ∧ Smooth (J.subschemeι ≫ V.ι ≫ g) := by
  let k := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let V := centeredOpen s
  let t := fun i => restrictSection V.ι (s i)
  let q := doublePointQuartics t
  let hq := doublePointQuartics_cover t (restricted_centered_cover s)
  let h := sectionsMorphism (V.ι.appTop.hom.comp k) (q ∘ e)
    (sections_cover_reindex q hq e)
  obtain ⟨v, hv, hi, hsm, heq⟩ := doublePointQuartics_bertini g s hs e P hP
  have hid : sectionIdeal (V.ι.appTop.hom.comp k) (q ∘ e)
      (sections_cover_reindex q hq e) v = projectiveHyperplane h v := by
    apply sectionIdeal_eq_of_local_equations
    intro x
    obtain ⟨U, hx, f, _, hf, b, hb⟩ := heq x
    exact ⟨U, hx, f, hf, b, hb⟩
  have hext : (doublePointQuarticIdeal k s hs (v ∘ e.symm)).comap V.ι =
      projectiveHyperplane h v := by
    rw [doublePointQuarticIdeal_restrict, ← sectionIdeal_reindex _ q hq v e]
    exact hid
  refine ⟨v, hv, ?_⟩
  dsimp only
  rw [hext]
  exact ⟨hi, hsm⟩
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 275: OAI.AlgebraicGeometry.Seshadri.Divisors.CoprimeDivisor
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.BertiniIntegral
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.coprime_integral_section (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (a : ℕ) (ha : 0 < a) :
    ∃ b : ℕ, 0 < b ∧ Nat.Coprime a b ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (L.pow b).sheaf,
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ v : Option (Fin N) → ℂ,
        let k := S.structureMap.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        sectionCombination k s v ≠ 0 ∧ IsIntegral (sectionIdeal k s hs v).subscheme ∧
          topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1 := by
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨b,hb,hcop,N,s,hs,hc⟩ := S.coprime_embedding_option L hL a ha
  let := hc
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let h := sectionsMorphism k s hs
  have hbase : h ≫ projectiveToSpec = S.structureMap := by
    change _ ≫ projectiveBase = _
    exact (sectionsMorphism_over k s hs).trans (toSpec_scalarMap S.structureMap)
  obtain ⟨v,-,hi,-,heq⟩ :=
    MaximalSeshadri.ProjectiveBertini.exists_smooth_integral_cartier_section
      S.scheme S.structureMap (L.pow b).sheaf k s hs h rfl hbase 1 one_ne_zero
  have he : sectionIdeal k s hs v = projectiveHyperplane h v := by
    apply sectionIdeal_eq_of_local_equations k s hs v
    intro x
    obtain ⟨U,hx,f,-,hI,e,he⟩ := heq x
    exact ⟨U,hx,f,hI,e,he⟩
  have hne : sectionCombination k s v ≠ 0 := by
    obtain ⟨x⟩ : Nonempty S.scheme := inferInstance
    obtain ⟨U,hx,f,hf,-,e,hef⟩ := heq x
    let : Nonempty U.1 := ⟨⟨x,hx⟩⟩
    intro hz
    have hf' : f ≠ 0 := isRegular_iff_ne_zero.mp hf
    apply hf'
    rw [hz,restrictSection_zero,coefficient_zero,map_zero] at hef
    exact hef.symm
  let : IsIntegral (sectionIdeal k s hs v).subscheme := he.symm ▸ hi
  exact ⟨b,hb,hcop,N,s,hs,v,hne,inferInstance,
    sectionIdeal_dimension_eq_one S.structureMap h hbase (L.pow b) k s hs v hne⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 276: OAI.AlgebraicGeometry.Seshadri.Intersection.AllCurveDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MaximalSeshadri.Projective MaximalSeshadri.Frames MaximalSeshadri.SectionOpens
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
variable {σ : Type} [Fintype σ]
variable (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
include hd a ha
theorem projective_curve_positive_bundle :
    ∃ (H : LineBundle X) (s : O X ⟶ H.sheaf) (x : X),
      x ∈ isoOpen s ∧ 0 < eulerCharacteristic p 1 H.sheaf - eulerCharacteristic p 1 (O X) := by
  let H : LineBundle X := ⟨A,fun x => by
    have hx : x ∈ ⨆ i, isoOpen (a i) := ha ▸ trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨isoOpen (a i),hi,⟨sectionFrame (a i)⟩⟩⟩
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hx : x ∈ ⨆ i, isoOpen (a i) := ha ▸ trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  have hne : a i ≠ 0 := section_ne_zero_of_mem_isoOpen H (a i) x hi
  refine ⟨H,a i,x,hi,projective_section_positive_degree p hd a ha H (a i) hne ?_⟩
  intro he
  have hA := (Proj.isAffineOpen_basicOpen (PolyGrade ℂ σ) _ (poly_X_mem i)
    (by decide)).preimage (sectionsMorphism (baseScalars p) a ha)
  rw [sectionsMorphism_preimage,he] at hA
  let : IsAffine (⊤ : X.Opens).toScheme := hA
  let : IsAffine X := .of_isIso X.topIso.inv
  have hdim := proper_affine_dimension_zero p
  rw [hd] at hdim
  norm_num at hdim
theorem projective_curve_tensor_euler_add (L M : LineBundle X) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) := by
  obtain ⟨H,s,x,hx,hpos⟩ := projective_curve_positive_bundle p hd a ha
  have hs := section_ne_zero_of_mem_isoOpen H s x hx
  obtain ⟨k,hk⟩ := exists_nat_gt (-eulerCharacteristic p 1 L.sheaf)
  let t : O X ⟶ (H.pow k).sheaf := powerSection s k
  have ht : t ≠ 0 := section_ne_zero_of_mem_isoOpen (H.pow k) t x
    (sectionOpen_le_powerSection s k hx)
  have he₀ := projective_section_tensor_euler_add p hd a ha (H.pow k) L t ht
  have hepow := projective_section_power_euler p hd a ha H s hs k
  have hpositive : 0 < eulerCharacteristic p 1 ((H.pow k).tensor L).sheaf := by
    have hk' : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    have hh : 1 ≤ eulerCharacteristic p 1 H.sheaf - eulerCharacteristic p 1 (O X) := hpos
    nlinarith
  obtain ⟨u,hu⟩ := positive_curve_euler_section p ((H.pow k).tensor L).sheaf hpositive
  have he₁ := projective_section_tensor_euler_add p hd a ha ((H.pow k).tensor L) M u hu
  have he₂ := projective_section_tensor_euler_add p hd a ha (H.pow k) (L.tensor M) t ht
  have e := eulerCharacteristic_iso p (lineTensorAssoc (H.pow k) L M) 1
  change eulerCharacteristic p 1 (((H.pow k).tensor L).tensor M).sheaf =
    eulerCharacteristic p 1 ((H.pow k).tensor (L.tensor M)).sheaf at e
  linarith
theorem projective_curve_power_euler (L : LineBundle X) (n : ℕ) :
    eulerCharacteristic p 1 (L.pow n).sheaf - eulerCharacteristic p 1 (O X) =
      (n : ℤ) * (eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X)) := by
  induction n with
  | zero => simp [LineBundle.pow,modulePow,O]
  | succ n ih =>
    have he := projective_curve_tensor_euler_add p hd a ha L (L.pow n)
    change eulerCharacteristic p 1 (L.pow (n+1)).sheaf -
      eulerCharacteristic p 1 (L.pow n).sheaf = _ at he
    push_cast
    nlinarith
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 277: OAI.AlgebraicGeometry.Seshadri.Intersection.IntegralCurveEuler
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem IntegralCurve.tensor_euler_add (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L M : LineBundle C.scheme) :
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (L.tensor M).sheaf -
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 M.sheaf =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1 L.sheaf -
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) := by
  obtain ⟨σ,hσ,B,a,ha,hc⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := hc
  exact projective_curve_tensor_euler_add (C.embedding ≫ S.structureMap)
    C.dimension a ha L M
theorem IntegralCurve.power_euler (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle C.scheme) (n : ℕ) :
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (L.pow n).sheaf -
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) =
      (n : ℤ) * (eulerCharacteristic (C.embedding ≫ S.structureMap) 1 L.sheaf -
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme)) := by
  obtain ⟨σ,hσ,B,a,ha,hc⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := hc
  exact projective_curve_power_euler (C.embedding ≫ S.structureMap)
    C.dimension a ha L n
theorem IntegralCurve.pullback_power_euler (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle S.scheme) (n : ℕ) :
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1
        ((L.pullback C.embedding).pow n).sheaf -
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) =
      (n : ℤ) * curveDegree S L C :=
  C.power_euler S A hA (L.pullback C.embedding) n
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 278: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorOpenSquare
section
namespace MaximalSeshadri.OpenBaseChange
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.TensorPure
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
lemma modules_comp_app {Z : Scheme.{0}} {M N P : Z.Modules} (a : M ⟶ N) (b : N ⟶ P)
    (W : Z.Opens) : (a ≫ b).app W = a.app W ≫ b.app W := rfl
lemma hom_app (M : X.Modules) (V : U.toScheme.Opens) :
    (hom f U M).app V = M.presheaf.map
      (eqToHom (image_morphismRestrict_preimage f U V)).op := by
  change ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι).unit.app M).app
    (f ⁻¹ᵁ (U.ι ''ᵁ V)) ≫
      ((rightSquare f U).hom.app (M.restrict (f ⁻¹ᵁ U).ι)).app (U.ι ''ᵁ V) ≫
      ((Scheme.Modules.restrictAdjunction U.ι).counit.app
        ((Scheme.Modules.pushforward (f ∣_ U)).obj (M.restrict (f ⁻¹ᵁ U).ι))).app V = _
  simp only [rightSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.restrictAdjunction_counit_app_app]
  simp only [modules_comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app]
  simp only [Scheme.Modules.pushforward_obj_presheaf_map, Scheme.Modules.restrict_map]
  dsimp only [Functor.comp_obj, Functor.id_obj, Scheme.Modules.pushforward_obj_obj,
    Scheme.Modules.restrict_obj, Scheme.Hom.comp_preimage]
  simp only [Category.id_comp, Category.comp_id]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
lemma tensor_pure (M N : X.Modules) (V : U.toScheme.Opens)
    (m : M.val.obj (op (f ⁻¹ᵁ (U.ι ''ᵁ V))))
    (n : N.val.obj (op (f ⁻¹ᵁ (U.ι ''ᵁ V)))) :
    (moduleTensorRestrict (f ⁻¹ᵁ U) M N).hom.app ((f ∣_ U) ⁻¹ᵁ V)
      ((hom f U (moduleTensor X M N)).app V
        (pure M N (f ⁻¹ᵁ (U.ι ''ᵁ V)) m n)) =
    pure (M.restrict (f ⁻¹ᵁ U).ι) (N.restrict (f ⁻¹ᵁ U).ι) ((f ∣_ U) ⁻¹ᵁ V)
      ((hom f U M).app V m) ((hom f U N).app V n) := by
  rw [hom_app, hom_app, hom_app]
  change (moduleTensorRestrict (f ⁻¹ᵁ U) M N).hom.app _
    ((moduleTensor X M N).val.map _ (pure M N _ m n)) = _
  exact (congrArg (fun t => (moduleTensorRestrict (f ⁻¹ᵁ U) M N).hom.app
    ((f ∣_ U) ⁻¹ᵁ V) t) (pure_restrict M N
      (eqToHom (image_morphismRestrict_preimage f U V)) m n)).trans
    (restrict_pure (f ⁻¹ᵁ U) M N ((f ∣_ U) ⁻¹ᵁ V) _ _)
lemma tensor_square (M N : X.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).map (PushforwardTensor.hom f M N) ≫
      (iso f U (moduleTensor X M N)).hom ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map
        (moduleTensorRestrict (f ⁻¹ᵁ U) M N).hom =
    (moduleTensorRestrict U ((Scheme.Modules.pushforward f).obj M)
      ((Scheme.Modules.pushforward f).obj N)).hom ≫
      moduleTensorMap (iso f U M).hom (iso f U N).hom ≫
      PushforwardTensor.hom (f ∣_ U) (M.restrict (f ⁻¹ᵁ U).ι) (N.restrict (f ⁻¹ᵁ U).ι) := by
  apply TensorPure.restrict_hom_ext U
  intro V m n
  change (moduleTensorRestrict (f ⁻¹ᵁ U) M N).hom.app ((f ∣_ U) ⁻¹ᵁ V)
    ((hom f U (moduleTensor X M N)).app V
      ((PushforwardTensor.hom f M N).app (U.ι ''ᵁ V)
        (pure _ _ (U.ι ''ᵁ V) m n))) =
    (PushforwardTensor.hom (f ∣_ U) _ _).app V
      ((moduleTensorMap (iso f U M).hom (iso f U N).hom).app V
        ((moduleTensorRestrict U _ _).hom.app V (pure _ _ (U.ι ''ᵁ V) m n)))
  have hA := congrArg (fun z =>
    (moduleTensorRestrict (f ⁻¹ᵁ U) M N).hom.app ((f ∣_ U) ⁻¹ᵁ V)
      ((hom f U (moduleTensor X M N)).app V z))
    (PushforwardTensor.hom_pure f M N (U.ι ''ᵁ V) m n)
  have hB := congrArg (fun z => (PushforwardTensor.hom (f ∣_ U) _ _).app V
    ((moduleTensorMap (iso f U M).hom (iso f U N).hom).app V z))
    (restrict_pure U ((Scheme.Modules.pushforward f).obj M)
      ((Scheme.Modules.pushforward f).obj N) V m n)
  have hC := congrArg (fun z => (PushforwardTensor.hom (f ∣_ U) _ _).app V z)
    (map_pure (iso f U M).hom (iso f U N).hom V m n)
  have hD := PushforwardTensor.hom_pure (f ∣_ U)
    (M.restrict (f ⁻¹ᵁ U).ι) (N.restrict (f ⁻¹ᵁ U).ι) V
      ((hom f U M).app V m) ((hom f U N).app V n)
  exact hA.trans ((tensor_pure f U M N V m n).trans ((hB.trans (hC.trans hD)).symm))
end
end MaximalSeshadri.OpenBaseChange
end
end
section -- MOD 279: OAI.AlgebraicGeometry.Seshadri.Sheaves.PullbackTensorRestrict
section
namespace MaximalSeshadri.PullbackTensor
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.TensorPure
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)

lemma open_base_change_naturality {source target : X.Modules}
    (morphism : source ⟶ target) :
    (Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.pushforward f).map morphism) ≫
        (OpenBaseChange.iso f U target).hom =
    (OpenBaseChange.iso f U source).hom ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map morphism) := by
  apply Scheme.Modules.hom_ext
  intro openSet
  simp only [Scheme.Modules.Hom.comp_app]
  change morphism.app (f ⁻¹ᵁ (U.ι ''ᵁ openSet)) ≫
      (OpenBaseChange.hom f U target).app openSet =
    (OpenBaseChange.hom f U source).app openSet ≫
      morphism.app ((f ⁻¹ᵁ U).ι ''ᵁ ((f ∣_ U) ⁻¹ᵁ openSet))
  rw [OpenBaseChange.hom_app, OpenBaseChange.hom_app]
  exact (morphism.mapPresheaf.naturality
    (eqToHom (image_morphismRestrict_preimage f U openSet)).op).symm
lemma open_transpose (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).homEquiv _ _
      ((OpenBaseChange.leftSquare f U).hom.app M) =
    (Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
        (OpenBaseChange.iso f U ((Scheme.Modules.pullback f).obj M)).hom :=
  (OpenBaseChange.unit_compatibility f U M).symm
lemma restrict_compatibility (M N : Y.Modules) :
    (OpenBaseChange.leftSquare f U).hom.app (moduleTensor Y M N) ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map (hom f M N) ≫
      (moduleTensorRestrict (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj M)
        ((Scheme.Modules.pullback f).obj N)).hom =
    (Scheme.Modules.pullback (f ∣_ U)).map (moduleTensorRestrict U M N).hom ≫
      hom (f ∣_ U) (M.restrict U.ι) (N.restrict U.ι) ≫
      moduleTensorMap ((OpenBaseChange.leftSquare f U).hom.app M)
        ((OpenBaseChange.leftSquare f U).hom.app N) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).homEquiv _ _).injective
  conv_rhs => rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  conv_lhs => rw [Adjunction.homEquiv_naturality_right]
  rw [open_transpose]
  have ht : (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).homEquiv _ _
      (hom (f ∣_ U) (M.restrict U.ι) (N.restrict U.ι)) =
      moduleTensorMap ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app (M.restrict U.ι))
        ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app (N.restrict U.ι)) ≫
        PushforwardTensor.hom (f ∣_ U) _ _ := Equiv.apply_symm_apply _ _
  rw [ht]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (OpenBaseChange.iso f U _).hom, ← open_base_change_naturality, Category.assoc]
  rw [← Functor.map_comp_assoc, unit_hom, Functor.map_comp]
  simp only [Category.assoc]
  rw [OpenBaseChange.tensor_square]
  rw [← Category.assoc]
  refine (congrArg (fun q => q ≫
    moduleTensorMap (OpenBaseChange.iso f U ((Scheme.Modules.pullback f).obj M)).hom
      (OpenBaseChange.iso f U ((Scheme.Modules.pullback f).obj N)).hom ≫
    PushforwardTensor.hom (f ∣_ U)
      (((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι)
      (((Scheme.Modules.pullback f).obj N).restrict (f ⁻¹ᵁ U).ι))
    (TensorPure.restrict_map U
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N))).trans ?_
  simp only [Category.assoc]
  rw [reassoc_of% (moduleTensorMap_comp _ _ _ _).symm]
  rw [OpenBaseChange.unit_compatibility,OpenBaseChange.unit_compatibility]
  rw [moduleTensorMap_comp]
  simp only [Category.assoc]
  exact congrArg (fun q => (moduleTensorRestrict U M N).hom ≫
    moduleTensorMap ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app (M.restrict U.ι))
      ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app (N.restrict U.ι)) ≫ q)
    (PushforwardTensor.naturality (f ∣_ U)
      ((OpenBaseChange.leftSquare f U).hom.app M) ((OpenBaseChange.leftSquare f U).hom.app N))
end
end MaximalSeshadri.PullbackTensor
end
end
section -- MOD 280: OAI.AlgebraicGeometry.Seshadri.Sheaves.LinePullbackTensor
section
namespace MaximalSeshadri.PullbackTensor
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
lemma framed_isIso (M N : Y.Modules) (e : M ≅ O Y) (d : N ≅ O Y) :
    IsIso (hom f M N) := by
  have h := naturality f e.hom d.hom
  have : IsIso ((Scheme.Modules.pullback f).map (moduleTensorMap e.hom d.hom) ≫
      hom f (O Y) (O Y)) := by
    change IsIso ((Scheme.Modules.pullback f).map (moduleTensorIso e d).hom ≫ _)
    infer_instance
  have : IsIso (moduleTensorMap ((Scheme.Modules.pullback f).map e.hom)
      ((Scheme.Modules.pullback f).map d.hom)) := by
    change IsIso (moduleTensorIso ((Scheme.Modules.pullback f).mapIso e)
      ((Scheme.Modules.pullback f).mapIso d)).hom
    infer_instance
  have hi : IsIso (hom f M N ≫ moduleTensorMap ((Scheme.Modules.pullback f).map e.hom)
      ((Scheme.Modules.pullback f).map d.hom)) := h ▸ inferInstance
  exact (isIso_comp_right_iff _ _).mp hi
public instance line_isIso (L M : LineBundle Y) : IsIso (hom f L.sheaf M.sheaf) := by
  apply ModuleLocal.isIso_of_local
  intro x
  obtain ⟨U,hx,⟨e⟩,⟨d⟩⟩ := common_affine_frames L M (f x)
  refine ⟨f ⁻¹ᵁ U.1,hx,?_⟩
  have := framed_isIso (f ∣_ U.1) _ _ e d
  have : IsIso (moduleTensorMap ((OpenBaseChange.leftSquare f U.1).hom.app L.sheaf)
      ((OpenBaseChange.leftSquare f U.1).hom.app M.sheaf)) := by
    change IsIso (moduleTensorIso ((OpenBaseChange.leftSquare f U.1).app L.sheaf)
      ((OpenBaseChange.leftSquare f U.1).app M.sheaf)).hom
    infer_instance
  have h := restrict_compatibility f U.1 L.sheaf M.sheaf
  have : IsIso ((OpenBaseChange.leftSquare f U.1).hom.app (moduleTensor Y L.sheaf M.sheaf) ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U.1).ι).map (hom f L.sheaf M.sheaf) ≫
      (moduleTensorRestrict (f ⁻¹ᵁ U.1) ((Scheme.Modules.pullback f).obj L.sheaf)
        ((Scheme.Modules.pullback f).obj M.sheaf)).hom) := by rw [h]; infer_instance
  have hi : IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U.1).ι).map (hom f L.sheaf M.sheaf) ≫
      (moduleTensorRestrict (f ⁻¹ᵁ U.1) ((Scheme.Modules.pullback f).obj L.sheaf)
        ((Scheme.Modules.pullback f).obj M.sheaf)).hom) :=
    (isIso_comp_left_iff ((OpenBaseChange.leftSquare f U.1).hom.app
      (moduleTensor Y L.sheaf M.sheaf)) _).mp inferInstance
  exact (isIso_comp_right_iff _ _).mp hi
public def iso (L M : LineBundle Y) :
    (Scheme.Modules.pullback f).obj (L.tensor M).sheaf ≅
      ((L.pullback f).tensor (M.pullback f)).sheaf :=
  @asIso X.Modules _ _ _ (hom f L.sheaf M.sheaf) (line_isIso f L M)
public def powIso (L : LineBundle Y) : ∀ n : ℕ,
    (Scheme.Modules.pullback f).obj (L.pow n).sheaf ≅ ((L.pullback f).pow n).sheaf
  | 0 => pullbackUnitIso f
  | n+1 => iso f L (L.pow n) ≪≫ moduleTensorIso (Iso.refl _) (powIso L n)
end
end MaximalSeshadri.PullbackTensor
end
end
section -- MOD 281: OAI.AlgebraicGeometry.Seshadri.Intersection.AmbientCurveDegree
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
theorem curveDegree_tensor (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L M : LineBundle S.scheme) (C : IntegralCurve S) :
    curveDegree S (L.tensor M) C = curveDegree S L C + curveDegree S M C := by
  have he := C.tensor_euler_add S A hA (L.pullback C.embedding) (M.pullback C.embedding)
  have hi := eulerCharacteristic_iso (C.embedding ≫ S.structureMap)
    (PullbackTensor.iso C.embedding L M) 1
  unfold curveDegree
  rw [hi]
  change _ - _ = (_ - _) + (_ - _)
  dsimp only [LineBundle.pullback, LineBundle.tensor, O, structureSheaf] at he ⊢
  omega
theorem curveDegree_pow (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) (C : IntegralCurve S) (n : ℕ) :
    curveDegree S (L.pow n) C = (n : ℤ) * curveDegree S L C := by
  have hi := eulerCharacteristic_iso (C.embedding ≫ S.structureMap)
    (PullbackTensor.powIso C.embedding L n) 1
  unfold curveDegree
  rw [hi]
  exact C.pullback_power_euler S A hA L n
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 282: OAI.AlgebraicGeometry.Seshadri.Intersection.CartierEuler
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem cartier_euler_difference (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (M N : LineBundle S.scheme) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : S.scheme.IdealSheafData) [IsIntegral I.subscheme]
    (hd : topologicalKrullDim I.subscheme = 1)
    (heq : ∀ x : S.scheme, ∃ U : S.scheme.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :
    eulerCharacteristic S.structureMap 2 N.sheaf - eulerCharacteristic S.structureMap 2 M.sheaf =
      eulerCharacteristic (I.subschemeι ≫ S.structureMap) 1
        ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) := by
  let C : IntegralCurve S := ⟨I.subscheme,I.subschemeι,inferInstance,inferInstance,hd⟩
  let P := N.pullback I.subschemeι
  let : Subsingleton (cohomology M.sheaf (2+1)) := ⟨fun x y =>
    (S.lineBundle_cohomology_zero_above_two A hA M 0 x).trans
      (S.lineBundle_cohomology_zero_above_two A hA M 0 y).symm⟩
  obtain ⟨hz,hseq⟩ := CartierSequence.exact S.structureMap M N φ I heq
  have he := eulerCharacteristic_add S.structureMap hseq 2
    (fun n _ => S.cohomology_finite A hA M n)
    (fun n _ => S.cohomology_finite A hA N n)
    (fun n _ => C.pushforward_cohomology_finite S A hA P n)
  change eulerCharacteristic S.structureMap 2 N.sheaf =
    eulerCharacteristic S.structureMap 2 M.sheaf +
      eulerCharacteristic S.structureMap 2 ((Scheme.Modules.pushforward C.embedding).obj P.sheaf) at he
  rw [C.euler_pushforward S A hA P] at he
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
theorem generated_section_euler_difference (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L M : LineBundle S.scheme)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ L.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) :
    eulerCharacteristic S.structureMap 2 (L.tensor M).sheaf -
        eulerCharacteristic S.structureMap 2 M.sheaf =
      eulerCharacteristic ((sectionIdeal k s hs v).subschemeι ≫ S.structureMap) 1
        ((Scheme.Modules.pullback (sectionIdeal k s hs v).subschemeι).obj (L.tensor M).sheaf) := by
  let : Mono (show M.sheaf ⟶ (L.tensor M).sheaf from
      sectionMultiply L M (sectionCombination k s v)) :=
    sectionMultiply_mono L M (sectionCombination k s v) hne
  apply cartier_euler_difference S A hA M (L.tensor M)
    (sectionMultiply L M (sectionCombination k s v)) (sectionIdeal k s hs v) hd
  intro x
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
  refine ⟨U,hx,f,tensorFrame L M U.1 e f,?_⟩
  exact (sectionIdeal_on_any_frame k s hs v U e).trans
    (tensor_multiply_ideal L M (sectionCombination k s v) U e f).symm
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 283: OAI.AlgebraicGeometry.Seshadri.Intersection.QuadraticSequence
section
namespace MaximalSeshadri.EulerNumerics
lemma periodic_nat_gcd {α : Type*} (f : ℕ → α) (a b : ℕ)
    (ha : Function.Periodic f a) (hb : Function.Periodic f b) :
    Function.Periodic f (Nat.gcd a b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hz : a = 0
    · simpa [hz] using hb
    have hm : Function.Periodic f (b % a) := by
      intro n
      have H := ha.nat_mul (b/a) (n+b%a)
      rw [Nat.cast_id, Nat.add_assoc,Nat.mod_add_div'] at H
      exact H.symm.trans (hb n)
    rw [Nat.gcd_rec]
    exact ih (b%a) (Nat.mod_lt b (Nat.pos_of_ne_zero hz)) a hm ha
lemma periodic_nat_coprime_constant {α : Type*} (f : ℕ → α) (a b : ℕ)
    (hab : Nat.Coprime a b) (ha : Function.Periodic f a)
    (hb : Function.Periodic f b) (n : ℕ) : f n = f 0 := by
  have H := periodic_nat_gcd f a b ha hb
  rw [hab.gcd_eq_one] at H
  simpa only [Nat.cast_id,mul_one] using H.nat_mul_eq n
theorem quadratic_of_coprime_differences (f : ℕ → ℤ) (a b : ℕ)
    (hab : Nat.Coprime a b) (d e c h : ℤ)
    (ha : ∀ n, f (n+a) - f n = (n : ℤ)*d+c)
    (hb : ∀ n, f (n+b) - f n = (n : ℤ)*e+h) (n : ℕ) :
    2*f n = (n : ℤ)*((n : ℤ)-1)*(f 2-2*f 1+f 0) +
      2*(n : ℤ)*(f 1-f 0)+2*f 0 := by
  let g (n : ℕ) := f (n+2)-2*f (n+1)+f n
  have periodic (a : ℕ) (d c : ℤ)
      (ha : ∀ n, f (n+a)-f n = (n : ℤ)*d+c) : Function.Periodic g a := by
    intro n
    have H₀ := ha n
    have H₁ := ha (n+1)
    have H₂ := ha (n+2)
    dsimp [g]
    rw [show n+a+2 = n+2+a by omega,show n+a+1 = n+1+a by omega]
    push_cast at H₁ H₂
    nlinarith
  have hg (n : ℕ) : g n = f 2-2*f 1+f 0 :=
    periodic_nat_coprime_constant g a b hab (periodic a d c ha) (periodic b e h hb) n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n hn hn₁ =>
    have H := hg n
    dsimp [g] at H
    push_cast at hn₁ ⊢
    nlinarith
theorem slope_of_quadratic (f : ℕ → ℤ) (q : ℤ)
    (hf : ∀ n, 2*f n = (n : ℤ)*((n : ℤ)-1)*q +
      2*(n : ℤ)*(f 1-f 0)+2*f 0)
    (a : ℕ) (d c : ℤ) (ha : ∀ n, f (n+a)-f n = (n : ℤ)*d+c) :
    d = (a : ℤ)*q := by
  have H₀ := ha 0
  have H₁ := ha 1
  have F₀ := hf a
  have F₁ := hf (a+1)
  simp only [Nat.cast_zero,zero_mul,zero_add] at H₀
  rw [Nat.add_comm 1 a] at H₁
  push_cast at H₁ F₁
  nlinarith
end MaximalSeshadri.EulerNumerics
end
end
section -- MOD 284: OAI.AlgebraicGeometry.Seshadri.Intersection.SurfaceQuadraticEuler
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem generated_power_euler_difference (S : Surface) (A : LineBundle S.scheme)
    (hA : A.IsAmple) (L : LineBundle S.scheme) (d : ℕ)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) (n : ℕ) :
    let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
    eulerCharacteristic S.structureMap 2 (L.pow (n+d)).sheaf -
      eulerCharacteristic S.structureMap 2 (L.pow n).sheaf =
        ((n+d : ℕ) : ℤ)*curveDegree S L C +
          eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) := by
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  have H := generated_section_euler_difference S A hA (L.pow d) (L.pow n) k s hs v hne hd
  have e₁ := eulerCharacteristic_iso S.structureMap (linePowerAdd L d n) 2
  have e₂ := eulerCharacteristic_iso (C.embedding ≫ S.structureMap)
    ((Scheme.Modules.pullback C.embedding).mapIso (linePowerAdd L d n)) 1
  have e₃ := curveDegree_pow S A hA L C (d+n)
  change eulerCharacteristic S.structureMap 2 (L.pow (d+n)).sheaf =
    eulerCharacteristic S.structureMap 2 ((L.pow d).tensor (L.pow n)).sheaf at e₁
  change eulerCharacteristic (C.embedding ≫ S.structureMap) 1
      ((Scheme.Modules.pullback C.embedding).obj (L.pow (d+n)).sheaf) =
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1
      ((Scheme.Modules.pullback C.embedding).obj ((L.pow d).tensor (L.pow n)).sheaf) at e₂
  change eulerCharacteristic S.structureMap 2 ((L.pow d).tensor (L.pow n)).sheaf -
    eulerCharacteristic S.structureMap 2 (L.pow n).sheaf =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1
        ((Scheme.Modules.pullback C.embedding).obj ((L.pow d).tensor (L.pow n)).sheaf) at H
  rw [← e₁,← e₂] at H
  unfold curveDegree at e₃
  change _ = ((d+n : ℕ) : ℤ)*curveDegree S L C at e₃
  rw [Nat.add_comm d n] at H e₃
  change eulerCharacteristic S.structureMap 2 (L.pow (n+d)).sheaf -
    eulerCharacteristic S.structureMap 2 (L.pow n).sheaf =
      ((n+d : ℕ) : ℤ)*curveDegree S L C +
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme)
  change eulerCharacteristic (C.embedding ≫ S.structureMap) 1
      ((Scheme.Modules.pullback C.embedding).obj (L.pow (n+d)).sheaf) -
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) =
      ((n+d : ℕ) : ℤ)*curveDegree S L C at e₃
  linarith
lemma Surface.euler_power_one (S : Surface) (L : LineBundle S.scheme) :
    eulerCharacteristic S.structureMap 2 (L.pow 1).sheaf =
      eulerCharacteristic S.structureMap 2 L.sheaf :=
  eulerCharacteristic_iso S.structureMap (moduleTensorRightUnit L.sheaf) 2
lemma Surface.euler_power_second_difference (S : Surface) (L : LineBundle S.scheme) :
    eulerCharacteristic S.structureMap 2 (L.pow 2).sheaf -
      2*eulerCharacteristic S.structureMap 2 (L.pow 1).sheaf +
      eulerCharacteristic S.structureMap 2 (L.pow 0).sheaf = selfIntersection S L := by
  rw [S.euler_power_one]
  rfl
theorem Surface.power_euler_quadratic (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (n : ℕ) :
    2*eulerCharacteristic S.structureMap 2 (L.pow n).sheaf =
      (n : ℤ)*((n : ℤ)-1)*selfIntersection S L +
      2*(n : ℤ)*(eulerCharacteristic S.structureMap 2 L.sheaf -
        eulerCharacteristic S.structureMap 2 (O S.scheme)) +
      2*eulerCharacteristic S.structureMap 2 (O S.scheme) := by
  classical
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let f (n : ℕ) := eulerCharacteristic S.structureMap 2 (L.pow n).sheaf
  obtain ⟨a,ha,-,N,s,hs,v,hne,hi,hd⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  obtain ⟨b,hb,hab,N',s',hs',v',hne',hi',hd'⟩ := S.coprime_integral_section L hL a ha
  let := hi'
  let D : IntegralCurve S := ⟨(sectionIdeal k s' hs' v').subscheme,
      (sectionIdeal k s' hs' v').subschemeι,inferInstance,inferInstance,hd'⟩
  have ha' (m : ℕ) : f (m+a)-f m = (m : ℤ)*curveDegree S L C +
      ((a : ℤ)*curveDegree S L C+eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme)) := by
    have H := generated_power_euler_difference S L hL L a k s hs v hne hd m
    change f (m+a)-f m = _ at H
    push_cast at H
    linarith
  have hb' (m : ℕ) : f (m+b)-f m = (m : ℤ)*curveDegree S L D +
      ((b : ℤ)*curveDegree S L D+eulerCharacteristic (D.embedding ≫ S.structureMap) 1 (O D.scheme)) := by
    have H := generated_power_euler_difference S L hL L b k s' hs' v' hne' hd' m
    change f (m+b)-f m = _ at H
    push_cast at H
    linarith
  have H := EulerNumerics.quadratic_of_coprime_differences f a b hab _ _ _ _ ha' hb' n
  have hq := S.euler_power_second_difference L
  have h1 := S.euler_power_one L
  change f 2-2*f 1+f 0 = selfIntersection S L at hq
  change f 1 = _ at h1
  rw [hq,h1] at H
  exact H
theorem generated_curveDegree_eq_power_selfIntersection (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (d : ℕ)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) :
    let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
    curveDegree S L C = (d : ℤ)*selfIntersection S L := by
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  let f (n : ℕ) := eulerCharacteristic S.structureMap 2 (L.pow n).sheaf
  apply EulerNumerics.slope_of_quadratic f (selfIntersection S L) _ d _
    ((d : ℤ)*curveDegree S L C + eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme))
  · intro n
    have H := generated_power_euler_difference S L hL L d k s hs v hne hd n
    change f (n+d)-f n = _ at H
    push_cast at H
    linarith
  · intro n
    have H := S.power_euler_quadratic L hL n
    rw [← S.euler_power_one L] at H
    exact H
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 285: OAI.AlgebraicGeometry.Seshadri.Intersection.TwistNumerics
section
namespace MaximalSeshadri.EulerNumerics
theorem affine_of_coprime_differences (f : ℕ → ℤ) (a b : ℕ)
    (hab : Nat.Coprime a b) (c d : ℤ)
    (ha : ∀ n, f (n+a)-f n=c) (hb : ∀ n, f (n+b)-f n=d) (n : ℕ) :
    f n = (n : ℤ)*(f 1-f 0)+f 0 := by
  let g (n : ℕ) := f (n+1)-f n
  have per (a : ℕ) (c : ℤ) (hh : ∀ n, f (n+a)-f n=c) : Function.Periodic g a := by
    intro n
    dsimp [g]
    have h1 := hh (n+1)
    have h0 := hh n
    rw [show n+1+a = n+a+1 by omega] at h1
    omega
  have hg (n : ℕ) : g n = g 0 := periodic_nat_coprime_constant g a b hab (per a c ha) (per b d hb) n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hg n
    dsimp [g] at h
    rw [ih] at h
    push_cast
    nlinarith
end MaximalSeshadri.EulerNumerics
end
end
section -- MOD 286: OAI.AlgebraicGeometry.Seshadri.Intersection.SurfaceTwistEuler
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
public def mixedEuler (S : Surface) (L M : LineBundle S.scheme) : ℤ :=
  eulerCharacteristic S.structureMap 2 (L.tensor M).sheaf -
    eulerCharacteristic S.structureMap 2 L.sheaf -
    eulerCharacteristic S.structureMap 2 M.sheaf +
    eulerCharacteristic S.structureMap 2 (O S.scheme)
theorem generated_twist_euler_difference (S : Surface) (A : LineBundle S.scheme)
    (hA : A.IsAmple) (L M : LineBundle S.scheme) (d : ℕ)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) (n : ℕ) :
    let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
    eulerCharacteristic S.structureMap 2 ((L.pow (n+d)).tensor M).sheaf -
      eulerCharacteristic S.structureMap 2 ((L.pow n).tensor M).sheaf =
        ((n+d : ℕ) : ℤ)*curveDegree S L C + curveDegree S M C +
          eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) := by
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  let e : ((L.pow d).tensor ((L.pow n).tensor M)).sheaf ≅
      ((L.pow (n+d)).tensor M).sheaf :=
    (lineTensorAssoc (L.pow d) (L.pow n) M).symm ≪≫
    moduleTensorIso ((linePowerAdd L d n).symm ≪≫
      eqToIso (congrArg (fun j => (L.pow j).sheaf) (Nat.add_comm d n))) (Iso.refl _)
  have H := generated_section_euler_difference S A hA (L.pow d) ((L.pow n).tensor M) k s hs v hne hd
  have e₁ := eulerCharacteristic_iso S.structureMap e 2
  have e₂ := eulerCharacteristic_iso (C.embedding ≫ S.structureMap)
    ((Scheme.Modules.pullback C.embedding).mapIso e) 1
  have hdeg := curveDegree_tensor S A hA (L.pow (n+d)) M C
  rw [curveDegree_pow S A hA L C] at hdeg
  unfold curveDegree at hdeg
  change eulerCharacteristic S.structureMap 2 ((L.pow d).tensor ((L.pow n).tensor M)).sheaf -
    eulerCharacteristic S.structureMap 2 ((L.pow n).tensor M).sheaf =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1
        ((Scheme.Modules.pullback C.embedding).obj ((L.pow d).tensor ((L.pow n).tensor M)).sheaf) at H
  rw [e₁,e₂] at H
  change _ - _ = ((n+d : ℕ) : ℤ)*curveDegree S L C + curveDegree S M C +
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme)
  change eulerCharacteristic (C.embedding ≫ S.structureMap) 1
      ((Scheme.Modules.pullback C.embedding).obj ((L.pow (n+d)).tensor M).sheaf) -
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) =
      ((n+d : ℕ) : ℤ)*curveDegree S L C + curveDegree S M C at hdeg
  omega
theorem Surface.twist_euler (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (M : LineBundle S.scheme) (n : ℕ) :
    eulerCharacteristic S.structureMap 2 ((L.pow n).tensor M).sheaf =
      eulerCharacteristic S.structureMap 2 (L.pow n).sheaf +
      eulerCharacteristic S.structureMap 2 M.sheaf -
      eulerCharacteristic S.structureMap 2 (O S.scheme) + (n : ℤ)*mixedEuler S L M := by
  classical
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let f (n : ℕ) := eulerCharacteristic S.structureMap 2 ((L.pow n).tensor M).sheaf -
    eulerCharacteristic S.structureMap 2 (L.pow n).sheaf
  have h0 : f 0 = eulerCharacteristic S.structureMap 2 M.sheaf -
      eulerCharacteristic S.structureMap 2 (O S.scheme) := by
    change eulerCharacteristic S.structureMap 2 (moduleTensor S.scheme (O S.scheme) M.sheaf) -
      eulerCharacteristic S.structureMap 2 (O S.scheme) = _
    exact congrArg (fun z : ℤ => z - eulerCharacteristic S.structureMap 2 (O S.scheme))
      (eulerCharacteristic_iso S.structureMap (moduleTensorUnit M.sheaf) 2)
  have h1 : f 1 - f 0 = mixedEuler S L M := by
    have ht := eulerCharacteristic_iso S.structureMap
      (moduleTensorIso (moduleTensorRightUnit L.sheaf) (Iso.refl M.sheaf)) 2
    change eulerCharacteristic S.structureMap 2 ((L.pow 1).tensor M).sheaf =
      eulerCharacteristic S.structureMap 2 (L.tensor M).sheaf at ht
    dsimp [f] at h0 ⊢
    rw [ht,S.euler_power_one L]
    unfold mixedEuler
    omega
  obtain ⟨a,ha,-,N,s,hs,v,hne,hi,hd⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  obtain ⟨b,hb,hab,N',s',hs',v',hne',hi',hd'⟩ := S.coprime_integral_section L hL a ha
  let := hi'
  let D : IntegralCurve S := ⟨(sectionIdeal k s' hs' v').subscheme,
      (sectionIdeal k s' hs' v').subschemeι,inferInstance,inferInstance,hd'⟩
  have ha' (m : ℕ) : f (m+a)-f m = curveDegree S M C := by
    have h := generated_twist_euler_difference S L hL L M a k s hs v hne hd m
    have h' := generated_power_euler_difference S L hL L a k s hs v hne hd m
    dsimp only [f]
    dsimp only at h h'
    linarith
  have hb' (m : ℕ) : f (m+b)-f m = curveDegree S M D := by
    have h := generated_twist_euler_difference S L hL L M b k s' hs' v' hne' hd' m
    have h' := generated_power_euler_difference S L hL L b k s' hs' v' hne' hd' m
    dsimp only [f]
    dsimp only at h h'
    linarith
  have H := EulerNumerics.affine_of_coprime_differences f a b hab _ _ ha' hb' n
  rw [h1,h0] at H
  dsimp only [f] at H
  omega
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 287: OAI.AlgebraicGeometry.Seshadri.Intersection.MixedIntersection
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem generated_curveDegree_eq_mixedEuler (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme) (d : ℕ)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) :
    let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
    curveDegree S M C = (d : ℤ)*mixedEuler S L M := by
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  have h := generated_twist_euler_difference S L hL L M d k s hs v hne hd 0
  have h' := generated_power_euler_difference S L hL L d k s hs v hne hd 0
  have h₀ := S.twist_euler L hL M 0
  have h₁ := S.twist_euler L hL M d
  simp only [Nat.zero_add,Nat.cast_zero,zero_mul,add_zero] at h h' h₀
  change curveDegree S M C = _
  linarith
theorem mixedEuler_pow_right (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (M : LineBundle S.scheme) (n : ℕ) :
    mixedEuler S L (M.pow n) = (n : ℤ)*mixedEuler S L M := by
  classical
  obtain ⟨d,hd,-,N,s,hs,v,hne,hi,hC⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
    (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hC⟩
  have h₁ := generated_curveDegree_eq_mixedEuler S L hL M d k s hs v hne hC
  have h₂ := generated_curveDegree_eq_mixedEuler S L hL (M.pow n) d k s hs v hne hC
  change curveDegree S M C = (d : ℤ)*mixedEuler S L M at h₁
  change curveDegree S (M.pow n) C = (d : ℤ)*mixedEuler S L (M.pow n) at h₂
  rw [curveDegree_pow S L hL,h₁] at h₂
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  apply mul_left_cancel₀ hd'
  rw [← h₂]
  ring
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 288: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorPowerDistribution
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open MaximalSeshadri.Frames
variable {X : Scheme.{0}}
public def moduleTensorComm (M N : X.Modules) : moduleTensor X M N ≅ moduleTensor X N M := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let : SymmetricCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.symmetricCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (β_ M.val N.val)
public def lineTensorInterchange (A B C D : LineBundle X) :
    ((A.tensor B).tensor (C.tensor D)).sheaf ≅ ((A.tensor C).tensor (B.tensor D)).sheaf :=
  lineTensorAssoc A B (C.tensor D) ≪≫
  moduleTensorIso (Iso.refl A.sheaf) (lineTensorAssoc B C D).symm ≪≫
  moduleTensorIso (Iso.refl A.sheaf) (moduleTensorIso (moduleTensorComm B.sheaf C.sheaf) (Iso.refl D.sheaf)) ≪≫
  moduleTensorIso (Iso.refl A.sheaf) (lineTensorAssoc C B D) ≪≫
  (lineTensorAssoc A C (B.tensor D)).symm
public def lineTensorPower (L M : LineBundle X) : ∀ n : ℕ,
    ((L.tensor M).pow n).sheaf ≅ ((L.pow n).tensor (M.pow n)).sheaf
  | 0 => (moduleTensorUnit (O X)).symm
  | n+1 => moduleTensorIso (Iso.refl _) (lineTensorPower L M n) ≪≫
    lineTensorInterchange L M (L.pow n) (M.pow n)
public def lineTwistPower (L M : LineBundle X) (d n : ℕ) :
    (((L.pow d).tensor M).pow n).sheaf ≅ ((L.pow (d*n)).tensor (M.pow n)).sheaf :=
  lineTensorPower (L.pow d) M n ≪≫ moduleTensorIso (linePowerMul L d n) (Iso.refl _)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 289: OAI.AlgebraicGeometry.Seshadri.Intersection.CurveIdealDegree
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem IntegralCurve.ideal_euler_difference (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (C : IntegralCurve S)
    (J : LineBundle S.scheme) (ι : J.sheaf ⟶ O S.scheme)
    (h : PresentsPullbackIdeal C.embedding.ker (𝟙 S.scheme) J ι)
    (M : LineBundle S.scheme) :
    eulerCharacteristic S.structureMap 2 M.sheaf -
      eulerCharacteristic S.structureMap 2 (J.tensor M).sheaf =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1
        ((Scheme.Modules.pullback C.embedding).obj M.sheaf) := by
  have : Mono ι := h.1
  have := tensorInclusion_mono J M ι
  apply C.cartier_euler_difference S A hA (J.tensor M) M (tensorInclusion J M ι)
  intro x
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames J M x
  refine ⟨U,hx,tensorFrame J M U.1 e f,f,?_⟩
  rw [tensor_inclusion_ideal]
  exact InvertibleLocal.presented_frame_equation C.embedding.ker J ι h U e
lemma mixedEuler_comm (S : Surface) (L M : LineBundle S.scheme) :
    mixedEuler S L M = mixedEuler S M L := by
  have h := eulerCharacteristic_iso S.structureMap (moduleTensorComm L.sheaf M.sheaf) 2
  unfold mixedEuler
  change eulerCharacteristic S.structureMap 2 (L.tensor M).sheaf =
    eulerCharacteristic S.structureMap 2 (M.tensor L).sheaf at h
  rw [h]
  ring
theorem IntegralCurve.ideal_mixed_degree (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (C : IntegralCurve S)
    (J : LineBundle S.scheme) (ι : J.sheaf ⟶ O S.scheme)
    (h : PresentsPullbackIdeal C.embedding.ker (𝟙 S.scheme) J ι)
    (M : LineBundle S.scheme) :
    mixedEuler S M J = -curveDegree S M C := by
  have hM := C.ideal_euler_difference S A hA J ι h M
  have hO := C.ideal_euler_difference S A hA J ι h (A.pow 0)
  have he := eulerCharacteristic_iso S.structureMap (moduleTensorRightUnit J.sheaf) 2
  have hp := eulerCharacteristic_iso (C.embedding ≫ S.structureMap)
    (pullbackUnitIso C.embedding) 1
  rw [mixedEuler_comm]
  change eulerCharacteristic S.structureMap 2 (O S.scheme) -
    eulerCharacteristic S.structureMap 2 (moduleTensor S.scheme J.sheaf (O S.scheme)) =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1
        ((Scheme.Modules.pullback C.embedding).obj (O S.scheme)) at hO
  change eulerCharacteristic S.structureMap 2 (moduleTensor S.scheme J.sheaf (O S.scheme)) =
    eulerCharacteristic S.structureMap 2 J.sheaf at he
  rw [he,hp] at hO
  unfold mixedEuler curveDegree
  dsimp only [O] at *
  linarith
theorem mixedEuler_tensor_right (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (M N : LineBundle S.scheme) :
    mixedEuler S L (M.tensor N) = mixedEuler S L M + mixedEuler S L N := by
  classical
  obtain ⟨d,hd,-,n,s,hs,v,hne,hi,hC⟩ := S.coprime_integral_section L hL 1 (by decide)
  have := hi
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
    (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hC⟩
  have h₁ := generated_curveDegree_eq_mixedEuler S L hL M d k s hs v hne hC
  have h₂ := generated_curveDegree_eq_mixedEuler S L hL N d k s hs v hne hC
  have h₃ := generated_curveDegree_eq_mixedEuler S L hL (M.tensor N) d k s hs v hne hC
  change curveDegree S M C = (d : ℤ)*mixedEuler S L M at h₁
  change curveDegree S N C = (d : ℤ)*mixedEuler S L N at h₂
  change curveDegree S (M.tensor N) C = (d : ℤ)*mixedEuler S L (M.tensor N) at h₃
  rw [curveDegree_tensor S L hL,h₁,h₂] at h₃
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  apply mul_left_cancel₀ hd'
  rw [← h₃]
  ring
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 290: OAI.AlgebraicGeometry.Seshadri.Geometry.SurfaceTopGrowth
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}}
local instance : HasExt.{1} X.Modules := schemeHasExt
lemma cohomologyDimension_iso (p : X ⟶ Spec (CommRingCat.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (n : ℕ) :
    cohomologyDimension p M n = cohomologyDimension p N n := by
  let := Module.compHom (cohomology M n) (baseScalars p)
  let := Module.compHom (cohomology N n) (baseScalars p)
  exact (cohomologyIso p e n).finrank_eq
theorem cohomologyDimension_le_of_shortExact (p : X ⟶ Spec (CommRingCat.of ℂ))
    {T : ShortComplex X.Modules} (hT : T.ShortExact) (n : ℕ)
    (hf : letI := Module.compHom (cohomology T.X₁ n) (baseScalars p)
      Module.Finite ℂ (cohomology T.X₁ n))
    [Subsingleton (cohomology T.X₃ n)] :
    cohomologyDimension p T.X₂ n ≤ cohomologyDimension p T.X₁ n := by
  let := Module.compHom (cohomology T.X₁ n) (baseScalars p)
  let := Module.compHom (cohomology T.X₂ n) (baseScalars p)
  let := hf
  let g := (Ext.mk₀ T.f).postcompOfLinear Γ(X,⊤) (O X) (add_zero n)
  let g' : cohomology T.X₁ n →ₗ[ℂ] cohomology T.X₂ n :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r x => g.map_smul (baseScalars p r) x }
  apply LinearMap.finrank_le_finrank_of_surjective (f := g')
  intro x
  exact Ext.covariant_sequence_exact₂ (structureSheaf X) hT x (Subsingleton.elim _ _)
theorem generated_section_H2_le (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L M : LineBundle S.scheme)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ L.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) :
    cohomologyDimension S.structureMap (L.tensor M).sheaf 2 ≤
      cohomologyDimension S.structureMap M.sheaf 2 := by
  let I := sectionIdeal k s hs v
  let C : IntegralCurve S := ⟨I.subscheme,I.subschemeι,inferInstance,inferInstance,hd⟩
  let N := (L.tensor M).pullback C.embedding
  let φ : M.sheaf ⟶ (L.tensor M).sheaf := sectionMultiply L M (sectionCombination k s v)
  have : Mono (C := S.scheme.Modules) φ := sectionMultiply_mono L M (sectionCombination k s v) hne
  obtain ⟨hz,hseq⟩ := CartierSequence.exact S.structureMap M (L.tensor M) φ I (by
    intro x
    obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
    refine ⟨U,hx,f,tensorFrame L M U.1 e f,?_⟩
    exact (sectionIdeal_on_any_frame k s hs v U e).trans
      (tensor_multiply_ideal L M (sectionCombination k s v) U e f).symm)
  let : Subsingleton (cohomology N.sheaf 2) := ⟨fun x y =>
    (C.cohomology_zero_above_one S A hA N 0 x).trans
      (C.cohomology_zero_above_one S A hA N 0 y).symm⟩
  let : Subsingleton (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj
      ((Scheme.Modules.pullback I.subschemeι).obj (L.tensor M).sheaf)) 2) :=
    (ClosedPushforward.cohomologyEquiv C.embedding S.structureMap N.sheaf 2).toEquiv.symm.subsingleton
  exact cohomologyDimension_le_of_shortExact S.structureMap hseq 2 (S.H2_finite A hA M)
theorem Surface.power_H2_bounded (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ B : ℕ, ∀ n : ℕ, cohomologyDimension S.structureMap (L.pow n).sheaf 2 ≤ B := by
  classical
  obtain ⟨d,hd,-,N,s,hs,v,hne,hi,hC⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let f (n : ℕ) := cohomologyDimension S.structureMap (L.pow n).sheaf 2
  have hstep (n : ℕ) : f (n+d) ≤ f n := by
    have e := cohomologyDimension_iso S.structureMap (linePowerAdd L d n) 2
    change f (d+n) = cohomologyDimension S.structureMap ((L.pow d).tensor (L.pow n)).sheaf 2 at e
    rw [Nat.add_comm d n] at e
    rw [e]
    exact generated_section_H2_le S L hL (L.pow d) (L.pow n) k s hs v hne hC
  refine ⟨∑ j ∈ Finset.range d, f j,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_range.mpr hn)
    · have hle : d ≤ n := by omega
      have hlt : n-d < n := by omega
      have hh : f n ≤ f (n-d) := by
        simpa only [Nat.sub_add_cancel hle] using hstep (n-d)
      exact hh.trans (ih _ hlt)
lemma surface_euler_expansion (S : Surface) (M : S.scheme.Modules) :
    eulerCharacteristic S.structureMap 2 M =
      (cohomologyDimension S.structureMap M 0 : ℤ) -
      (cohomologyDimension S.structureMap M 1 : ℤ) +
      (cohomologyDimension S.structureMap M 2 : ℤ) := by
  simp [eulerCharacteristic,Finset.sum_range_succ,sub_eq_add_neg]
theorem Surface.power_H0_quadratic_lower (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ B : ℕ, ∀ n : ℕ,
      (n : ℤ)*((n : ℤ)-1)*selfIntersection S L +
      2*(n : ℤ)*(eulerCharacteristic S.structureMap 2 L.sheaf -
        eulerCharacteristic S.structureMap 2 (O S.scheme)) +
      2*eulerCharacteristic S.structureMap 2 (O S.scheme) - 2*B ≤
        2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) := by
  obtain ⟨B,hB⟩ := S.power_H2_bounded L hL
  refine ⟨B,fun n => ?_⟩
  have hq := S.power_euler_quadratic L hL n
  rw [surface_euler_expansion S (L.pow n).sheaf] at hq
  have hle : (cohomologyDimension S.structureMap (L.pow n).sheaf 2 : ℤ) ≤ B := by
    exact_mod_cast hB n
  have hnonneg : (0 : ℤ) ≤ cohomologyDimension S.structureMap (L.pow n).sheaf 1 := Nat.cast_nonneg _
  linarith
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 291: OAI.AlgebraicGeometry.Seshadri.Intersection.SurfacePositiveSquare
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem IntegralCurve.ample_degree_positive (S : Surface) (C : IntegralCurve S)
    (L : LineBundle S.scheme) (hL : L.IsAmple) : 0 < curveDegree S L C := by
  obtain ⟨m,hm,hp⟩ := C.exists_positive_ambient_power S L hL
  rw [curveDegree_pow S L hL] at hp
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  nlinarith
theorem Surface.selfIntersection_pos (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple) :
    0 < selfIntersection S L := by
  obtain ⟨d,hd,-,N,s,hs,v,hne,hi,hC⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
    (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hC⟩
  have hp := C.ample_degree_positive S L hL
  have he := generated_curveDegree_eq_power_selfIntersection S L hL d k s hs v hne hC
  change curveDegree S L C = (d : ℤ)*selfIntersection S L at he
  rw [he] at hp
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  nlinarith
theorem generated_power_curveDegree_eq (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (d a : ℕ) {σ : Type} [Fintype σ]
    (k : ℂ →+* Γ(S.scheme,⊤)) (s : σ → (O S.scheme ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) :
    let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
    curveDegree S (L.pow a) C = (a : ℤ)*d*selfIntersection S L := by
  dsimp only
  rw [curveDegree_pow S L hL,generated_curveDegree_eq_power_selfIntersection S L hL d k s hs v hne hd]
  ring
lemma quadratic_lower_eventually_pos (q l c : ℤ) (hq : 0 < q) (B : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      0 < (n : ℤ)*((n : ℤ)-1)*q + 2*(n : ℤ)*l + 2*c - 2*B := by
  let N := (2*|l|+2*|c|+2*(B : ℤ)+3).toNat
  have hN : (N : ℤ) = 2*|l|+2*|c|+2*(B : ℤ)+3 := Int.toNat_of_nonneg (by positivity)
  refine ⟨N,?_,fun n hn => ?_⟩
  · have : (0 : ℤ) < N := by rw [hN]; positivity
    exact_mod_cast this
  · have hn' : (N : ℤ) ≤ n := by exact_mod_cast hn
    rw [hN] at hn'
    have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg B
    have hq' : 1 ≤ q := hq
    have hbase : 0 ≤ (n : ℤ)*((n : ℤ)-1) := mul_nonneg hn0 (by omega)
    have hmul := mul_le_mul_of_nonneg_left hq' hbase
    have hl := neg_abs_le l
    have hc := neg_abs_le c
    have hlmul := mul_le_mul_of_nonneg_left hl
      (show (0 : ℤ) ≤ 2 * (n : ℤ) by positivity)
    have habsl := abs_nonneg l
    have habsc := abs_nonneg c
    nlinarith
theorem Surface.eventually_nonzero_power_section (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) : ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ s : O S.scheme ⟶ (L.pow n).sheaf, s ≠ 0 := by
  obtain ⟨B,hB⟩ := S.power_H0_quadratic_lower L hL
  obtain ⟨N,hN,hpos⟩ := quadratic_lower_eventually_pos (selfIntersection S L)
    (eulerCharacteristic S.structureMap 2 L.sheaf - eulerCharacteristic S.structureMap 2 (O S.scheme))
    (eulerCharacteristic S.structureMap 2 (O S.scheme)) (S.selfIntersection_pos L hL) B
  refine ⟨N,hN,fun n hn => ?_⟩
  have hd : 0 < cohomologyDimension S.structureMap (L.pow n).sheaf 0 := by
    have hp := hpos n hn
    have hb := hB n
    omega
  let := Module.compHom (cohomology (L.pow n).sheaf 0) (baseScalars S.structureMap)
  let := S.H0_finite L hL (L.pow n)
  let : Nontrivial (cohomology (L.pow n).sheaf 0) := Module.finrank_pos_iff.mp hd
  obtain ⟨x,hx⟩ := exists_ne (0 : cohomology (L.pow n).sheaf 0)
  refine ⟨Ext.homEquiv₀ x,?_⟩
  intro hs
  apply hx
  have he := congrArg Ext.mk₀ hs
  exact (Ext.mk₀_homEquiv₀_apply x).symm.trans (he.trans (Ext.mk₀_zero _ _))
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 292: OAI.AlgebraicGeometry.Seshadri.Intersection.EffectiveDegree
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
lemma IntegralCurve.degree_nonneg_of_restriction (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (C : IntegralCurve S)
    (M : LineBundle S.scheme) (s : O S.scheme ⟶ M.sheaf)
    (hs : pullbackSection C.embedding s ≠ 0) : 0 ≤ curveDegree S M C := by
  obtain ⟨σ,hσ,B,a,ha,hclosed⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := hclosed
  have H := projective_section_euler_difference (C.embedding ≫ S.structureMap)
    C.dimension a ha (M.pullback C.embedding) (pullbackSection C.embedding s) hs
  change curveDegree S M C = _ at H
  rw [H]
  positivity
theorem Surface.effective_mixed_nonneg (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (M : LineBundle S.scheme)
    (s : O S.scheme ⟶ M.sheaf) (hs : s ≠ 0) : 0 ≤ mixedEuler S L M := by
  classical
  obtain ⟨d,hd,-,N,a,ha,v,hne,hi,hC⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let C : IntegralCurve S := ⟨(sectionIdeal k a ha v).subscheme,
    (sectionIdeal k a ha v).subschemeι,inferInstance,inferInstance,hC⟩
  have hdeg (B : LineBundle S.scheme) :
      curveDegree S B C = (d : ℤ)*mixedEuler S L B :=
    generated_curveDegree_eq_mixedEuler S L hL B d k a ha v hne hC
  obtain ⟨J,ι,hJ⟩ := C.invertible_ideal S
  let := hJ.1
  obtain ⟨x⟩ := (inferInstance : Nonempty C.scheme)
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames J M (C.embedding x)
  let : Nonempty U.1 := ⟨⟨_,hx⟩⟩
  let : Nonempty (C.embedding ⁻¹ᵁ U.1) := ⟨⟨x,hx⟩⟩
  let : IsNoetherianRing Γ(S.scheme,U.1) := IsLocallyNoetherian.component_noetherian U
  let I := C.embedding.ker.ideal U
  let : I.IsPrime := C.affine_ideal_prime S U inferInstance
  let g := U.1.topIso.hom (endValue (e.inv ≫
    (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
      (Scheme.Modules.restrictUnitIso U.1.ι).hom))
  have hg : g ∈ I := by
    change g ∈ C.embedding.ker.ideal U
    rw [InvertibleLocal.presented_frame_equation C.embedding.ker J ι hJ U e]
    exact Ideal.subset_span (Set.mem_singleton g)
  have hterm : ∃ n : ℕ, affineCoefficient U f s ∉ I^n := by
    by_contra! hn
    have hh : affineCoefficient U f s ∈ (⨅ n : ℕ, I^n) :=
      Ideal.mem_iInf.mpr hn
    rw [I.iInf_pow_eq_bot_of_isDomain (Ideal.IsPrime.ne_top inferInstance)] at hh
    exact ((isRegular_iff_ne_zero).mp (M.section_coefficient_regular s hs U f)) hh
  obtain ⟨n,hn⟩ := hterm
  suffices H : ∀ n : ℕ, ∀ B : LineBundle S.scheme,
      ∀ f : B.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∀ s : O S.scheme ⟶ B.sheaf, s ≠ 0 →
      affineCoefficient U f s ∉ I^n → 0 ≤ mixedEuler S L B from H n M f s hs hn
  intro n
  induction n with
  | zero =>
    intro B f t ht hn
    exact (hn (by simp)).elim
  | succ n ih =>
    intro B f t ht hn
    by_cases hz : pullbackSection C.embedding t = 0
    · obtain ⟨q,hq,-⟩ := C.divide_section S J B ι hJ t hz
      have hq0 : q ≠ 0 := by
        intro hzero
        apply ht
        rw [hzero,zero_comp] at hq
        exact hq.symm
      have hqn : affineCoefficient U (tensorFrame J B U.1 e f) q ∉ I^n := by
        intro hh
        apply hn
        have hp : g * affineCoefficient U (tensorFrame J B U.1 e f) q ∈ I^(n+1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul hg hh
        have H := Ideal.mem_of_dvd (I^(n+1))
          (affineCoefficient_tensorInclusion J B ι U e f q).dvd hp
        simpa only [hq] using H
      have hnonneg := ih (J.tensor B) (tensorFrame J B U.1 e f) q hq0 hqn
      rw [mixedEuler_tensor_right S L hL,
        C.ideal_mixed_degree S L hL J ι hJ L] at hnonneg
      have hp := C.ample_degree_positive S L hL
      linarith
    · have hnonneg := C.degree_nonneg_of_restriction S L hL B t hz
      rw [hdeg B] at hnonneg
      have hd' : (0 : ℤ) < d := by exact_mod_cast hd
      nlinarith
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 294: OAI.AlgebraicGeometry.Seshadri.Sheaves.AffineOrderRestriction
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
variable {X : Scheme.{0}}
lemma frameOnSmaller_coefficient {M : X.Modules} (U V : X.Opens) (h : V ≤ U)
    (e : M.restrict U.ι ≅ O U.toScheme) (s : O X ⟶ M) :
    coefficient (frameOnSmaller e V h) (restrictSection V.ι s) =
      (X.homOfLE h).appTop (coefficient e (restrictSection U.ι s)) := by
  unfold frameOnSmaller
  rw [coefficient_transport]
  change coefficient ((Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M ≪≫
    restrictFrame (X.homOfLE h) e) (restrictSection V.ι s ≫
      (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h).symm).hom.app M) = _
  rw [restrictSection_congr,coefficient_restrict_comp]
lemma affineCoefficient_restrict {M : X.Modules} (U V : X.affineOpens) (h : V.1 ≤ U.1)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme) (s : O X ⟶ M) :
    affineCoefficient V (frameOnSmaller e V.1 h) s =
      X.presheaf.map (homOfLE h).op (affineCoefficient U e s) := by
  unfold affineCoefficient
  rw [frameOnSmaller_coefficient]
  change ((X.homOfLE h).appTop ≫ V.1.topIso.hom) _ =
    (U.1.topIso.hom ≫ X.presheaf.map (homOfLE h).op) _
  exact congrArg (fun restriction : Γ(U.1.toScheme, ⊤) ⟶ Γ(X, V.1) =>
    restriction (coefficient e (restrictSection U.1.ι s)))
    (X.restrictFunctorΓ.hom.naturality (homOfLE h).op)
lemma affine_point_germ_power (g : X ⟶ complexBase) (U : X.affineOpens)
    (ρ : letI := (openScalars g U.1).toAlgebra; Γ(X,U.1) →ₐ[ℂ] ℂ)
    (x : X) (hx : x ∈ U.1)
    (he : (affineComplexPoint g U ρ).left (fieldPoint ℂ) = x) (n : ℕ) :
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)^n).comap
      (X.presheaf.germ U.1 x hx).hom = (RingHom.ker ρ)^n := by
  let := (openScalars g U.1).toAlgebra
  let : Algebra Γ(X,U.1) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hp : RingHom.ker ρ = (U.2.primeIdealOf ⟨x,hx⟩).asIdeal := by
    change (⟨RingHom.ker ρ,RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(X,U.1)).asIdeal = _
    apply congrArg PrimeSpectrum.asIdeal
    apply U.2.fromSpec.isOpenEmbedding.injective
    change (affineComplexPoint g U ρ).left (fieldPoint ℂ) =
      U.2.fromSpec (U.2.primeIdealOf ⟨x,hx⟩)
    exact he.trans (U.2.fromSpec_primeIdealOf ⟨x,hx⟩).symm
  let : (RingHom.ker ρ).IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun z => ⟨algebraMap ℂ _ z,ρ.commutes z⟩)
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (RingHom.ker ρ) := by
    change IsLocalization (RingHom.ker ρ).primeCompl _
    have hpc : (RingHom.ker ρ).primeCompl = (U.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl := by
      ext element; simp only [Ideal.mem_primeCompl_iff,hp]
    rw [hpc]
    exact U.2.isLocalization_stalk ⟨x,hx⟩
  exact IsLocalization.AtPrime.under_maximalIdeal_pow (RingHom.ker ρ) (X.presheaf.stalk x) n
lemma affineCoefficient_order_restrict_iff (g : X ⟶ complexBase)
    {M : X.Modules} (U V : X.affineOpens) (h : V.1 ≤ U.1)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : M.restrict V.1.ι ≅ O V.1.toScheme)
    (ρ : letI := (openScalars g U.1).toAlgebra; Γ(X,U.1) →ₐ[ℂ] ℂ)
    (σ : letI := (openScalars g V.1).toAlgebra; Γ(X,V.1) →ₐ[ℂ] ℂ)
    (he : affineComplexPoint g U ρ = affineComplexPoint g V σ)
    (s : O X ⟶ M) (n : ℕ) :
    affineCoefficient U e s ∈ (RingHom.ker ρ)^n ↔
      affineCoefficient V f s ∈ (RingHom.ker σ)^n := by
  let x := (affineComplexPoint g V σ).left (fieldPoint ℂ)
  have hx : x ∈ V.1 := by
    have H := Set.mem_range_self (f := V.2.fromSpec)
      (⟨RingHom.ker σ,RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(X,V.1))
    rw [V.2.range_fromSpec] at H
    exact H
  have hU := affine_point_germ_power g U ρ x (h hx)
    (congrArg (fun p => p.left (fieldPoint ℂ)) he) n
  have hV := affine_point_germ_power g V σ x hx rfl n
  have hass := affineCoefficient_change V (frameOnSmaller e V.1 h) f s
  rw [← Ideal.mem_iff_of_associated hass]
  rw [affineCoefficient_restrict,← hU,← hV]
  change (X.presheaf.germ U.1 x (h hx)) (affineCoefficient U e s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)^n ↔
    (X.presheaf.germ V.1 x hx)
      (X.presheaf.map (homOfLE h).op (affineCoefficient U e s)) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)^n
  rw [TopCat.Presheaf.germ_res_apply]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 295: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.CurveOrderExact
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini
lemma IntegralCurve.point_in_range_of_affine_ideal (S : Surface) (C : IntegralCurve S)
    (U : S.scheme.affineOpens)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ)
    (h : C.embedding.ker.ideal U ≤ RingHom.ker ρ) :
    (affineComplexPoint S.structureMap U ρ).left (fieldPoint ℂ) ∈ Set.range C.embedding := by
  let q : PrimeSpectrum Γ(S.scheme,U.1) := ⟨RingHom.ker ρ,RingHom.ker_isPrime _⟩
  have hh : U.2.fromSpec q ∈ (C.embedding.ker.support : Set S.scheme) ∩ U.1 := by
    rw [C.embedding.ker.coe_support_inter U,← U.2.fromSpec_image_zeroLocus]
    exact ⟨q,h,rfl⟩
  have he : (C.embedding.ker.support : Set S.scheme) = Set.range C.embedding := by
    rw [Scheme.Hom.support_ker]
    exact C.embedding.isClosedEmbedding.isClosed_range.closure_eq
  exact he ▸ hh.1
theorem IntegralCurve.affine_ideal_not_le_next_multiplicity (S : Surface)
    (C : IntegralCurve S) (U : S.scheme.affineOpens)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ) :
    ¬ C.embedding.ker.ideal U ≤ (RingHom.ker ρ)^
      (curveMultiplicity S C (affineComplexPoint S.structureMap U ρ)+1) := by
  classical
  let := (openScalars S.structureMap U.1).toAlgebra
  let p : ComplexPoint S := affineComplexPoint S.structureMap U ρ
  change ¬ C.embedding.ker.ideal U ≤ (RingHom.ker ρ)^(curveMultiplicity S C p+1)
  unfold curveMultiplicity
  split_ifs with h
  · let q := h.choose
    have hq : C.embedding q = p.image := h.choose_spec
    have hpU : p.image ∈ U.1 := by
      have H := Set.mem_range_self (f := U.2.fromSpec)
        (⟨RingHom.ker ρ,RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(S.scheme,U.1))
      rw [U.2.range_fromSpec] at H
      exact H
    have hqu : C.embedding q ∈ U.1 := hq ▸ hpU
    let : Nonempty U.1 := ⟨⟨_,hpU⟩⟩
    let : Nonempty (C.embedding ⁻¹ᵁ U.1) := ⟨⟨q,hqu⟩⟩
    let : IsNoetherianRing Γ(S.scheme,U.1) := IsLocallyNoetherian.component_noetherian U
    let I := C.embedding.ker.ideal U
    have hI : I ≠ ⊥ := C.affine_ideal_ne_bot S U inferInstance
    have hf : {n : ℕ | ¬ I ≤ (RingHom.ker ρ)^(n+1)}.Nonempty := by
      by_contra hn
      have hn' (n : ℕ) : I ≤ (RingHom.ker ρ)^(n+1) := by
        by_contra hh
        exact hn ⟨n,hh⟩
      apply hI
      apply bot_unique
      intro a ha
      have hall : a ∈ (⨅ n : ℕ, (RingHom.ker ρ)^n) := by
        apply Ideal.mem_iInf.mpr
        intro n
        cases n with
        | zero => simp
        | succ n => exact hn' n ha
      rw [(RingHom.ker ρ).iInf_pow_eq_bot_of_isDomain (RingHom.ker_ne_top _)] at hall
      exact hall
    have he (n : ℕ) : RingHom.ker (C.embedding.stalkMap q).hom ≤
        IsLocalRing.maximalIdeal (S.scheme.presheaf.stalk (C.embedding q))^(n+1) ↔
        I ≤ (RingHom.ker ρ)^(n+1) := by
      rw [closedImmersion_stalk_kernel C.embedding U q hqu,Ideal.map_le_iff_le_comap]
      rw [affine_point_germ_power S.structureMap U ρ (C.embedding q) hqu hq.symm (n+1)]
    have horder : idealOrder (RingHom.ker (C.embedding.stalkMap q).hom) =
        sInf {n : ℕ | ¬ I ≤ (RingHom.ker ρ)^(n+1)} := by
      unfold idealOrder
      congr 1
      ext n
      exact not_congr (he n)
    rw [horder]
    exact Nat.sInf_mem hf
  · simp only [Nat.zero_add,pow_one]
    intro hi
    exact h (C.point_in_range_of_affine_ideal S U ρ hi)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 296: OAI.AlgebraicGeometry.Seshadri.Analytic.EtaleJetCharts
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology ContDiff
open MvPolynomial MaximalSeshadri.AnalyticCoordinates
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
omit [DecidableEq ι] [DecidableEq σ] in
lemma presentation_binary_formallyEtale
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin 2) :
    (MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))).toRingHom.FormallyEtale := by
  let φ := MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))
  let : Algebra (MvPolynomial (Fin 2) ℂ) S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let := P.isStandardSmooth
  change Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S
  apply formallyEtale_polynomial_of_basis (P.basisKaehler.reindex e)
  intro i
  rw [Module.Basis.reindex_apply, P.basisKaehler_apply]
  change KaehlerDifferential.D ℂ S (P.val (e.symm i)) =
    KaehlerDifferential.D ℂ S (φ (MvPolynomial.X i))
  simp only [φ, MvPolynomial.aeval_X]
theorem presentation_analytic_realization [IsDomain S]
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
      (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0),
      q 0 = ρ ∧ Function.Injective (analyticTaylor q hq) ∧
      (∀ n : ℕ, 0 < n → RingHom.ker ((formalTrunc n).comp (analyticTaylor q hq)) =
        (RingHom.ker ρ)^n) ∧
      ∃ U : Set (ℂ × ℂ), IsOpen U ∧ 0 ∈ U ∧ Set.InjOn q U := by
  classical
  let φ := MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))
  let : Algebra (MvPolynomial (Fin 2) ℂ) S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S :=
    presentation_binary_formallyEtale P e
  let := P.isStandardSmooth
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  let : Algebra.FiniteType (MvPolynomial (Fin 2) ℂ) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  obtain ⟨q, hq₀, hq, hc⟩ := exists_binary_point_chart P e ρ
  have hcoords : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1) := by
    filter_upwards [hc] with z hz
    intro i
    change q z (φ (X i)) = q 0 (φ (X i)) + _
    simpa only [φ, MvPolynomial.aeval_X, hq₀] using hz i
  refine ⟨q, hq, hq₀, analyticTaylor_injective q hq hcoords, ?_, ?_⟩
  · intro n hn
    simpa only [hq₀] using analyticTaylor_detects_ideal_power q hq hcoords n hn
  · obtain ⟨U, hU, hopen, hzero⟩ := eventually_nhds_iff.mp hc
    refine ⟨U, hopen, hzero, ?_⟩
    intro z hz w hw heq
    have hx := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 1))) heq
    have hy := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 0))) heq
    rw [hU z hz 1, hU w hw 1] at hx
    rw [hU z hz 0, hU w hw 0] at hy
    apply Prod.ext
    · simpa using hx
    · simpa using hy
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
open scoped Topology
variable {F ι σ S : Type*} [RCLike F] [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra F S]
theorem exists_uniform_analytic_point_chart
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ (q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F))
      (U : Set ({i : ι // i ∉ Set.range P.map} → F)),
      IsOpen U ∧ (fun i => ρ (P.val i.val)) ∈ U ∧
      q (fun i => ρ (P.val i.val)) = ρ ∧
      (∀ z ∈ U, ∀ s : S, AnalyticAt F (fun w => q w s) z) ∧
      (∀ z ∈ U, ∀ i, q z (P.val i.val) = z i) := by
  classical
  obtain ⟨γ, hbase, han, hrel⟩ := exists_analytic_zero_chart P ρ
  obtain ⟨U, hU, hopen, hbaseU⟩ := eventually_nhds_iff.mp
    (hrel.and han.eventually_analyticAt)
  let q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F) := fun z =>
    if h : ∀ i, eval (γ z) (P.relation i) = 0 then
      presentationPoint P.toPresentation (γ z) h else ρ
  have heq (z) (hz : z ∈ U) (s : S) : q z s = eval (γ z) (P.σ s) := by
    simp only [q, dif_pos (hU z hz).1.1]
    exact presentationPoint_apply P.toPresentation (γ z) (hU z hz).1.1 s
  refine ⟨q, U, hopen, hbaseU, ?_, ?_, ?_⟩
  · have hzero : ∀ i, eval (γ (fun i => ρ (P.val i.val))) (P.relation i) = 0 := by
      rw [hbase]
      exact evaluation_relations P.toPresentation ρ
    simp only [q, dif_pos hzero]
    simpa only [hbase] using presentationPoint_at_point P.toPresentation ρ
  · intro z hz s
    have h := (analyticAt_polynomial_eval (P.σ s) _).comp (hU z hz).2
    apply h.congr
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (heq w hw s).symm
  · intro z hz i
    simp only [q, dif_pos (hU z hz).1.1]
    rw [presentationPoint_val]
    exact (hU z hz).1.2 i
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology
open MvPolynomial MaximalSeshadri.AnalyticCoordinates
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
theorem exists_uniform_binary_point_chart
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : {i : ι // i ∉ Set.range P.map} ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ)) (U : Set (ℂ × ℂ)),
      IsOpen U ∧ 0 ∈ U ∧ q 0 = ρ ∧
      (∀ z ∈ U, ∀ s : S, AnalyticAt ℂ (fun w => q w s) z) ∧
      (∀ z ∈ U, ∀ i : Fin 2,
        q z (P.val (e.symm i)) = ρ (P.val (e.symm i)) +
          (if i = 0 then z.2 else z.1)) ∧ Set.InjOn q U := by
  obtain ⟨q₀, V, hV, hbaseV, hbase, han, hc⟩ := exists_uniform_analytic_point_chart P ρ
  let α (z : ℂ × ℂ) (i : {i : ι // i ∉ Set.range P.map}) :=
    ρ (P.val i) + (if e i = 0 then z.2 else z.1)
  have hα (z : ℂ × ℂ) : AnalyticAt ℂ α z := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.add analyticAt_const
    by_cases h : e i = 0
    · simpa only [if_pos h] using (analyticAt_snd (𝕜 := ℂ) (p := z))
    · simpa only [if_neg h] using (analyticAt_fst (𝕜 := ℂ) (p := z))
  have hα₀ : α 0 = (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i)) := by
    ext i
    simp [α]
  let U := α ⁻¹' V
  let q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ) := fun z => q₀ (α z)
  have hcoord (z) (hz : z ∈ U) (i : Fin 2) :
      q z (P.val (e.symm i)) = ρ (P.val (e.symm i)) +
        (if i = 0 then z.2 else z.1) := by
    simpa [α, q] using hc (α z) hz (e.symm i)
  refine ⟨q, U, hV.preimage (continuous_iff_continuousAt.mpr
    (fun z => (hα z).continuousAt)), ?_, ?_, ?_, hcoord, ?_⟩
  · change α 0 ∈ V
    simpa only [hα₀] using hbaseV
  · change q₀ (α 0) = ρ
    rw [hα₀, hbase]
  · intro z hz s
    exact (han (α z) hz s).comp (hα z)
  · intro z hz w hw heq
    have hx := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 1))) heq
    have hy := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 0))) heq
    rw [hcoord z hz 1, hcoord w hw 1] at hx
    rw [hcoord z hz 0, hcoord w hw 0] at hy
    exact Prod.ext (by simpa using hx) (by simpa using hy)
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology
open MvPolynomial MaximalSeshadri.AnalyticCoordinates
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
theorem presentation_uniform_analytic_jets [IsDomain S]
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : {i : ι // i ∉ Set.range P.map} ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ)) (U : Set (ℂ × ℂ)),
      IsOpen U ∧ 0 ∈ U ∧ q 0 = ρ ∧ Set.InjOn q U ∧
      ∀ z ∈ U, ∃ hq : ∀ s, AnalyticAt ℂ (fun w => q (z + w) s) 0,
        Function.Injective (analyticTaylor (fun w => q (z + w)) hq) ∧
        ∀ n : ℕ, 0 < n → RingHom.ker
          ((formalTrunc n).comp (analyticTaylor (fun w => q (z + w)) hq)) =
          (RingHom.ker (q z))^n := by
  classical
  let φ := MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))
  let : Algebra (MvPolynomial (Fin 2) ℂ) S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S :=
    presentation_binary_formallyEtale P e
  let := P.isStandardSmooth
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  let : Algebra.FiniteType (MvPolynomial (Fin 2) ℂ) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  obtain ⟨q, U, hU, hzero, hbase, han, hc, hinj⟩ :=
    exists_uniform_binary_point_chart P e ρ
  refine ⟨q, U, hU, hzero, hbase, hinj, ?_⟩
  intro z hz
  have hq : ∀ s, AnalyticAt ℂ (fun w => q (z + w) s) 0 := by
    intro s
    have hz' : AnalyticAt ℂ (fun w => q w s) (z + 0) := by
      simpa only [add_zero] using han z hz s
    exact hz'.comp (show AnalyticAt ℂ (fun w : ℂ × ℂ => z + w) 0 from
      analyticAt_const.add analyticAt_id)
  have hmem : ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), z + w ∈ U :=
    (hU.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hz)
  have hcoords : ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), ∀ i : Fin 2,
      q (z + w) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X i)) =
      q (z + 0) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X i)) +
        (if i = 0 then w.2 else w.1) := by
    filter_upwards [hmem] with w hw
    intro i
    change q (z + w) (φ (X i)) = q (z + 0) (φ (X i)) + _
    simp only [φ, MvPolynomial.aeval_X, add_zero]
    rw [hc (z + w) hw i, hc z hz i]
    split_ifs <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  refine ⟨hq, analyticTaylor_injective _ hq hcoords, ?_⟩
  intro n hn
  simpa only [add_zero] using
    analyticTaylor_detects_ideal_power (fun w => q (z + w)) hq hcoords n hn
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 297: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.ExactPointOrder
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.AnalyticCoordinates
lemma formalTrunc_zero_iff_order (f : MvPowerSeries (Fin 2) ℂ) (n : ℕ) :
    formalTrunc n f = 0 ↔ (n : ℕ∞) ≤ f.order := by
  change Ideal.Quotient.mk _ (MvPowerSeries.truncTotal n f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order
    intro d hd
    simpa only [MvPowerSeries.coeff_truncTotal f hd] using h d hd
  · intro h d hd
    rw [MvPowerSeries.coeff_truncTotal f hd]
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast hd) h
lemma taylor_mem_power_iff_order {R : Type} [CommRing R] [Algebra ℂ R]
    (ρ : R →ₐ[ℂ] ℂ) (τ : R →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ)
    (hτ : ∀ n : ℕ, 0 < n → RingHom.ker ((formalTrunc n).comp τ) = (RingHom.ker ρ)^n)
    (a : R) (n : ℕ) : a ∈ (RingHom.ker ρ)^n ↔ (n : ℕ∞) ≤ (τ a).order := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [← hτ n (Nat.pos_of_ne_zero hn)]
    change formalTrunc n (τ a) = 0 ↔ _
    exact formalTrunc_zero_iff_order _ _
lemma taylor_cancel_power {R : Type} [CommRing R] [Algebra ℂ R]
    (ρ : R →ₐ[ℂ] ℂ) (τ : R →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ)
    (hτ : ∀ n : ℕ, 0 < n → RingHom.ker ((formalTrunc n).comp τ) = (RingHom.ker ρ)^n)
    (a b : R) (n m : ℕ) (ha : a ∉ (RingHom.ker ρ)^(m+1))
    (hab : a*b ∈ (RingHom.ker ρ)^n) : b ∈ (RingHom.ker ρ)^(n-m) := by
  by_contra hb
  rw [taylor_mem_power_iff_order ρ τ hτ] at ha hb hab
  have ha' := lt_of_not_ge ha
  have hb' := lt_of_not_ge hb
  have hat : (τ a).order ≠ ⊤ := ne_top_of_lt ha'
  have hbt : (τ b).order ≠ ⊤ := ne_top_of_lt hb'
  rw [← ENat.natCast_toNat hat] at ha'
  rw [← ENat.natCast_toNat hbt] at hb'
  have haN : (τ a).order.toNat < m+1 := by exact_mod_cast ha'
  have hbN : (τ b).order.toNat < n-m := by exact_mod_cast hb'
  rw [map_mul,MvPowerSeries.order_mul,← ENat.natCast_toNat hat,
    ← ENat.natCast_toNat hbt,← Nat.cast_add] at hab
  have habN : n ≤ (τ a).order.toNat+(τ b).order.toNat := by exact_mod_cast hab
  omega
theorem standard_smooth_cancel_power {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ R]
    (ρ : R →ₐ[ℂ] ℂ) (a b : R) (n m : ℕ)
    (ha : a ∉ (RingHom.ker ρ)^(m+1)) (hab : a*b ∈ (RingHom.ker ρ)^n) :
    b ∈ (RingHom.ker ρ)^(n-m) := by
  classical
  obtain ⟨ι,σ,hσ,hι,P,hP⟩ := Algebra.IsStandardSmoothOfRelativeDimension.out (n := 2) (R := ℂ) (S := R)
  let := hσ
  let := hι
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite ι
  let e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin 2 := Fintype.equivFinOfCardEq (by
    rw [← hP]
    simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
      Fintype.card_compl_set, Set.card_range_of_injective P.map_inj])
  obtain ⟨q,hq,-,-,hjets,-⟩ := presentation_analytic_realization P e ρ
  exact taylor_cancel_power ρ (analyticTaylor q hq) hjets a b n m ha hab
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 298: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionCurveBound
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
lemma affineComplexPoint_mem (S : Surface) (U : S.scheme.affineOpens)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ) :
    (affineComplexPoint S.structureMap U ρ).left (fieldPoint ℂ) ∈ U.1 := by
  have H := Set.mem_range_self (f := U.2.fromSpec)
    (⟨RingHom.ker ρ,RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(S.scheme,U.1))
  rwa [U.2.range_fromSpec] at H
lemma Surface.etale_cancel_power (S : Surface) (U : S.scheme.affineOpens)
    (t : Fin 2 → Γ(S.scheme,U.1))
    (het : (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ)
    (a b : Γ(S.scheme,U.1)) (n m : ℕ)
    (ha : a ∉ (RingHom.ker ρ)^(m+1)) (hab : a*b ∈ (RingHom.ker ρ)^n) :
    b ∈ (RingHom.ker ρ)^(n-m) := by
  let := (openScalars S.structureMap U.1).toAlgebra
  let : Nonempty U.1 := ⟨⟨_,affineComplexPoint_mem S U ρ⟩⟩
  let φ := MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t
  let : Algebra (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) := φ.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext z
      change openScalars S.structureMap U.1 z = φ (MvPolynomial.C z)
      simp [φ])
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) := het
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ (MvPolynomial (Fin 2) ℂ) :=
    MaximalSeshadri.QuadraticJets.polynomial_binary_standardSmooth
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin 2) ℂ)
      Γ(S.scheme,U.1) := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(S.scheme,U.1) :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 2 0 ℂ (MvPolynomial (Fin 2) ℂ) _
  exact standard_smooth_cancel_power ρ a b n m ha hab
lemma Surface.section_contains_curve_of_order (S : Surface) (M : LineBundle S.scheme)
    (s : O S.scheme ⟶ M.sheaf) (hs : s ≠ 0)
    (U : S.scheme.affineOpens) (e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ) (n : ℕ) (hn : 0 < n)
    (ho : affineCoefficient U e s ∈ (RingHom.ker ρ)^n) :
    ∃ C : IntegralCurve S, pullbackSection C.embedding s = 0 := by
  let p : ComplexPoint S := affineComplexPoint S.structureMap U ρ
  obtain ⟨V,hp,hVU,f,t,het⟩ := S.etale_line_frame_inside M U.1 p.image
    (affineComplexPoint_mem S U ρ)
  obtain ⟨σ,hσ⟩ := affineComplexPoint_factor S.structureMap V p hp
  have ho' := (affineCoefficient_order_restrict_iff S.structureMap U V hVU e f ρ σ
    hσ.symm s n).mp ho
  apply S.section_contains_curve M s hs V f t het σ
  exact (Ideal.pow_le_self (Nat.ne_of_gt hn)) ho'
lemma IntegralCurve.residual_order (S : Surface) (C : IntegralCurve S)
    (J M : LineBundle S.scheme) (ι : J.sheaf ⟶ O S.scheme)
    (hJ : PresentsPullbackIdeal C.embedding.ker (𝟙 S.scheme) J ι)
    (s : O S.scheme ⟶ M.sheaf) (q : O S.scheme ⟶ (J.tensor M).sheaf)
    (hq : q ≫ tensorInclusion J M ι = s)
    (U : S.scheme.affineOpens) (f : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ) (n : ℕ)
    (ho : affineCoefficient U f s ∈ (RingHom.ker ρ)^n) :
    ∃ V : S.scheme.affineOpens,
    ∃ e : (J.tensor M).sheaf.restrict V.1.ι ≅ O V.1.toScheme,
    ∃ σ : letI := (openScalars S.structureMap V.1).toAlgebra;
      Γ(S.scheme,V.1) →ₐ[ℂ] ℂ,
      affineComplexPoint S.structureMap V σ = affineComplexPoint S.structureMap U ρ ∧
      affineCoefficient V e q ∈ (RingHom.ker σ)^
        (n-curveMultiplicity S C (affineComplexPoint S.structureMap U ρ)) := by
  let p : ComplexPoint S := affineComplexPoint S.structureMap U ρ
  obtain ⟨V,hp,hVU,e,t,het⟩ := S.etale_line_frame_inside J U.1 p.image
    (affineComplexPoint_mem S U ρ)
  obtain ⟨σ,hσ⟩ := affineComplexPoint_factor S.structureMap V p hp
  let f' := frameOnSmaller f V.1 hVU
  let g := V.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor V.1.ι).map ι ≫
    (Scheme.Modules.restrictUnitIso V.1.ι).hom))
  refine ⟨V,tensorFrame J M V.1 e f',σ,hσ,?_⟩
  apply S.etale_cancel_power V t het σ g _ n (curveMultiplicity S C p)
  · intro hg
    have hh := C.affine_ideal_not_le_next_multiplicity S V σ
    rw [hσ, InvertibleLocal.presented_frame_equation C.embedding.ker J ι hJ V e] at hh
    exact hh (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))
  · have ho' := (affineCoefficient_order_restrict_iff S.structureMap U V hVU f f' ρ σ
      hσ.symm s n).mp ho
    apply (Ideal.mem_iff_of_associated (affineCoefficient_tensorInclusion J M ι V e f' q)).mpr
    simpa only [hq] using ho'
theorem section_bound_of_curve_bound (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} (p : Configuration S r) (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ C : IntegralCurve S,
      a*(totalMultiplicity S r C p:ℝ) ≤ (curveDegree S L C:ℝ))
    (M : LineBundle S.scheme) (s : O S.scheme ⟶ M.sheaf) (hs : s ≠ 0)
    (U : Fin r → S.scheme.affineOpens)
    (e : ∀ i, M.sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme)
    (ρ : ∀ i, letI := (openScalars S.structureMap (U i).1).toAlgebra;
      Γ(S.scheme,(U i).1) →ₐ[ℂ] ℂ)
    (hρ : ∀ i, affineComplexPoint S.structureMap (U i) (ρ i) = p.val i)
    (n : Fin r → ℕ)
    (ho : ∀ i, affineCoefficient (U i) (e i) s ∈ (RingHom.ker (ρ i))^(n i)) :
    a*(∑ i, n i:ℕ) ≤ (mixedEuler S L M:ℝ) := by
  classical
  suffices H : ∀ d : ℕ, ∀ M : LineBundle S.scheme,
      (mixedEuler S L M).toNat = d →
      ∀ s : O S.scheme ⟶ M.sheaf, s ≠ 0 →
      ∀ U : Fin r → S.scheme.affineOpens,
      ∀ e : ∀ i, M.sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme,
      ∀ ρ : ∀ i, letI := (openScalars S.structureMap (U i).1).toAlgebra;
        Γ(S.scheme,(U i).1) →ₐ[ℂ] ℂ,
      (∀ i, affineComplexPoint S.structureMap (U i) (ρ i) = p.val i) →
      ∀ n : Fin r → ℕ,
      (∀ i, affineCoefficient (U i) (e i) s ∈ (RingHom.ker (ρ i))^(n i)) →
      a*(∑ i, n i:ℕ) ≤ (mixedEuler S L M:ℝ) from
    H _ M rfl s hs U e ρ hρ n ho
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M hd s hs U e ρ hρ n ho
    have hnonneg := S.effective_mixed_nonneg L hL M s hs
    by_cases hz : ∀ i, n i = 0
    · simp only [hz,Finset.sum_const_zero,Nat.cast_zero,mul_zero]
      exact_mod_cast hnonneg
    obtain ⟨i,hi⟩ := not_forall.mp hz
    obtain ⟨C,hCs⟩ := S.section_contains_curve_of_order M s hs (U i) (e i) (ρ i)
      (n i) (Nat.pos_of_ne_zero hi) (ho i)
    obtain ⟨J,ι,hJ⟩ := C.invertible_ideal S
    obtain ⟨q,hq,-⟩ := C.divide_section S J M ι hJ s hCs
    have hq0 : q ≠ 0 := by
      intro hh
      apply hs
      rw [hh,zero_comp] at hq
      exact hq.symm
    have hqnonneg := S.effective_mixed_nonneg L hL (J.tensor M) q hq0
    have heq : mixedEuler S L (J.tensor M) = mixedEuler S L M-curveDegree S L C := by
      rw [mixedEuler_tensor_right S L hL,C.ideal_mixed_degree S L hL J ι hJ L]
      ring
    have hlt : (mixedEuler S L (J.tensor M)).toNat < d := by
      rw [← hd]
      have hpos := C.ample_degree_positive S L hL
      omega
    choose V f σ hσ horders using fun j => C.residual_order S J M ι hJ s q hq
      (U j) (e j) (ρ j) (n j) (ho j)
    have hb := ih _ hlt (J.tensor M) rfl q hq0 V f σ
      (fun j => (hσ j).trans (hρ j))
      (fun j => n j-curveMultiplicity S C (p.val j)) (by
        intro j
        simpa only [hρ j] using horders j)
    have hn : (∑ j, n j:ℕ) ≤ (∑ j, (n j-curveMultiplicity S C (p.val j)):ℕ)+
        totalMultiplicity S r C p := by
      unfold totalMultiplicity
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by omega
    have hn' : (∑ j, n j:ℕ) ≤
        ((∑ j, (n j-curveMultiplicity S C (p.val j)):ℕ):ℝ)+(totalMultiplicity S r C p:ℝ) := by
      exact_mod_cast hn
    have H := mul_le_mul_of_nonneg_left hn' ha
    have hc := hC C
    rw [heq,Int.cast_sub] at hb
    nlinarith only [H,hb,hc]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 299: OAI.AlgebraicGeometry.Seshadri.Geometry.GeneralQuadraticNumerics
section
namespace MaximalSeshadri.EulerNumerics
public def Quadratic (f : ℕ → ℤ) : Prop := ∀ n : ℕ,
  2*f n = (n : ℤ)*((n : ℤ)-1)*(f 2-2*f 1+f 0) +
    2*(n : ℤ)*(f 1-f 0)+2*f 0
lemma Quadratic.reindex (f : ℕ → ℤ) (hf : Quadratic f) (d : ℕ) :
    Quadratic (fun n => f (d*n)) := by
  intro n
  dsimp only
  have h := hf (d*n)
  have h2 := hf (d*2)
  have h1 := hf (d*1)
  simp only [Nat.mul_zero,Nat.mul_one] at h1 ⊢
  push_cast at h h2 h1
  have H : 2*(2*f (d*n) - ((n : ℤ)*((n : ℤ)-1)*(f (d*2)-2*f d+f 0) +
      2*(n : ℤ)*(f d-f 0)+2*f 0)) = 0 := by
    linear_combination 2*h - ((n : ℤ)*((n : ℤ)-1))*h2 +
      (2*(n : ℤ)*((n : ℤ)-2))*h1
  omega
theorem quadratic_of_twisted (f g h : ℕ → ℤ) (d : ℕ) (c j : ℤ)
    (hg : Quadratic g) (hh : Quadratic h)
    (he : ∀ n : ℕ, f n = g n - h (d*n) + c - (d : ℤ)*(n : ℤ)^2*j) :
    Quadratic f := by
  intro n
  have H := hg n
  have H' := Quadratic.reindex h hh d n
  simp only [Nat.mul_zero,Nat.mul_one] at H'
  rw [he n,he 2,he 1,he 0]
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,zero_pow,one_pow,
    Nat.mul_zero,Nat.mul_one]
  linear_combination H-H'
end MaximalSeshadri.EulerNumerics
end
end
section -- MOD 300: OAI.AlgebraicGeometry.Seshadri.Intersection.GeneralSurfaceEuler
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem Surface.arbitrary_power_euler_quadratic (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme) (n : ℕ) :
    2*eulerCharacteristic S.structureMap 2 (M.pow n).sheaf =
      (n : ℤ)*((n : ℤ)-1)*selfIntersection S M +
      2*(n : ℤ)*(eulerCharacteristic S.structureMap 2 M.sheaf -
        eulerCharacteristic S.structureMap 2 (O S.scheme)) +
      2*eulerCharacteristic S.structureMap 2 (O S.scheme) := by
  obtain ⟨d,_,hB⟩ := L.exists_ample_twist M hL
  let B := (L.pow d).tensor M
  let f (n : ℕ) := eulerCharacteristic S.structureMap 2 (M.pow n).sheaf
  let g (n : ℕ) := eulerCharacteristic S.structureMap 2 (B.pow n).sheaf
  let h (n : ℕ) := eulerCharacteristic S.structureMap 2 (L.pow n).sheaf
  have hQ (A : LineBundle S.scheme) (hA : A.IsAmple) :
      EulerNumerics.Quadratic (fun n => eulerCharacteristic S.structureMap 2 (A.pow n).sheaf) := by
    intro j
    dsimp only
    rw [S.euler_power_second_difference A,S.euler_power_one A]
    exact S.power_euler_quadratic A hA j
  have he (j : ℕ) : f j = g j - h (d*j) +
      eulerCharacteristic S.structureMap 2 (O S.scheme) -
      (d : ℤ)*(j : ℤ)^2*mixedEuler S L M := by
    have H := S.twist_euler L hL (M.pow j) (d*j)
    have E := eulerCharacteristic_iso S.structureMap (lineTwistPower L M d j) 2
    change g j = eulerCharacteristic S.structureMap 2 ((L.pow (d*j)).tensor (M.pow j)).sheaf at E
    rw [← E,mixedEuler_pow_right S L hL] at H
    dsimp only [f,h]
    push_cast at H
    linear_combination -H
  have H := EulerNumerics.quadratic_of_twisted f g h d
    (eulerCharacteristic S.structureMap 2 (O S.scheme)) (mixedEuler S L M)
    (hQ B hB) (hQ L hL) he n
  dsimp only [f] at H
  rw [S.euler_power_second_difference M,S.euler_power_one M] at H
  exact H
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 301: OAI.AlgebraicGeometry.Seshadri.Intersection.BivariateSurfaceEuler
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
lemma mixedEuler_self (S : Surface) (L : LineBundle S.scheme) :
    mixedEuler S L L = selfIntersection S L := by
  have h := eulerCharacteristic_iso S.structureMap
    (moduleTensorIso (Iso.refl L.sheaf) (moduleTensorRightUnit L.sheaf)) 2
  change eulerCharacteristic S.structureMap 2 (L.pow 2).sheaf =
    eulerCharacteristic S.structureMap 2 (L.tensor L).sheaf at h
  unfold mixedEuler selfIntersection
  change _ = eulerCharacteristic S.structureMap 2 (L.pow 2).sheaf -
    2*eulerCharacteristic S.structureMap 2 L.sheaf +
      eulerCharacteristic S.structureMap 2 (O S.scheme)
  rw [h]
  ring
theorem Surface.selfIntersection_twist (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme) (a : ℕ) :
    selfIntersection S ((L.pow a).tensor M) =
      (a : ℤ)^2*selfIntersection S L + 2*(a : ℤ)*mixedEuler S L M + selfIntersection S M := by
  let B := (L.pow a).tensor M
  have hb := S.euler_power_second_difference B
  rw [S.euler_power_one] at hb
  have hB2 := eulerCharacteristic_iso S.structureMap (lineTwistPower L M a 2) 2
  have hB1 := S.twist_euler L hL M a
  have h2 := S.twist_euler L hL (M.pow 2) (a*2)
  rw [mixedEuler_pow_right S L hL] at h2
  have hL1 := S.power_euler_quadratic L hL a
  have hL2 := S.power_euler_quadratic L hL (a*2)
  have hM := S.euler_power_second_difference M
  rw [S.euler_power_one] at hM
  change eulerCharacteristic S.structureMap 2 (B.pow 2).sheaf = _ at hB2
  rw [hB2] at hb
  change eulerCharacteristic S.structureMap 2 ((L.pow (a*2)).tensor (M.pow 2)).sheaf -
      2*eulerCharacteristic S.structureMap 2 ((L.pow a).tensor M).sheaf +
      eulerCharacteristic S.structureMap 2 (O S.scheme) = selfIntersection S B at hb
  change eulerCharacteristic S.structureMap 2 (M.pow 2).sheaf -
      2*eulerCharacteristic S.structureMap 2 M.sheaf +
      eulerCharacteristic S.structureMap 2 (O S.scheme) = selfIntersection S M at hM
  push_cast at h2 hL1 hL2
  rw [h2,hB1] at hb
  nlinarith only [hb,hL2,hL1,hM]
theorem Surface.selfIntersection_pow (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme) (b : ℕ) :
    selfIntersection S (M.pow b) = (b : ℤ)^2*selfIntersection S M := by
  have h := S.euler_power_second_difference (M.pow b)
  rw [S.euler_power_one] at h
  have he := eulerCharacteristic_iso S.structureMap (linePowerMul M b 2) 2
  change eulerCharacteristic S.structureMap 2 ((M.pow b).pow 2).sheaf =
    eulerCharacteristic S.structureMap 2 (M.pow (b*2)).sheaf at he
  rw [he] at h
  have h₁ := S.arbitrary_power_euler_quadratic L hL M b
  have h₂ := S.arbitrary_power_euler_quadratic L hL M (b*2)
  change eulerCharacteristic S.structureMap 2 (M.pow (b*2)).sheaf -
      2*eulerCharacteristic S.structureMap 2 (M.pow b).sheaf +
      eulerCharacteristic S.structureMap 2 (O S.scheme) = selfIntersection S (M.pow b) at h
  push_cast at h₂
  nlinarith only [h,h₂,h₁]
theorem Surface.selfIntersection_twist_pow (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (J : LineBundle S.scheme) (a b : ℕ) :
    selfIntersection S ((L.pow a).tensor (J.pow b)) =
      (a : ℤ)^2*selfIntersection S L + 2*(a : ℤ)*(b : ℤ)*mixedEuler S L J +
        (b : ℤ)^2*selfIntersection S J := by
  rw [S.selfIntersection_twist L hL,mixedEuler_pow_right S L hL,
    S.selfIntersection_pow L hL]
  ring
lemma mixedEuler_twist_pow (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (J : LineBundle S.scheme) (a b : ℕ) :
    mixedEuler S L ((L.pow a).tensor (J.pow b)) =
      (a : ℤ)*selfIntersection S L + (b : ℤ)*mixedEuler S L J := by
  rw [mixedEuler_tensor_right S L hL,mixedEuler_pow_right S L hL,
    mixedEuler_pow_right S L hL,mixedEuler_self]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 302: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.PowerIdeal
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
variable {X : Scheme.{0}}
public def idealPowerInclusion (J : LineBundle X) (ι : J.sheaf ⟶ O X) :
    ∀ n : ℕ, (J.pow n).sheaf ⟶ O X
  | 0 => 𝟙 _
  | n+1 => tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n
lemma idealPowerInclusion_mono (J : LineBundle X) (ι : J.sheaf ⟶ O X) [Mono ι]
    (n : ℕ) : Mono (idealPowerInclusion J ι n) := by
  induction n with
  | zero => change Mono (𝟙 (O X)); infer_instance
  | succ n ih =>
    let := ih
    let := tensorInclusion_mono J (J.pow n) ι
    change Mono (tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n)
    infer_instance
public def idealPowerFrame (J : LineBundle X) (U : X.Opens)
    (e : J.sheaf.restrict U.ι ≅ O U.toScheme) :
    ∀ n : ℕ, (J.pow n).sheaf.restrict U.ι ≅ O U.toScheme
  | 0 => Scheme.Modules.restrictUnitIso U.ι
  | n+1 => tensorFrame J (J.pow n) U e (idealPowerFrame J U e n)
public def affineMapCoefficient {M N : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme) (a : M ⟶ N) : Γ(X,U.1) :=
  U.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map a ≫ f.hom))
lemma affineMapCoefficient_comp {M N P : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme)
    (g : P.restrict U.1.ι ≅ O U.1.toScheme) (a : M ⟶ N) (b : N ⟶ P) :
    affineMapCoefficient U e g (a ≫ b) =
      affineMapCoefficient U e f a * affineMapCoefficient U f g b := by
  unfold affineMapCoefficient
  rw [← map_mul,← endValue_comp]
  simp only [Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]
lemma affineCoefficient_map {M N : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme) (s : O X ⟶ M) (a : M ⟶ N) :
    affineCoefficient U f (s ≫ a) =
      affineCoefficient U e s * affineMapCoefficient U e f a := by
  unfold affineCoefficient affineMapCoefficient
  rw [← map_mul]
  congr 1
  rw [show restrictSection U.1.ι (s ≫ a) = restrictSection U.1.ι s ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map a by
        exact (congrArg (fun morphism =>
          (Scheme.Modules.restrictUnitIso U.1.ι).inv ≫ morphism)
          ((Scheme.Modules.restrictFunctor U.1.ι).map_comp s a)).trans
          (Category.assoc _ _ _).symm]
  exact coefficient_postcompose e f _ _
lemma idealPowerInclusion_ideal (J : LineBundle X) (ι : J.sheaf ⟶ O X)
    (U : X.affineOpens) (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) (n : ℕ) :
    Ideal.span {affineMapCoefficient U (idealPowerFrame J U.1 e n)
      (Scheme.Modules.restrictUnitIso U.1.ι) (idealPowerInclusion J ι n)} =
      (Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) ι})^n := by
  let unitFrame : (O X).restrict U.1.ι ≅ O U.1.toScheme :=
    Scheme.Modules.restrictUnitIso U.1.ι
  change Ideal.span {affineMapCoefficient U (idealPowerFrame J U.1 e n)
    unitFrame (idealPowerInclusion J ι n)} = (Ideal.span {affineMapCoefficient U e unitFrame ι})^n
  induction n with
  | zero =>
    change Ideal.span {affineMapCoefficient U unitFrame unitFrame (𝟙 (O X))} = _
    have hidentity : affineMapCoefficient U unitFrame unitFrame (𝟙 (O X)) = 1 := by
      let restrictionFunctor : X.Modules ⥤ U.1.toScheme.Modules :=
        Scheme.Modules.restrictFunctor U.1.ι
      change U.1.topIso.hom (endValue
        (unitFrame.inv ≫ restrictionFunctor.map (𝟙 (O X)) ≫ unitFrame.hom)) = 1
      rw [restrictionFunctor.map_id, Category.id_comp, unitFrame.inv_hom_id,
        endValue_id, map_one]
    rw [hidentity, Ideal.span_singleton_one, pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    change Ideal.span {affineMapCoefficient U (tensorFrame J (J.pow n) U.1 e (idealPowerFrame J U.1 e n))
      unitFrame (tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n)} = _
    rw [affineMapCoefficient_comp U (tensorFrame J (J.pow n) U.1 e (idealPowerFrame J U.1 e n))
      (idealPowerFrame J U.1 e n) unitFrame (tensorInclusion J (J.pow n) ι)
      (idealPowerInclusion J ι n),
      ← Ideal.span_singleton_mul_span_singleton,ih]
    rw [show Ideal.span {affineMapCoefficient U (tensorFrame J (J.pow n) U.1 e (idealPowerFrame J U.1 e n))
      (idealPowerFrame J U.1 e n) (tensorInclusion J (J.pow n) ι)} =
      Ideal.span {affineMapCoefficient U e unitFrame ι} from
        tensor_inclusion_ideal J (J.pow n) ι U e (idealPowerFrame J U.1 e n)]
    rw [pow_succ']
lemma affineCoefficient_map_order {M N : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme) (s : O X ⟶ M) (a : M ⟶ N)
    (I : Ideal Γ(X,U.1)) (u v : ℕ)
    (hs : affineCoefficient U e s ∈ I^u)
    (ha : Ideal.span {affineMapCoefficient U e f a} ≤ I^v) :
    affineCoefficient U f (s ≫ a) ∈ I^(u+v) := by
  rw [affineCoefficient_map U e, pow_add]
  exact Ideal.mul_mem_mul hs (ha (Ideal.subset_span (Set.mem_singleton _)))
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 303: OAI.AlgebraicGeometry.Seshadri.Divisors.IdealSectionLifting
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
variable {X Y : Scheme.{0}}
lemma pullback_affine_coefficient (f : Y ⟶ X) (V : X.affineOpens)
    {M : X.Modules} (e : M.restrict V.1.ι ≅ O V.1.toScheme) :
    ∃ eF : ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ V.1).ι ≅
      O (f ⁻¹ᵁ V.1).toScheme,
      ∀ (W : Y.affineOpens) (h : W.1 ≤ f ⁻¹ᵁ V.1) (s : O X ⟶ M),
        affineCoefficient W (frameOnSmaller eF W.1 h) (pullbackSection f s) =
          f.appLE V.1 W.1 h (affineCoefficient V e s) := by
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame_all f V.1 e
  refine ⟨eF,fun W h s => ?_⟩
  unfold affineCoefficient
  rw [frameOnSmaller_coefficient,he s]
  have hmap : (f.resLE V.1 W.1 h).appTop ≫ W.1.topIso.hom =
      V.1.topIso.hom ≫ f.appLE V.1 W.1 h :=
    (arrowResLEAppIso f V.1 W.1 h).hom.w.symm
  exact congrArg (fun restriction : Γ(V.1.toScheme, ⊤) ⟶ Γ(Y, W.1) =>
    restriction (coefficient e (restrictSection V.1.ι s))) hmap
lemma InvertibleLocal.pullback_frame_equation {I : X.IdealSheafData} {f : Y ⟶ X}
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι)
    (U : Y.affineOpens) (V : X.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    (I.ideal V).map (f.appLE V.1 U.1 hUV).hom =
      Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) ι} := by
  let g : O U.1.toScheme ⟶ O U.1.toScheme :=
    e.inv ≫ MaximalSeshadri.InvertibleLocal.restrictedInclusion J ι U.1.ι
  have H : ((I.comap f).comap U.1.ι).ideal ⟨⊤,isAffineOpen_top _⟩ =
      Ideal.span {endValue g} := by
    change _ = Ideal.span {UnitEndomorphism.equation g ⊤}
    rw [← UnitEndomorphism.image_principal g ⊤,
      ← MaximalSeshadri.InvertibleLocal.restricted_image_on_chart J ι hJ U.1.ι
        ⟨⊤,isAffineOpen_top _⟩ V (by simpa only [Scheme.Opens.ι_image_top] using hUV)]
    ext r
    change (∃ s, (MaximalSeshadri.InvertibleLocal.restrictedInclusion J ι U.1.ι).val.app (.op ⊤) s = r) ↔
      ∃ s, (MaximalSeshadri.InvertibleLocal.restrictedInclusion J ι U.1.ι).val.app (.op ⊤)
        (e.inv.val.app (.op ⊤) s) = r
    constructor
    · rintro ⟨s,hs⟩
      refine ⟨e.hom.val.app (.op ⊤) s,?_⟩
      have ht : e.inv.val.app (.op ⊤) (e.hom.val.app (.op ⊤) s) = s :=
        congrArg (fun k : J.sheaf.restrict U.1.ι ⟶ J.sheaf.restrict U.1.ι =>
          k.val.app (.op ⊤) s) e.hom_inv_id
      rw [ht]; exact hs
    · rintro ⟨s,hs⟩; exact ⟨e.inv.val.app (.op ⊤) s,hs⟩
  rw [IdealPullback.comap_ι_top,IdealPullback.comap_ideal I f U V hUV] at H
  have H' := congrArg (Ideal.map U.1.topIso.hom.hom) H
  rw [Ideal.map_map,Ideal.map_span,Set.image_singleton] at H'
  have hi : U.1.topIso.hom.hom.comp U.1.topIso.inv.hom = RingHom.id _ := by
    ext x; exact U.1.topIso.inv_hom_id_apply x
  rw [hi,Ideal.map_id] at H'
  exact H'
lemma ideal_power_tensor_equation (f : Y ⟶ X) (I : X.IdealSheafData)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι)
    (M : LineBundle Y) (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (d : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Ideal.span {affineMapCoefficient U
      (tensorFrame (J.pow n) M U.1 (idealPowerFrame J U.1 d n) e) e
      (tensorInclusion (J.pow n) M (idealPowerInclusion J ι n))} =
      ((I.ideal V)^n).map (f.appLE V.1 U.1 hUV).hom := by
  trans Ideal.span {affineMapCoefficient U (idealPowerFrame J U.1 d n)
    (Scheme.Modules.restrictUnitIso U.1.ι) (idealPowerInclusion J ι n)}
  · exact tensor_inclusion_ideal (J.pow n) M (idealPowerInclusion J ι n) U _ e
  rw [idealPowerInclusion_ideal,← InvertibleLocal.pullback_frame_equation J ι hJ U V hUV,
    Ideal.map_pow]
theorem lift_section_of_local_ideal_power (f : Y ⟶ X) (I : X.IdealSheafData)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι)
    (M : LineBundle X) (n : ℕ) (s : O X ⟶ M.sheaf)
    (hs : ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧
      ∃ e : M.sheaf.restrict V.1.ι ≅ O V.1.toScheme,
        affineCoefficient V e s ∈ (I.ideal V)^n) :
    ∃! q : O Y ⟶ ((J.pow n).tensor (M.pullback f)).sheaf,
      q ≫ tensorInclusion (J.pow n) (M.pullback f) (idealPowerInclusion J ι n) =
        pullbackSection f s := by
  let hmono : Mono (C := Y.Modules) (idealPowerInclusion J ι n) :=
    @idealPowerInclusion_mono Y J ι hJ.1 n
  let : Mono (C := Y.Modules)
      (tensorInclusion (J.pow n) (M.pullback f) (idealPowerInclusion J ι n)) :=
    @tensorInclusion_mono Y (J.pow n) (M.pullback f) (idealPowerInclusion J ι n) hmono
  apply global_division_of_local_lifts
  intro y
  obtain ⟨V,hyV,eV,hsV⟩ := hs (f y)
  obtain ⟨eF,heF⟩ := pullback_affine_coefficient f V eV
  obtain ⟨W,hyW,⟨eW⟩⟩ := J.locallyRankOne y
  obtain ⟨_,⟨U₀,hU₀,rfl⟩,hyU,hUW⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ W ⊓ f ⁻¹ᵁ V.1 from ⟨hyW,hyV⟩) (W ⊓ f ⁻¹ᵁ V.1).isOpen
  let U : Y.affineOpens := ⟨U₀,hU₀⟩
  let d := frameOnSmaller eW U.1 (fun z hz => (hUW hz).1)
  let e : (M.pullback f).sheaf.restrict U.1.ι ≅ O U.1.toScheme :=
    frameOnSmaller eF U.1 (fun z hz => (hUW hz).2)
  let d' := idealPowerFrame J U.1 d n
  have hm : affineCoefficient U e (pullbackSection f s) ∈
      Ideal.span {affineMapCoefficient U (tensorFrame (J.pow n) (M.pullback f) U.1 d' e)
        e (tensorInclusion (J.pow n) (M.pullback f) (idealPowerInclusion J ι n))} := by
    dsimp only [d']
    rw [ideal_power_tensor_equation f I J ι hJ (M.pullback f) n U V
      (fun z hz => (hUW hz).2) d e]
    have hcoeff : affineCoefficient U e (pullbackSection f s) =
        f.appLE V.1 U.1 (fun z hz => (hUW hz).2) (affineCoefficient V eV s) :=
      heF U (fun z hz => (hUW hz).2) s
    rw [hcoeff]
    exact Ideal.mem_map_of_mem _ hsV
  refine ⟨U.1,hyU,?_⟩
  apply framed_local_division (tensorFrame (J.pow n) (M.pullback f) U.1 d' e) e
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hm
  rw [Ideal.mem_span_singleton]
  refine ⟨U.1.topIso.inv a,?_⟩
  have H := congrArg U.1.topIso.inv ha
  simpa only [affineCoefficient,affineMapCoefficient,map_mul,U.1.topIso.hom_inv_id_apply] using H
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 304: OAI.AlgebraicGeometry.Seshadri.Intersection.IdealProductDegree
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma lift_of_local_module_lifts {M N P : X.Modules} (ι : N ⟶ P) [Mono ι]
    (s : M ⟶ P) (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ t : M.restrict U.ι ⟶ N.restrict U.ι,
        t ≫ (Scheme.Modules.restrictFunctor U.ι).map ι =
          (Scheme.Modules.restrictFunctor U.ι).map s) :
    ∃ t : M ⟶ N, t ≫ ι = s := by
  have hz : s ≫ cokernel.π ι = 0 := by
    apply MaximalSeshadri.ModuleLocal.eq_zero_of_local
    intro x
    obtain ⟨U,hx,t,ht⟩ := hs x
    refine ⟨U,hx,?_⟩
    rw [Functor.map_comp,← ht,Category.assoc,← Functor.map_comp,
      cokernel.condition,Functor.map_zero,comp_zero]
  exact ⟨Abelian.monoLift _ s hz,Abelian.monoLift_comp _ s hz⟩
lemma ideal_inclusion_lift (A B : LineBundle X) (a : A.sheaf ⟶ O X)
    (b : B.sheaf ⟶ O X) [Mono b]
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : A.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ f : B.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) a} ≤
        Ideal.span {affineMapCoefficient U f (Scheme.Modules.restrictUnitIso U.1.ι) b}) :
    ∃ φ : A.sheaf ⟶ B.sheaf, φ ≫ b = a := by
  apply lift_of_local_module_lifts b a
  intro x
  obtain ⟨U,hx,e,f,hh⟩ := h x
  have hm := hh (Ideal.subset_span (Set.mem_singleton
    (affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) a)))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨t,ht⟩ := framed_local_division f (Scheme.Modules.restrictUnitIso U.1.ι)
    ((Scheme.Modules.restrictFunctor U.1.ι).map b)
    (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map a) (by
      rw [Ideal.mem_span_singleton]
      refine ⟨U.1.topIso.inv c,?_⟩
      have H := congrArg U.1.topIso.inv hc
      simpa only [affineMapCoefficient,map_mul,U.1.topIso.hom_inv_id_apply,
        coefficient,Category.assoc] using H)
  refine ⟨U.1,hx,e.hom ≫ t,?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun morphism : O U.1.toScheme ⟶ (O X).restrict U.1.ι =>
      e.hom ≫ morphism) ht).trans (e.hom_inv_id_assoc _))
lemma ideal_inclusions_iso (A B : LineBundle X) (a : A.sheaf ⟶ O X)
    (b : B.sheaf ⟶ O X) [Mono a] [Mono b]
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : A.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ f : B.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) a} =
        Ideal.span {affineMapCoefficient U f (Scheme.Modules.restrictUnitIso U.1.ι) b}) :
    Nonempty (A.sheaf ≅ B.sheaf) := by
  obtain ⟨φ,hφ⟩ := ideal_inclusion_lift A B a b (fun x => by
    obtain ⟨U,hx,e,f,he⟩ := h x
    exact ⟨U,hx,e,f,he.le⟩)
  obtain ⟨ψ,hψ⟩ := ideal_inclusion_lift B A b a (fun x => by
    obtain ⟨U,hx,e,f,he⟩ := h x
    exact ⟨U,hx,f,e,he.ge⟩)
  exact ⟨⟨φ,ψ,by apply (cancel_mono a).mp; simp [Category.assoc,hφ,hψ],
    by apply (cancel_mono b).mp; simp [Category.assoc,hφ,hψ]⟩⟩
public def finiteTensor : (n : ℕ) → (Fin n → LineBundle X) → LineBundle X
  | 0, _ => { sheaf := O X, locallyRankOne := fun x =>
      ⟨⊤,by trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩ }
  | n+1, J => (J 0).tensor (finiteTensor n (fun i => J i.succ))
public def finiteTensorInclusion : (n : ℕ) → (J : Fin n → LineBundle X) →
    (∀ i, (J i).sheaf ⟶ O X) → ((finiteTensor n J).sheaf ⟶ O X)
  | 0, _, _ => 𝟙 _
  | n+1, J, a => tensorInclusion (J 0) (finiteTensor n (fun i => J i.succ)) (a 0) ≫
      finiteTensorInclusion n (fun i => J i.succ) (fun i => a i.succ)
lemma finiteTensorInclusion_mono (n : ℕ) (J : Fin n → LineBundle X)
    (a : ∀ i, (J i).sheaf ⟶ O X) (ha : ∀ i, Mono (a i)) :
    Mono (finiteTensorInclusion n J a) := by
  induction n with
  | zero => change Mono (𝟙 _); infer_instance
  | succ n ih =>
    exact mono_comp'
      (@tensorInclusion_mono X (J 0) (finiteTensor n (fun i => J i.succ)) (a 0) (ha 0))
      (ih (fun i => J i.succ) (fun i => a i.succ) (fun i => ha i.succ))
public def finiteTensorFrame (U : X.Opens) : (n : ℕ) → (J : Fin n → LineBundle X) →
    (∀ i, (J i).sheaf.restrict U.ι ≅ O U.toScheme) →
    ((finiteTensor n J).sheaf.restrict U.ι ≅ O U.toScheme)
  | 0, _, _ => Scheme.Modules.restrictUnitIso U.ι
  | n+1, J, e => tensorFrame (J 0) (finiteTensor n (fun i => J i.succ)) U (e 0)
      (finiteTensorFrame U n (fun i => J i.succ) (fun i => e i.succ))
lemma finiteTensorInclusion_ideal (U : X.affineOpens) (n : ℕ) (J : Fin n → LineBundle X)
    (a : ∀ i, (J i).sheaf ⟶ O X)
    (e : ∀ i, (J i).sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Ideal.span {affineMapCoefficient U (finiteTensorFrame U.1 n J e)
      (Scheme.Modules.restrictUnitIso U.1.ι) (finiteTensorInclusion n J a)} =
    ∏ i : Fin n, Ideal.span {affineMapCoefficient U (e i) (Scheme.Modules.restrictUnitIso U.1.ι) (a i)} := by
  let unitFrame : (O X).restrict U.1.ι ≅ O U.1.toScheme :=
    Scheme.Modules.restrictUnitIso U.1.ι
  change Ideal.span {affineMapCoefficient U (finiteTensorFrame U.1 n J e)
    unitFrame (finiteTensorInclusion n J a)} =
    ∏ i : Fin n, Ideal.span {affineMapCoefficient U (e i) unitFrame (a i)}
  induction n with
  | zero =>
    change Ideal.span {affineMapCoefficient U unitFrame unitFrame (𝟙 (O X))} = _
    have hidentity : affineMapCoefficient U unitFrame unitFrame (𝟙 (O X)) = 1 := by
      let restrictionFunctor : X.Modules ⥤ U.1.toScheme.Modules :=
        Scheme.Modules.restrictFunctor U.1.ι
      change U.1.topIso.hom (endValue
        (unitFrame.inv ≫ restrictionFunctor.map (𝟙 (O X)) ≫ unitFrame.hom)) = 1
      rw [restrictionFunctor.map_id,Category.id_comp,unitFrame.inv_hom_id,
        endValue_id,map_one]
    simp only [hidentity,Ideal.span_singleton_one,Fin.prod_univ_zero,Ideal.one_eq_top]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change Ideal.span {affineMapCoefficient U (tensorFrame (J 0)
      (finiteTensor n (fun i => J i.succ)) U.1 (e 0)
      (finiteTensorFrame U.1 n (fun i => J i.succ) (fun i => e i.succ)))
      unitFrame (tensorInclusion (J 0) (finiteTensor n (fun i => J i.succ)) (a 0) ≫
        finiteTensorInclusion n (fun i => J i.succ) (fun i => a i.succ))} = _
    rw [affineMapCoefficient_comp U _
      (finiteTensorFrame U.1 n (fun i => J i.succ) (fun i => e i.succ)) unitFrame
      (tensorInclusion (J 0) (finiteTensor n (fun i => J i.succ)) (a 0))
      (finiteTensorInclusion n (fun i => J i.succ) (fun i => a i.succ)),
      ← Ideal.span_singleton_mul_span_singleton,ih]
    congr 1
    exact tensor_inclusion_ideal _ _ _ _ _ _
lemma finite_common_frames {α : Type} [Fintype α] (J : α → LineBundle X)
    (x : X) (W : X.Opens) (hxW : x ∈ W) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ U.1 ≤ W ∧
      Nonempty (∀ i, (J i).sheaf.restrict U.1.ι ≅ O U.1.toScheme) := by
  classical
  choose V hx e using fun i => (J i).locallyRankOne x
  let V' := W ⊓ ⨅ i, V i
  have hx' : x ∈ V' := ⟨hxW,by rw [Opens.coe_iInf]; exact Set.mem_iInter.mpr hx⟩
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hx'
  refine ⟨⟨U,hU⟩,hxU,hUV.trans inf_le_left,⟨fun i =>
    frameOnSmaller (Classical.choice (e i)) U (hUV.trans (inf_le_right.trans (iInf_le V i)))⟩⟩
lemma idealSheaf_prod_ideal {α : Type*} (s : Finset α) (I : α → X.IdealSheafData)
    (U : X.affineOpens) : (∏ i ∈ s, I i).ideal U = ∏ i ∈ s, (I i).ideal U := by
  classical
  induction s using Finset.induction with
  | empty => simp [Scheme.IdealSheafData.ideal_top]
  | insert a s ha ih => simp only [Finset.prod_insert ha,Scheme.IdealSheafData.ideal_mul,
      Pi.mul_apply,ih]
lemma curveDegree_finiteTensor (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (n : ℕ) (J : Fin n → LineBundle S.scheme) (C : IntegralCurve S) :
    curveDegree S (finiteTensor n J) C = ∑ i, curveDegree S (J i) C := by
  induction n with
  | zero =>
    change curveDegree S (A.pow 0) C = _
    rw [curveDegree_pow S A hA]
    simp
  | succ n ih =>
    change curveDegree S ((J 0).tensor (finiteTensor n (fun i => J i.succ))) C = _
    rw [curveDegree_tensor S A hA,ih,Fin.sum_univ_succ]
theorem PointBlowup.total_ideal_degree (S : Surface) {r : ℕ} {p : Configuration S r}
    (B : PointBlowup S r p) (A : LineBundle B.surface.scheme) (hA : A.IsAmple)
    (J : LineBundle B.surface.scheme) (ι : J.sheaf ⟶ O B.surface.scheme)
    (hJ : PresentsPullbackIdeal (centreIdeal S r p) B.projection J ι)
    (C : IntegralCurve B.surface) :
    curveDegree B.surface J C = ∑ i,curveDegree B.surface (B.exceptionalIdeal i) C := by
  classical
  let T := finiteTensor r B.exceptionalIdeal
  let a := finiteTensorInclusion r B.exceptionalIdeal B.exceptionalInclusion
  let : Mono (C := B.surface.scheme.Modules) ι := hJ.1
  let : Mono (C := B.surface.scheme.Modules) a :=
    finiteTensorInclusion_mono r B.exceptionalIdeal B.exceptionalInclusion
    (fun i => (B.exceptionalPullback i).1)
  obtain ⟨e⟩ := ideal_inclusions_iso J T ι a (fun y => by
    obtain ⟨V,hV,hyV,-⟩ := exists_isAffineOpen_mem_and_subset
      (show B.projection y ∈ (⊤ : S.scheme.Opens) from trivial)
    let VV : S.scheme.affineOpens := ⟨V,hV⟩
    obtain ⟨W,hyW,⟨eW⟩⟩ := J.locallyRankOne y
    obtain ⟨U,hyU,hUW,⟨f⟩⟩ := finite_common_frames B.exceptionalIdeal y
      (W ⊓ B.projection ⁻¹ᵁ V) ⟨hyW,hyV⟩
    let eU := frameOnSmaller eW U.1 (hUW.trans inf_le_left)
    refine ⟨U,hyU,eU,finiteTensorFrame U.1 r B.exceptionalIdeal f,?_⟩
    refine (InvertibleLocal.pullback_frame_equation J ι hJ U VV
      (hUW.trans inf_le_right) eU).symm.trans ?_
    refine Eq.trans ?_ (finiteTensorInclusion_ideal U r B.exceptionalIdeal
      B.exceptionalInclusion f).symm
    change ((∏ i, (p.val i).left.ker).ideal VV).map _ = _
    rw [idealSheaf_prod_ideal,show Ideal.map _ (∏ i, (p.val i).left.ker.ideal VV) =
      ∏ i, Ideal.map _ ((p.val i).left.ker.ideal VV) from
        map_prod (Ideal.mapHom _) _ _]
    apply Finset.prod_congr rfl
    intro i hi
    exact InvertibleLocal.pullback_frame_equation _ _ (B.exceptionalPullback i) U VV
      (hUW.trans inf_le_right) (f i))
  have he : curveDegree B.surface J C = curveDegree B.surface T C := by
    unfold curveDegree
    rw [eulerCharacteristic_iso (C.embedding ≫ B.surface.structureMap)
      ((Scheme.Modules.pullback C.embedding).mapIso e) 1]
  rw [he]
  exact curveDegree_finiteTensor B.surface A hA r B.exceptionalIdeal C
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 305: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.IdealContractionMembership
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
variable {X Y : Scheme.{0}}
lemma IdealSheafData.mem_map_of_local (I : Y.IdealSheafData) (f : Y ⟶ X)
    [QuasiCompact f] (V : X.affineOpens) (a : Γ(X,V.1))
    (h : ∀ y : Y, f y ∈ V.1 → ∃ U : Y.affineOpens, y ∈ U.1 ∧
      ∃ hUV : U.1 ≤ f ⁻¹ᵁ V.1, f.appLE V.1 U.1 hUV a ∈ I.ideal U) :
    a ∈ (I.map f).ideal V := by
  rw [Scheme.IdealSheafData.map,Scheme.Hom.ker_apply,RingHom.mem_ker]
  apply I.subscheme.IsSheaf.section_ext
  intro z hz
  obtain ⟨U,hzU,hUV,ha⟩ := h (I.subschemeι z) hz
  refine ⟨I.subschemeι ⁻¹ᵁ U.1,I.subschemeι.preimage_mono hUV,hzU,?_⟩
  simp only [homOfLE_leOfHom,map_zero]
  have hh : I.subschemeι.app U.1 (f.appLE V.1 U.1 hUV a) = 0 := by
    rw [← RingHom.mem_ker,I.ker_subschemeι_app U]
    exact ha
  change ((I.subschemeι ≫ f).appLE V.1 (I.subschemeι ⁻¹ᵁ U.1)
    (I.subschemeι.preimage_mono hUV)) a = 0
  have hcomp : (I.subschemeι ≫ f).appLE V.1 (I.subschemeι ⁻¹ᵁ U.1)
      (I.subschemeι.preimage_mono hUV) =
      f.appLE V.1 U.1 hUV ≫ I.subschemeι.app U.1 := by
    rw [I.subschemeι.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE I.subschemeι f V.1 U.1
      (I.subschemeι ⁻¹ᵁ U.1) hUV le_rfl).symm
  rw [hcomp]
  exact hh
theorem descended_section_ideal_power (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
    (hJ : PresentsPullbackIdeal I f J ι) (n : ℕ)
    (hc : ((I.comap f)^n).map f = I^n)
    (M : LineBundle X) (s : O X ⟶ M.sheaf)
    (q : O Y ⟶ ((J.pow n).tensor (M.pullback f)).sheaf)
    (hq : q ≫ tensorInclusion (J.pow n) (M.pullback f) (idealPowerInclusion J ι n) =
      pullbackSection f s)
    (V : X.affineOpens) (eV : M.sheaf.restrict V.1.ι ≅ O V.1.toScheme) :
    affineCoefficient V eV s ∈ I.ideal V^n := by
  change affineCoefficient V eV s ∈ (I^n).ideal V
  rw [← hc]
  apply IdealSheafData.mem_map_of_local
  obtain ⟨eF,heF⟩ := pullback_affine_coefficient f V eV
  intro y hy
  obtain ⟨W,hyW,⟨eW⟩⟩ := J.locallyRankOne y
  obtain ⟨U₀,hU₀,hyU,hUW⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ W ⊓ f ⁻¹ᵁ V.1 from ⟨hyW,hy⟩)
  let U : Y.affineOpens := ⟨U₀,hU₀⟩
  let hUV : U.1 ≤ f ⁻¹ᵁ V.1 := hUW.trans inf_le_right
  let d : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme :=
    frameOnSmaller eW U.1 (hUW.trans inf_le_left)
  let e : (M.pullback f).sheaf.restrict U.1.ι ≅ O U.1.toScheme :=
    frameOnSmaller eF U.1 hUV
  refine ⟨U,hyU,hUV,?_⟩
  change _ ∈ ((I.comap f).ideal U)^n
  rw [IdealPullback.comap_ideal I f U V hUV,← Ideal.map_pow,
    ← ideal_power_tensor_equation f I J ι hJ (M.pullback f) n U V hUV d e,
    ← heF U hUV s,← hq]
  let inclusion : ((J.pow n).tensor (M.pullback f)).sheaf ⟶ (M.pullback f).sheaf :=
    tensorInclusion (J.pow n) (M.pullback f) (idealPowerInclusion J ι n)
  let tensorLocalFrame :=
    tensorFrame (J.pow n) (M.pullback f) U.1 (idealPowerFrame J U.1 d n) e
  change affineCoefficient U e (q ≫ inclusion) ∈
    Ideal.span {affineMapCoefficient U tensorLocalFrame e inclusion}
  rw [affineCoefficient_map U tensorLocalFrame e q inclusion]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 306: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.PointIdealMembership
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
variable {X Y Z : Scheme.{0}}
lemma ker_comap_open_comp (q : Z ⟶ Y) (j : Y ⟶ X) [IsOpenImmersion j]
    [IsClosedImmersion (q ≫ j)] : (q ≫ j).ker.comap j = q.ker := by
  have hr : Set.range (q ≫ j) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩; exact ⟨q z,rfl⟩
  have he : IsOpenImmersion.lift j (q ≫ j) hr = q := by
    symm; exact IsOpenImmersion.lift_uniq j (q ≫ j) hr q rfl
  have hp := IsOpenImmersion.isPullback_lift_id (q ≫ j) j hr
  rw [he] at hp
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso hp.isoPullback.hom, hp.isoPullback_hom_fst]
lemma affineComplexPoint_ideal (g : X ⟶ complexBase) (U : X.affineOpens)
    (ρ : letI := (openScalars g U.1).toAlgebra; Γ(X,U.1) →ₐ[ℂ] ℂ) :
    (affineComplexPoint g U ρ).left.ker.ideal U = RingHom.ker ρ := by
  let := (openScalars g U.1).toAlgebra
  have : IsClosedImmersion (affineComplexPoint g U ρ).left :=
    isClosedImmersion_of_comp_eq_id g _ (affineComplexPoint g U ρ).w
  apply IdealPullback.specIdeal_injective
  rw [← IdealPullback.comap_fromSpec]
  change (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ U.2.fromSpec).ker.comap U.2.fromSpec = _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ U.2.fromSpec) :=
    inferInstanceAs (IsClosedImmersion (affineComplexPoint g U ρ).left)
  let : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  rw [ker_comap_open_comp,IdealPullback.specMap_ker]
  rfl
lemma ideal_eq_on_smaller {I J : X.IdealSheafData} (W : X.Opens)
    (hIJ : I.comap W.ι = J.comap W.ι) (V : X.affineOpens) (hVW : V.1 ≤ W) :
    I.ideal V = J.ideal V := by
  have hr : Set.range V.2.fromSpec ⊆ Set.range W.ι := by
    rw [V.2.range_fromSpec,Scheme.Opens.range_ι]
    exact hVW
  let f := IsOpenImmersion.lift W.ι V.2.fromSpec hr
  have hf : f ≫ W.ι = V.2.fromSpec := IsOpenImmersion.lift_fac _ _ _
  apply IdealPullback.specIdeal_injective
  rw [← IdealPullback.comap_fromSpec,← IdealPullback.comap_fromSpec,← hf,
    Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp,hIJ]
lemma centre_local_power_membership (S : Surface) {r : ℕ} (p : Configuration S r)
    (M : LineBundle S.scheme) (n : ℕ) (s : O S.scheme ⟶ M.sheaf)
    (U : Fin r → S.scheme.affineOpens)
    (e : ∀ i, M.sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme)
    (ρ : ∀ i, letI := (openScalars S.structureMap (U i).1).toAlgebra;
      Γ(S.scheme,(U i).1) →ₐ[ℂ] ℂ)
    (hρ : ∀ i, affineComplexPoint S.structureMap (U i) (ρ i) = p.val i)
    (hs : ∀ i, affineCoefficient (U i) (e i) s ∈ (RingHom.ker (ρ i))^n) :
    ∀ x : S.scheme, ∃ V : S.scheme.affineOpens, x ∈ V.1 ∧
      ∃ eV : M.sheaf.restrict V.1.ι ≅ O V.1.toScheme,
        affineCoefficient V eV s ∈ (centreIdeal S r p).ideal V ^ n := by
  classical
  let (i : Fin r) : Algebra ℂ Γ(S.scheme,(U i).1) := (openScalars S.structureMap (U i).1).toAlgebra
  let q : Fin r → (Spec (.of ℂ) ⟶ S.scheme) := fun i => (p.val i).left
  have hq (i : Fin r) : q i ≫ S.structureMap = 𝟙 _ := (p.val i).w
  have hd : Function.Injective (fun i => q i (fieldPoint ℂ)) := p.property
  intro x
  by_cases hx : x ∈ (FinitePointBlowup.pointCentre q).support
  · obtain ⟨i,hi⟩ := (FinitePointBlowup.mem_centre_support q x).mp hx
    have hxi : x = q i (fieldPoint ℂ) := by
      change x ∈ ((q i).ker.support : Set S.scheme) at hi
      rw [FinitePointBlowup.point_support q S.structureMap hq i] at hi
      exact hi
    have hxU : x ∈ (U i).1 := by
      rw [hxi]
      change (p.val i).left (fieldPoint ℂ) ∈ (U i).1
      rw [← hρ i]
      apply (U i).2.range_fromSpec.subset
      exact ⟨Spec.map (CommRingCat.ofHom (ρ i).toRingHom) (fieldPoint ℂ), rfl⟩
    have hxW : x ∈ FinitePointBlowup.pointOpen q i := by
      rw [hxi]; exact FinitePointBlowup.point_mem_own_open q S.structureMap hq hd i _
    obtain ⟨_,⟨V₀,hV₀,rfl⟩,hxV,hV⟩ :=
      S.scheme.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (U i).1 ⊓ FinitePointBlowup.pointOpen q i from ⟨hxU,hxW⟩)
        ((U i).1 ⊓ FinitePointBlowup.pointOpen q i).isOpen
    let V : S.scheme.affineOpens := ⟨V₀,hV₀⟩
    let eV := frameOnSmaller (e i) V.1 (fun z hz => (hV hz).1)
    obtain ⟨σ,hσ⟩ := affineComplexPoint_factor S.structureMap V (p.val i) (by change q i (fieldPoint ℂ) ∈ V.1; rwa [← hxi])
    refine ⟨V,hxV,eV,?_⟩
    have hI : (centreIdeal S r p).ideal V = (q i).ker.ideal V :=
      ideal_eq_on_smaller (FinitePointBlowup.pointOpen q i)
        (FinitePointBlowup.pointOpen_comap_centre q i) V (fun z hz => (hV hz).2)
    rw [hI,show (q i).ker.ideal V = RingHom.ker σ by
      rw [show q i = (affineComplexPoint S.structureMap V σ).left from
        congrArg Over.Hom.left hσ.symm]; exact affineComplexPoint_ideal _ _ _]
    exact (affineCoefficient_order_restrict_iff S.structureMap (U i) V
      (fun z hz => (hV hz).1) (e i) eV (ρ i) σ ((hρ i).trans hσ.symm) s n).mp (hs i)
  · let W := FinitePointBlowup.outsideOpen q
    obtain ⟨A,hxA,⟨eA⟩⟩ := M.locallyRankOne x
    obtain ⟨_,⟨V₀,hV₀,rfl⟩,hxV,hV⟩ := S.scheme.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ A ⊓ W from ⟨hxA,hx⟩) (A ⊓ W).isOpen
    let V : S.scheme.affineOpens := ⟨V₀,hV₀⟩
    refine ⟨V,hxV,frameOnSmaller eA V.1 (fun z hz => (hV hz).1),?_⟩
    have hI : (centreIdeal S r p).ideal V = (⊤ : S.scheme.IdealSheafData).ideal V := by
      apply ideal_eq_on_smaller W _ V (fun z hz => (hV hz).2)
      rw [Scheme.IdealSheafData.comap_top]
      exact FinitePointBlowup.outside_comap_centre q
    rw [hI]
    change _ ∈ (⊤ : Ideal Γ(S.scheme,V.1))^n
    rw [Ideal.top_pow]
    trivial
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 307: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupForbiddenSection
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
theorem PointBlowup.section_curve_bound (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} {p : Configuration S r} (B : PointBlowup S r p)
    (J : LineBundle B.surface.scheme) (ι : J.sheaf ⟶ O B.surface.scheme)
    (hJ : PresentsPullbackIdeal (centreIdeal S r p) B.projection J ι)
    (w : ℝ) (hw : 0 ≤ w)
    (hC : ∀ C : IntegralCurve S,
      w*(totalMultiplicity S r C p:ℝ) ≤ (curveDegree S L C:ℝ))
    (k m : ℕ)
    (q : O B.surface.scheme ⟶ ((J.pow m).tensor ((L.pow k).pullback B.projection)).sheaf)
    (hq : q ≠ 0) : w*((r*m:ℕ):ℝ) ≤ (k:ℝ)*selfIntersection S L := by
  classical
  let f := B.projection
  let : IsProper (f ≫ S.structureMap) := by rw [B.overComplex]; infer_instance
  let : IsProper f := IsProper.of_comp f S.structureMap
  let := S.blowup_structureMap_isIso p B.isBlowup
  have hmono : Mono (C := B.surface.scheme.Modules) (idealPowerInclusion J ι m) :=
    @idealPowerInclusion_mono B.surface.scheme J ι hJ.1 m
  have : Mono (C := B.surface.scheme.Modules)
      (tensorInclusion (J.pow m) ((L.pow k).pullback f) (idealPowerInclusion J ι m)) :=
    @tensorInclusion_mono B.surface.scheme (J.pow m) ((L.pow k).pullback f)
      (idealPowerInclusion J ι m) hmono
  let a := tensorInclusion (J.pow m) ((L.pow k).pullback f) (idealPowerInclusion J ι m)
  obtain ⟨s,hs⟩ := ((L.pow k).pullbackSection_bijective f).2 (q ≫ a)
  have hs0 : s ≠ 0 := by
    intro hz
    apply hq
    apply (cancel_mono a).mp
    rw [zero_comp]
    exact hs.symm.trans (by rw [hz]; simp [pullbackSection]; rfl)
  have hc : (((centreIdeal S r p).comap f)^m).map f = (centreIdeal S r p)^m :=
    FinitePointBlowup.finite_point_power_contraction
      (fun i => (p.val i).left) S.structureMap (fun i => (p.val i).w) p.property
      f B.isBlowup m
  choose U hp hU e t het using fun i : Fin r => S.etale_line_frame_inside (L.pow k) ⊤
    (p.val i).image (by trivial)
  choose ρ hρ using fun i => affineComplexPoint_factor S.structureMap (U i) (p.val i) (hp i)
  have ho (i : Fin r) : affineCoefficient (U i) (e i) s ∈ (RingHom.ker (ρ i))^m := by
    have hmem := descended_section_ideal_power f (centreIdeal S r p) J ι hJ m hc
      (L.pow k) s q hs.symm (U i) (e i)
    have hI : (centreIdeal S r p).ideal (U i) ≤ (p.val i).left.ker.ideal (U i) := by
      unfold centreIdeal
      rw [idealSheaf_prod_ideal]
      exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))
    rw [← hρ i,affineComplexPoint_ideal] at hI
    exact (pow_le_pow_left' hI m) hmem
  have hb := section_bound_of_curve_bound S L hL p w hw hC (L.pow k) s hs0 U e ρ hρ
    (fun _ => m) ho
  rw [mixedEuler_pow_right S L hL,mixedEuler_self] at hb
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Int.cast_mul,Int.cast_natCast] using hb
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 308: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.TwistedIdealPower
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
variable {X : Scheme.{0}}
public def twistIdealPowerIso (L J : LineBundle X) (a b n : ℕ) :
    (((L.pow a).tensor (J.pow b)).pow n).sheaf ≅
      ((J.pow (b*n)).tensor (L.pow (a*n))).sheaf :=
  lineTwistPower L (J.pow b) a n ≪≫
    moduleTensorIso (Iso.refl _) (linePowerMul J b n) ≪≫
      moduleTensorComm _ _
public def twistedIdealPowerInclusion (L J : LineBundle X) (ι : J.sheaf ⟶ O X)
    (a b n : ℕ) : (((L.pow a).tensor (J.pow b)).pow n).sheaf ⟶ (L.pow (a*n)).sheaf :=
  (twistIdealPowerIso L J a b n).hom ≫
    tensorInclusion (J.pow (b*n)) (L.pow (a*n)) (idealPowerInclusion J ι (b*n))
lemma twistedIdealPowerInclusion_mono (L J : LineBundle X) (ι : J.sheaf ⟶ O X)
    [Mono ι] (a b n : ℕ) : Mono (twistedIdealPowerInclusion L J ι a b n) := by
  let := idealPowerInclusion_mono J ι (b*n)
  let := tensorInclusion_mono (J.pow (b*n)) (L.pow (a*n)) (idealPowerInclusion J ι (b*n))
  dsimp [twistedIdealPowerInclusion]
  infer_instance
public def twistedIdealPowerFrame (L J : LineBundle X) (a b n : ℕ) (U : X.Opens)
    (e : J.sheaf.restrict U.ι ≅ O U.toScheme)
    (f : (L.pow (a*n)).sheaf.restrict U.ι ≅ O U.toScheme) :
    ((((L.pow a).tensor (J.pow b)).pow n).sheaf).restrict U.ι ≅ O U.toScheme :=
  (Scheme.Modules.restrictFunctor U.ι).mapIso (twistIdealPowerIso L J a b n) ≪≫
    tensorFrame (J.pow (b*n)) (L.pow (a*n)) U (idealPowerFrame J U e (b*n)) f
lemma affineMapCoefficient_iso_left {M N P : X.Modules} (U : X.affineOpens)
    (c : M ≅ N) (e : N.restrict U.1.ι ≅ O U.1.toScheme)
    (f : P.restrict U.1.ι ≅ O U.1.toScheme) (a : N ⟶ P) :
    affineMapCoefficient U ((Scheme.Modules.restrictFunctor U.1.ι).mapIso c ≪≫ e)
      f (c.hom ≫ a) = affineMapCoefficient U e f a := by
  simp only [affineMapCoefficient,Iso.trans_inv,Functor.mapIso_inv,Functor.map_comp,Category.assoc]
  rw [← Functor.map_comp_assoc,c.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]
lemma twistedIdealPowerInclusion_ideal (L J : LineBundle X) (ι : J.sheaf ⟶ O X)
    (a b n : ℕ) (U : X.affineOpens)
    (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (f : (L.pow (a*n)).sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Ideal.span {affineMapCoefficient U (twistedIdealPowerFrame L J a b n U.1 e f)
      f (twistedIdealPowerInclusion L J ι a b n)} =
    (Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) ι})^(b*n) := by
  unfold twistedIdealPowerFrame twistedIdealPowerInclusion
  rw [affineMapCoefficient_iso_left]
  change Ideal.span {U.1.topIso.hom (endValue _)} = _
  rw [tensor_inclusion_ideal]
  exact idealPowerInclusion_ideal J ι U e (b*n)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 309: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupEffectiveBound
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames
theorem PointBlowup.effective_twist_bound (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} {p : Configuration S r} (B : PointBlowup S r p)
    (J : LineBundle B.surface.scheme) (ι : J.sheaf ⟶ O B.surface.scheme)
    (hJ : PresentsPullbackIdeal (centreIdeal S r p) B.projection J ι)
    (w : ℝ) (hw : 0 ≤ w)
    (hC : ∀ C : IntegralCurve S,
      w*(totalMultiplicity S r C p:ℝ) ≤ (curveDegree S L C:ℝ))
    (I : LineBundle B.surface.scheme) (τ : I.sheaf ⟶ O B.surface.scheme) [Mono τ]
    (k m b n : ℕ) (hn : 0 < n)
    (s : O B.surface.scheme ⟶
      ((((((L.pullback B.projection).pow k).tensor (J.pow m)).pow 1).tensor (I.pow b)).pow n).sheaf)
    (hs : s ≠ 0) : w*((r*m:ℕ):ℝ) ≤ (k:ℝ)*selfIntersection S L := by
  let P := L.pullback B.projection
  let D := (P.pow k).tensor (J.pow m)
  let ψ := twistedIdealPowerInclusion D I τ 1 b n
  let := twistedIdealPowerInclusion_mono D I τ 1 b n
  have hh : s ≫ ψ ≠ 0 := by
    intro hz
    apply hs
    apply (cancel_mono ψ).mp
    simpa only [zero_comp] using hz
  let eN : (D.pow (1*n)).sheaf ≅ (D.pow n).sheaf :=
    eqToIso (congrArg (fun t => (D.pow t).sheaf) (Nat.one_mul n))
  let sD : O B.surface.scheme ⟶ (D.pow n).sheaf := (s ≫ ψ) ≫ eN.hom
  have hsD : sD ≠ 0 := by
    intro hz
    apply hh
    apply (cancel_mono eN.hom).mp
    simpa only [zero_comp] using hz
  let e : (D.pow n).sheaf ≅
      ((J.pow (m*n)).tensor ((L.pow (k*n)).pullback B.projection)).sheaf :=
    twistIdealPowerIso P J k m n ≪≫
      moduleTensorIso (Iso.refl _) (PullbackTensor.powIso B.projection L (k*n)).symm
  have hsJ : sD ≫ e.hom ≠ 0 := by
    intro hz
    apply hsD
    apply (cancel_mono e.hom).mp
    simpa only [zero_comp] using hz
  have h := B.section_curve_bound S L hL J ι hJ w hw hC (k*n) (m*n)
    (sD ≫ e.hom) hsJ
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  push_cast at h ⊢
  nlinarith only [h,hnR]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 310: OAI.AlgebraicGeometry.Seshadri.Definitions
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme.{0}}
public abbrev complexSectionModule (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    Module ℂ (GlobalSections X M) :=
  Module.compHom _ (baseScalars f)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
public def EventualSeshadriEquality (S : Surface) (L : LineBundle S.scheme) : Prop :=
  ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
    ∃ Z : ℕ → Set (Configuration S r),
      (∀ n, IsClosed (Z n) ∧ Z n ≠ Set.univ) ∧
      (∃ p : Configuration S r, ∀ n, p ∉ Z n) ∧
      ∀ p : Configuration S r, (∀ n, p ∉ Z n) →
        seshadriConstant S L r p = Real.sqrt ((selfIntersection S L : ℝ) / r)
end
end MaximalSeshadri.Geometry
end
section -- MOD 311: OAI.AlgebraicGeometry.Seshadri.Interpolation.CompressionRanks
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
public abbrev JetIndex (r m : ℕ) := Fin r × Fin m × Fin m
public noncomputable def finiteJetColumn (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (f : ℂ → ℂ → ℂ) : JetIndex r m → ℂ := fun j =>
  if (j.2.1 : ℕ) + (j.2.2 : ℕ) < m then
    iteratedDeriv j.2.2 (fun z => iteratedDeriv j.2.1 (fun u => f u z)
      (points j.1).1) (points j.1).2 else 0
theorem finite_jet_rank_persistence {α ι : Type*} [Finite ι]
    (l : Filter α) (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (f : α → ι → ℂ → ℂ → ℂ) (f₀ : ι → ℂ → ℂ → ℂ)
    (hconv : ∀ i j, Tendsto (fun s => finiteJetColumn r m points (f s i) j) l
      (𝓝 (finiteJetColumn r m points (f₀ i) j)))
    (h₀ : LinearIndependent ℂ (fun i => finiteJetColumn r m points (f₀ i))) :
    ∀ᶠ s in l, LinearIndependent ℂ (fun i => finiteJetColumn r m points (f s i)) := by
  have hlim : Tendsto (fun s i => finiteJetColumn r m points (f s i)) l
      (𝓝 (fun i => finiteJetColumn r m points (f₀ i))) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hconv i))
  exact hlim.eventually h₀.eventually
theorem contDiff_iteratedDeriv_parameter (f : ℂ → ℂ → ℂ)
    (hf : ContDiff ℂ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℂ ∞ (fun p : ℂ × ℂ => iteratedDeriv n (f p.1) p.2) := by
  induction n with
  | zero =>
    exact hf
  | succ n ih =>
    have hh : ContDiff ℂ ∞ (Function.uncurry
        (fun p : ℂ × ℂ => fun z : ℂ => iteratedDeriv n (f p.1) z)) := by
      exact ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have hd := hh.fderiv contDiff_snd (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    have ha := hd.clm_apply (contDiff_const (c := (1 : ℂ)))
    simpa only [iteratedDeriv_succ, deriv] using ha
theorem compression_row_smooth (B h : ℕ) :
    ContDiff ℂ ∞ (fun p : ℂ × ℂ => (1 + p.1 * p.2) ^ B * p.2 ^ h) := by
  fun_prop
theorem compression_row_derivative_limit (B h n : ℕ) (z : ℂ) :
    Tendsto (fun s : ℂ => iteratedDeriv n (fun y : ℂ => (1 + s * y) ^ B * y ^ h) z)
      (𝓝 0) (𝓝 (iteratedDeriv n (fun y : ℂ => y ^ h) z)) := by
  have hc := (contDiff_iteratedDeriv_parameter
    (fun s y : ℂ => (1 + s * y) ^ B * y ^ h) (compression_row_smooth B h) n).continuous
  have hh := (hc.comp (continuous_id.prodMk (continuous_const (y := z)))).tendsto (0 : ℂ)
  change Tendsto (fun s : ℂ => iteratedDeriv n (fun y : ℂ =>
    (1 + s * y) ^ B * y ^ h) z) (𝓝 0)
    (𝓝 (iteratedDeriv n (fun y : ℂ => (1 + 0 * y) ^ B * y ^ h) z)) at hh
  simpa only [zero_mul, add_zero, one_pow, one_mul] using hh
theorem mixed_deriv_separated (f g : ℂ → ℂ) (a b : ℕ) (u z : ℂ) :
    iteratedDeriv b (fun y => iteratedDeriv a (fun x => f x * g y) u) z =
      iteratedDeriv a f u * iteratedDeriv b g z := by
  simp_rw [iteratedDeriv_mul_const_field]
  rw [iteratedDeriv_const_mul_field]
theorem compression_mixed_derivative_limit (q : ℤ) (B h a b : ℕ) (u z : ℂ) :
    Tendsto (fun s : ℂ => iteratedDeriv b (fun y => iteratedDeriv a
      (fun x => x ^ q * ((1 + s * y) ^ B * y ^ h)) u) z) (𝓝 0)
      (𝓝 (iteratedDeriv b (fun y => iteratedDeriv a (fun x => x ^ q * y ^ h) u) z)) := by
  simp_rw [mixed_deriv_separated]
  exact tendsto_const_nhds.mul (compression_row_derivative_limit B h b z)
theorem compression_finite_rank {ι : Type*} [Finite ι] (q : ι → ℤ) (B h : ι → ℕ)
    (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (h₀ : LinearIndependent ℂ (fun i => finiteJetColumn r m points
      (fun u z => u ^ q i * z ^ h i))) :
    ∀ᶠ s : ℂ in 𝓝 0, LinearIndependent ℂ (fun i => finiteJetColumn r m points
      (fun u z => u ^ q i * ((1 + s * z) ^ B i * z ^ h i))) := by
  apply finite_jet_rank_persistence (𝓝 (0 : ℂ)) r m points _ _ _ h₀
  intro i j
  dsimp only [finiteJetColumn]
  split_ifs
  · exact compression_mixed_derivative_limit (q i) (B i) (h i) j.2.1 j.2.2
      (points j.1).1 (points j.1).2
  · exact tendsto_const_nhds
theorem linearIndependent_of_span_le {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] (u v : ι → V)
    (hu : LinearIndependent ℂ u)
    (hspan : Submodule.span ℂ (Set.range u) ≤ Submodule.span ℂ (Set.range v)) :
    LinearIndependent ℂ v := by
  let := Module.Finite.span_of_finite ℂ (Set.finite_range v)
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [← finrank_span_eq_card hu]
  exact Submodule.finrank_mono hspan
theorem iteratedDeriv_polynomial (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => P.eval z) =
      fun z => (((Polynomial.derivative : Module.End ℂ (Polynomial ℂ)) ^ n) P).eval z := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (fun z : ℂ => P.eval z) = fun z => P.derivative.eval z := by
      funext z
      exact P.deriv
    rw [he, ih, Module.End.iterate_succ]
    rfl
public noncomputable def polynomialJetMap (r m : ℕ) (points : Fin r → ℂ × ℂ) (q : ℤ) :
    Polynomial ℂ →ₗ[ℂ] (JetIndex r m → ℂ) :=
  LinearMap.pi fun j => if (j.2.1 : ℕ) + (j.2.2 : ℕ) < m then
    (iteratedDeriv j.2.1 (fun u : ℂ => u ^ q) (points j.1).1) •
      ((Polynomial.aeval (points j.1).2).toLinearMap.comp
        ((Polynomial.derivative : Module.End ℂ (Polynomial ℂ)) ^ (j.2.2 : ℕ)))
  else 0
theorem polynomialJetMap_eq (r m : ℕ) (points : Fin r → ℂ × ℂ) (q : ℤ)
    (P : Polynomial ℂ) :
    polynomialJetMap r m points q P = finiteJetColumn r m points
      (fun u z => u ^ q * P.eval z) := by
  funext j
  simp only [polynomialJetMap, LinearMap.pi_apply, finiteJetColumn]
  split_ifs <;> simp only [LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Polynomial.coe_aeval_eq_eval, smul_eq_mul,
    mixed_deriv_separated, iteratedDeriv_polynomial, LinearMap.zero_apply]
theorem polynomial_image_mem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : Polynomial ℂ →ₗ[ℂ] V) (P : Polynomial ℂ) (n : ℕ) (hP : P.natDegree ≤ n) :
    L P ∈ Submodule.span ℂ (Set.range fun j : Fin (n + 1) => L (Polynomial.X ^ (j : ℕ))) := by
  classical
  rw [← P.sum_monomial_eq, Polynomial.sum_def, map_sum]
  apply Submodule.sum_mem
  intro j hj
  have hjn : j < n + 1 := by
    have h := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans hP
    omega
  have he : Polynomial.monomial j (P.coeff j) = (P.coeff j) • (Polynomial.X : Polynomial ℂ) ^ j := by
    simp [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [he, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hjn⟩, rfl⟩)
public noncomputable def compressionRowMap (s : ℂ) (B : ℕ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun P := (1 + Polynomial.C s * Polynomial.X) ^ B * P.comp (1 + Polynomial.C s * Polynomial.X)
  map_add' P Q := by simp [mul_add]
  map_smul' c P := by
    simp only [Polynomial.smul_eq_C_mul, RingHom.id_apply, Polynomial.mul_comp,
      Polynomial.C_comp]
    ring
@[simp] theorem compressionRowMap_pow (s : ℂ) (B j : ℕ) :
    compressionRowMap s B (Polynomial.X ^ j) = (1 + Polynomial.C s * Polynomial.X) ^ (B + j) := by
  simp [compressionRowMap, pow_add]
theorem compressionRowMap_inverse (s : ℂ) (hs : s ≠ 0) (B h : ℕ) :
    compressionRowMap s B ((Polynomial.C s⁻¹ * (Polynomial.X - 1)) ^ h) =
      (1 + Polynomial.C s * Polynomial.X) ^ B * Polynomial.X ^ h := by
  have he : Polynomial.C s⁻¹ * ((1 + Polynomial.C s * Polynomial.X) - 1) =
      (Polynomial.X : Polynomial ℂ) := by
    rw [add_sub_cancel_left, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hs,
      Polynomial.C_1, one_mul]
  simp only [compressionRowMap, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.pow_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.one_comp, he]
theorem compression_inverse_degree (s : ℂ) (h : ℕ) :
    ((Polynomial.C s⁻¹ * (Polynomial.X - 1)) ^ h).natDegree ≤ h := by
  have ha : (Polynomial.C s⁻¹ * (Polynomial.X - 1)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left h ha)
end MaximalSeshadri.Interpolation
end
end
section -- MOD 312: OAI.AlgebraicGeometry.Seshadri.Jets.JetVanishing
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPowerSeries
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.FormalCoordinates
open scoped Topology
lemma formalTrunc_eq_zero_iff {σ F : Type*} [Finite σ] [Field F]
    (n : ℕ) (f : MvPowerSeries σ F) :
    formalTrunc n f = 0 ↔ ∀ e, e.degree < n → MvPowerSeries.coeff e f = 0 := by
  change Ideal.Quotient.mk _ (f.truncTotal n) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor <;> intro h e he
  · simpa only [MvPowerSeries.coeff_truncTotal f he] using h e he
  · simpa only [MvPowerSeries.coeff_truncTotal f he] using h e he
lemma binaryDegree (a b : ℕ) :
    (Finsupp.cons b (Finsupp.cons a (0 : Fin 0 →₀ ℕ))).degree = a + b := by
  change (Finsupp.cons b (Finsupp.cons a (0 : Fin 0 →₀ ℕ))).sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ,
    Fin.sum_univ_zero, add_zero]
  omega
lemma analyticTrunc_zero_of_ideal_power
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (n : ℕ) (hn : 0 < n) (a : A) (ha : a ∈ (RingHom.ker (q 0))^n) :
    formalTrunc n (analyticTaylor q hq a) = 0 := by
  let ψ := (formalTrunc n).comp (analyticTaylor q hq)
  have hmap : (RingHom.ker (q 0)).map ψ.toRingHom ≤
      RingHom.ker (jetAugment (σ := Fin 2) (R := ℂ) n hn) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change jetAugment n hn (formalTrunc n (analyticTaylor q hq b)) = 0
    rw [formalTrunc_augment n hn, analyticTaylor_constantCoeff]
    exact hb
  have hmapn : ((RingHom.ker (q 0))^n).map ψ.toRingHom ≤ ⊥ := by
    rw [Ideal.map_pow]
    calc
      _ ≤ RingHom.ker (jetAugment (σ := Fin 2) (R := ℂ) n hn)^n :=
        pow_le_pow_left' hmap n
      _ = ⊥ := jetAugment_ker_pow n hn
  exact (Ideal.mem_bot).mp (hmapn (Ideal.mem_map_of_mem _ ha))
theorem mixedDeriv_zero_of_ideal_power
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (n : ℕ)
    (a : A) (ha : a ∈ (RingHom.ker (q 0))^n)
    (i j : ℕ) (hij : i + j < n) :
    iteratedDeriv j (fun z => iteratedDeriv i (fun x => q (x,z) a) 0) 0 = 0 := by
  have hz := analyticTrunc_zero_of_ideal_power q hq n (by omega) a ha
  have hc := (formalTrunc_eq_zero_iff n _).mp hz
    (Finsupp.cons j (Finsupp.cons i 0)) (by simpa only [binaryDegree] using hij)
  have hb : biCoeff (analyticFormal (analyticPullback q hq a)) (i,j) = 0 := by
    have hb := binaryEquiv_coeff (analyticTaylor q hq a) i j
    change biCoeff (binaryEquiv ℂ (analyticTaylor q hq a)) (i,j) = _ at hb
    rw [analyticTaylor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply] at hb
    exact hb.trans hc
  have hd := analyticCoefficients_eq_derivative (analyticPullback q hq a) i j
  have hb' : analyticCoefficients (analyticPullback q hq a) (i,j) = 0 := by
    change biCoeff (biSeries (analyticCoefficients (analyticPullback q hq a))) (i,j) = 0 at hb
    rwa [biCoeff_biSeries] at hb
  rw [hb', zero_mul, zero_mul] at hd
  exact hd.symm
lemma mixedDeriv_shift (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (i j : ℕ) :
    iteratedDeriv j (fun z => iteratedDeriv i (fun x => f (p + (x,z))) 0) 0 =
      iteratedDeriv j (fun z => iteratedDeriv i (fun x => f (x,z)) p.1) p.2 := by
  change iteratedDeriv j (fun z =>
    iteratedDeriv i (fun x => f (p.1 + x, p.2 + z)) 0) 0 = _
  have hx (z : ℂ) : iteratedDeriv i (fun x => f (p.1 + x, p.2 + z)) 0 =
      iteratedDeriv i (fun x => f (x, p.2 + z)) p.1 := by
    exact (congrFun (iteratedDeriv_comp_const_add i
      (fun x => f (x, p.2 + z)) p.1) 0).trans (by rw [add_zero])
  simp_rw [hx]
  exact (congrFun (iteratedDeriv_comp_const_add j
    (fun z => iteratedDeriv i (fun x => f (x,z)) p.1) p.2) 0).trans (by rw [add_zero])
theorem mixedDeriv_zero_at_of_ideal_power
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ)) (p : ℂ × ℂ)
    (hq : ∀ a, AnalyticAt ℂ (fun z => q (p + z) a) 0)
    (n : ℕ)
    (a : A) (ha : a ∈ (RingHom.ker (q p))^n)
    (i j : ℕ) (hij : i + j < n) :
    iteratedDeriv j (fun z => iteratedDeriv i (fun x => q (x,z) a) p.1) p.2 = 0 := by
  have hz := mixedDeriv_zero_of_ideal_power (fun z => q (p + z)) hq n
    a (by simpa only [add_zero] using ha) i j hij
  exact (mixedDeriv_shift (fun z => q z a) p i j).symm.trans hz
end
end MaximalSeshadri.AlgebraicJets
end
end
section -- MOD 313: OAI.AlgebraicGeometry.Seshadri.Interpolation.ActualInterpolation
section
namespace MaximalSeshadri.ActualInterpolation
noncomputable section
open scoped Topology
open Filter
open MaximalSeshadri.AnalyticCoordinates
lemma absolute_of_derivativeSummable {c : Exponent → ℂ} {R : ℝ}
    (h : DerivativeSummable c R) : AbsolutelyConvergentAt c R := by
  have hh := h 0 0
  change Summable (fun e : Exponent => ‖c e‖ *
    ((e.1.descFactorial 0 : ℝ) * R^(e.1-0)) *
    ((e.2.descFactorial 0 : ℝ) * R^(e.2-0))) at hh
  simpa [AbsolutelyConvergentAt, mul_assoc, pow_add] using hh
public def seriesValueMap (V : Submodule ℂ (Exponent → ℂ)) (R : ℝ)
    (hs : ∀ c ∈ V, DerivativeSummable c R) (p : ℂ × ℂ)
    (hx : ‖p.1‖ ≤ R) (hz : ‖p.2‖ ≤ R) : V →ₗ[ℂ] ℂ where
  toFun c := seriesEval c p.1 p.2
  map_add' c d := seriesEval_add (absolute_of_derivativeSummable (hs c c.property))
    (absolute_of_derivativeSummable (hs d d.property)) hx hz
  map_smul' a c := by
    change (∑' e : Exponent, (a * (c : Exponent → ℂ) e) * p.1^e.1 * p.2^e.2) =
      a * ∑' e : Exponent, (c : Exponent → ℂ) e * p.1^e.1 * p.2^e.2
    simp only [mul_assoc]
    exact tsum_mul_left
theorem exists_common_representation (V : Submodule ℂ (Exponent → ℂ))
    [FiniteDimensional ℂ V] (φ : V →ₗ[ℂ] (ℂ × ℂ → ℂ)) (R : ℝ) (hR : 0 < R)
    (hs : ∀ c ∈ V, DerivativeSummable c R)
    (hrep : ∀ c : V, φ c =ᶠ[𝓝 0] (fun p => seriesEval c p.1 p.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ p : ℂ × ℂ, ‖p‖ < ε →
      ∀ c : V, φ c p = seriesEval c p.1 p.2 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ V
  have hh : ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ i, φ (b i) p = seriesEval (b i) p.1 p.2 :=
    Filter.eventually_all.mpr (fun i => hrep (b i))
  obtain ⟨ε, hε, heq⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨min ε R, lt_min hε hR, min_le_right _ _, ?_⟩
  intro p hp c
  have hεp : dist p 0 < ε := by
    simpa only [dist_zero_right] using lt_of_lt_of_le hp (min_le_left _ _)
  have hpR : ‖p‖ < R := lt_of_lt_of_le hp (min_le_right _ _)
  have hx : ‖p.1‖ ≤ R := (norm_fst_le p).trans hpR.le
  have hz : ‖p.2‖ ≤ R := (norm_snd_le p).trans hpR.le
  have hm : (LinearMap.proj p).comp φ = seriesValueMap V R hs p hx hz := by
    apply b.ext
    intro i
    exact heq hεp i
  exact LinearMap.congr_fun hm c
lemma mixedDeriv_congr_on_ball (f g : ℂ × ℂ → ℂ) (ε : ℝ)
    (hfg : ∀ q : ℂ × ℂ, ‖q‖ < ε → f q = g q)
    (p : ℂ × ℂ) (hp : ‖p‖ < ε) (i j : ℕ) :
    iteratedDeriv j (fun z => iteratedDeriv i (fun x => f (x,z)) p.1) p.2 =
      iteratedDeriv j (fun z => iteratedDeriv i (fun x => g (x,z)) p.1) p.2 := by
  have hh : (fun z => f (p + z)) =ᶠ[𝓝 0] (fun z => g (p + z)) := by
    have hn : ∀ᶠ z : ℂ × ℂ in 𝓝 0, ‖p + z‖ < ε := by
      exact (continuous_const.add continuous_id).continuousAt.norm.eventually_lt_const
        (by simpa using hp)
    exact hn.mono (fun z hz => hfg (p + z) hz)
  have hd := mixedDeriv_congr_germ _ _ hh i j
  rw [MaximalSeshadri.AlgebraicJets.mixedDeriv_shift,
    MaximalSeshadri.AlgebraicJets.mixedDeriv_shift] at hd
  exact hd
variable {A M : Type*} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module ℂ M]
public def germCoefficients (coord : M →ₗ[ℂ] A)
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0) : M →ₗ[ℂ] (Exponent → ℂ) :=
  analyticCoefficientLinear.comp ((analyticPullback q hq).toLinearMap.comp coord)
theorem idealPower_test_of_series_test
    (coord : M →ₗ[ℂ] A) (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hinj : Function.Injective (germCoefficients coord q hq))
    [FiniteDimensional ℂ (LinearMap.range (germCoefficients coord q hq))]
    (U : Set (ℂ × ℂ)) (hU : IsOpen U) (h0 : 0 ∈ U) (hqinj : Set.InjOn q U)
    (hqat : ∀ p ∈ U, ∀ a, AnalyticAt ℂ (fun z => q (p + z) a) 0)
    (r m : ℕ) (R : ℝ) (hR : 0 < R)
    (hs : ∀ c ∈ LinearMap.range (germCoefficients coord q hq), DerivativeSummable c R)
    (htest : ∀ ε : ℝ, 0 < ε → ∃ p : Fin r → ℂ × ℂ, Function.Injective p ∧
      (∀ i, ‖(p i).1‖ < min ε R ∧ ‖(p i).2‖ < min ε R) ∧
      Function.Injective (fun c : LinearMap.range (germCoefficients coord q hq) =>
        Interpolation.finiteJetColumn r m p (seriesEval c))) :
    ∃ p : Fin r → A →ₐ[ℂ] ℂ, Function.Injective p ∧
      (∀ i, ∃ z ∈ U, p i = q z) ∧
      ∀ s : M, (∀ i, coord s ∈ (RingHom.ker (p i))^m) → s = 0 := by
  classical
  let C := germCoefficients coord q hq
  let e : M ≃ₗ[ℂ] LinearMap.range C := LinearEquiv.ofInjective C hinj
  let ev : A →ₗ[ℂ] (ℂ × ℂ → ℂ) := LinearMap.pi (fun p => (q p).toLinearMap)
  let φ : LinearMap.range C →ₗ[ℂ] (ℂ × ℂ → ℂ) := ev.comp (coord.comp e.symm.toLinearMap)
  have hrep : ∀ c : LinearMap.range C,
      φ c =ᶠ[𝓝 0] (fun p => seriesEval c p.1 p.2) := by
    intro c
    have hc : C (e.symm c) = (c : Exponent → ℂ) :=
      congrArg Subtype.val (e.apply_symm_apply c)
    have hh := (analyticCoefficients_spec (analyticPullback q hq (coord (e.symm c)))).2
    change (fun p => q p (coord (e.symm c))) =ᶠ[𝓝 0]
      (fun p => seriesEval (C (e.symm c)) p.1 p.2) at hh
    change (fun p => q p (coord (e.symm c))) =ᶠ[𝓝 0] _
    simpa only [hc] using hh
  obtain ⟨ε, hε, _, hεrep⟩ := exists_common_representation
    (LinearMap.range C) φ R hR hs hrep
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  obtain ⟨p, hp, hpn, hpjet⟩ := htest (min ε δ) (lt_min hε hδ)
  have hpe (i : Fin r) : ‖p i‖ < ε := by
    rw [Prod.norm_def]
    exact max_lt ((hpn i).1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      ((hpn i).2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hpU (i : Fin r) : p i ∈ U := by
    apply hδU
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt ((hpn i).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      ((hpn i).2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨fun i => q (p i), fun i j hij => hp (hqinj (hpU i) (hpU j) hij),
    fun i => ⟨p i, hpU i, rfl⟩, ?_⟩
  intro s hs0
  apply e.injective
  apply hpjet
  funext j
  simp only [Interpolation.finiteJetColumn]
  split_ifs with hj
  · have hd := AlgebraicJets.mixedDeriv_zero_at_of_ideal_power q (p j.1)
      (hqat (p j.1) (hpU j.1)) m (coord s) (hs0 j.1) j.2.1 j.2.2 hj
    have heq := mixedDeriv_congr_on_ball (φ (e s))
      (fun z => seriesEval (e s) z.1 z.2) ε
      (fun z hz => hεrep z hz (e s)) (p j.1) (hpe j.1) j.2.1 j.2.2
    have hφ : φ (e s) = (fun z => q z (coord s)) := by
      change ev (coord (e.symm (e s))) = _
      rw [e.symm_apply_apply]
      rfl
    rw [hφ] at heq
    rw [← heq, hd]
    have he0 : (e 0 : Exponent → ℂ) = 0 := by simp
    rw [he0]
    simp [seriesEval]
  · rfl
end
end MaximalSeshadri.ActualInterpolation
end
end
section -- MOD 314: OAI.AlgebraicGeometry.Seshadri.Lattice.InitialWeights
section
namespace MaximalSeshadri
open scoped BigOperators Topology
open Filter Set
public noncomputable def exponentWeight (t : ℝ) (p : Exponent) : ℝ := p.1 + t * p.2
public def StrictInitial (c : Exponent → ℂ) (t : ℝ) (e : Exponent) : Prop :=
  c e ≠ 0 ∧ ∀ p, c p ≠ 0 → p ≠ e → exponentWeight t e < exponentWeight t p
public def LexInitial (c : Exponent → ℂ) (t : ℝ) (e : Exponent) : Prop :=
  c e ≠ 0 ∧ ∀ p, c p ≠ 0 →
    exponentWeight t e ≤ exponentWeight t p ∧
    (exponentWeight t e = exponentWeight t p → e.2 ≤ p.2)
lemma exponentWeight_nonneg (t : ℝ) (ht : 0 ≤ t) (p : Exponent) :
    0 ≤ exponentWeight t p := by unfold exponentWeight; positivity
lemma exponentWeight_mono (t u : ℝ) (htu : t ≤ u) (p : Exponent) :
    exponentWeight t p ≤ exponentWeight u p := by
  unfold exponentWeight
  gcongr
lemma continuous_exponentWeight (p : Exponent) : Continuous (fun t => exponentWeight t p) := by
  unfold exponentWeight
  fun_prop
lemma finite_boundedWeight (t M : ℝ) (ht : 0 < t) :
    {p : Exponent | exponentWeight t p < M}.Finite := by
  refine (Set.finite_Iic (⟨⌈M⌉₊, ⌈M / t⌉₊⟩ : Exponent)).subset ?_
  intro p hp
  change p.1 ≤ ⌈M⌉₊ ∧ p.2 ≤ ⌈M / t⌉₊
  have hp' : (p.1 : ℝ) + t * p.2 < M := hp
  have h1 : (p.1 : ℝ) ≤ M := by nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
  have h2 : (p.2 : ℝ) ≤ M / t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) p.1]
  exact ⟨(Nat.cast_le (α := ℝ)).mp (h1.trans (Nat.le_ceil M)),
    (Nat.cast_le (α := ℝ)).mp (h2.trans (Nat.le_ceil (M / t)))⟩
lemma LexInitial.beta_lt_of_eq_weight {c : Exponent → ℂ} {t : ℝ} {e p : Exponent}
    (he : LexInitial c t e) (hp : c p ≠ 0) (hne : p ≠ e)
    (hw : exponentWeight t e = exponentWeight t p) : e.2 < p.2 := by
  have hle := (he.2 p hp).2 hw
  refine lt_of_le_of_ne hle ?_
  intro hβ
  apply hne
  apply Prod.ext
  · have hα : (e.1 : ℝ) = p.1 := by simpa [exponentWeight, hβ] using hw
    exact (Nat.cast_inj.mp hα).symm
  · exact hβ.symm
theorem exists_strictWeight_of_lex {ι : Type*} [Finite ι]
    (c : ι → Exponent → ℂ) (e : ι → Exponent) (t : ℝ) (ht : 0 < t)
    (he : ∀ i, LexInitial (c i) t (e i)) :
    ∃ u : ℝ, t < u ∧ ∀ i, StrictInitial (c i) u (e i) := by
  classical
  let := Fintype.ofFinite ι
  let M : ℝ := 1 + ∑ i, exponentWeight t (e i)
  have hem (i : ι) : exponentWeight t (e i) < M := by
    have hh := Finset.single_le_sum (f := fun i => exponentWeight t (e i))
      (fun i _ => exponentWeight_nonneg t ht.le (e i)) (Finset.mem_univ i)
    dsimp [M]
    linarith
  let B : Set Exponent := {p | exponentWeight t p < M}
  have hB : B.Finite := finite_boundedWeight t M ht
  let := hB.fintype
  have hlow : ∀ᶠ u : ℝ in 𝓝[>] t, ∀ i : ι, ∀ p : B,
      c i p ≠ 0 → (p : Exponent) ≠ e i → exponentWeight u (e i) < exponentWeight u p := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro p
    by_cases hp : c i p = 0
    · exact Filter.Eventually.of_forall (fun _ h => (h hp).elim)
    by_cases hpe : (p : Exponent) = e i
    · exact Filter.Eventually.of_forall (fun _ _ h => (h hpe).elim)
    by_cases hw : exponentWeight t (e i) < exponentWeight t p
    · have hh : Continuous (fun u => exponentWeight u p - exponentWeight u (e i)) :=
        (continuous_exponentWeight p).sub (continuous_exponentWeight (e i))
      filter_upwards [((hh.tendsto t).eventually (lt_mem_nhds (sub_pos.mpr hw))).filter_mono
          nhdsWithin_le_nhds] with u hu _ _
      exact sub_pos.mp hu
    · have heq := le_antisymm (he i |>.2 p hp).1 (le_of_not_gt hw)
      have hβ := (he i).beta_lt_of_eq_weight hp hpe heq
      filter_upwards [self_mem_nhdsWithin] with u hu _ _
      have hβR : ((e i).2 : ℝ) < (p : Exponent).2 := by exact_mod_cast hβ
      have hmul := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hβR)
      dsimp [exponentWeight] at heq ⊢
      nlinarith
  have hbelow : ∀ᶠ u : ℝ in 𝓝[>] t, ∀ i : ι, exponentWeight u (e i) < M := by
    apply Filter.eventually_all.mpr
    intro i
    exact (((continuous_exponentWeight (e i)).tendsto t).eventually
      (gt_mem_nhds (hem i))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] t, t < u := self_mem_nhdsWithin
  obtain ⟨u, htu, hlu, hbu⟩ := (hpos.and (hlow.and hbelow)).exists
  refine ⟨u, htu, fun i => ⟨(he i).1, ?_⟩⟩
  intro p hp hpe
  by_cases hpb : p ∈ B
  · exact hlu i ⟨p, hpb⟩ hp hpe
  · have hM : M ≤ exponentWeight t p := le_of_not_gt hpb
    exact (hbu i).trans_le (hM.trans (exponentWeight_mono t u htu.le p))
public noncomputable def lexKey (t : ℝ) (p : Exponent) : ℝ ×ₗ ℕ :=
  toLex (exponentWeight t p, p.2)
lemma lexKey_le_iff (t : ℝ) (p q : Exponent) :
    lexKey t p ≤ lexKey t q ↔ exponentWeight t p ≤ exponentWeight t q ∧
      (exponentWeight t p = exponentWeight t q → p.2 ≤ q.2) :=
  Prod.Lex.toLex_le_toLex'
lemma lexKey_injective (t : ℝ) : Function.Injective (lexKey t) := by
  intro p q h
  have hy : p.2 = q.2 := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h
  have hw : exponentWeight t p = exponentWeight t q :=
    congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).1) h
  apply Prod.ext
  · have hα : (p.1 : ℝ) = q.1 := by simpa [exponentWeight, hy] using hw
    exact Nat.cast_inj.mp hα
  · exact hy
lemma LexInitial.key_le {c : Exponent → ℂ} {t : ℝ} {e : Exponent}
    (h : LexInitial c t e) {p : Exponent} (hp : c p ≠ 0) :
    lexKey t e ≤ lexKey t p := (lexKey_le_iff t e p).mpr (h.2 p hp)
lemma LexInitial.unique {c : Exponent → ℂ} {t : ℝ} {e f : Exponent}
    (he : LexInitial c t e) (hf : LexInitial c t f) : e = f :=
  lexKey_injective t (le_antisymm (he.key_le hf.1) (hf.key_le he.1))
theorem exists_lexInitial (c : Exponent → ℂ) (t : ℝ) (ht : 0 < t)
    (hc : c ≠ 0) : ∃ e, LexInitial c t e := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  let B : Set Exponent := {q | c q ≠ 0 ∧ exponentWeight t q < exponentWeight t p + 1}
  have hB : B.Finite :=
    (finite_boundedWeight t (exponentWeight t p + 1) ht).subset fun _ h => h.2
  have hpB : p ∈ B := ⟨hp, lt_add_one _⟩
  obtain ⟨e, heB, he⟩ := Set.exists_min_image B (lexKey t) hB ⟨p, hpB⟩
  refine ⟨e, heB.1, fun q hq => (lexKey_le_iff t e q).mp ?_⟩
  by_cases hqB : q ∈ B
  · exact he q hqB
  · have hqp : exponentWeight t p + 1 ≤ exponentWeight t q := by
      by_contra! h
      exact hqB ⟨hq, h⟩
    have hep := ((lexKey_le_iff t e p).mp (he p hpB)).1
    apply Prod.Lex.toLex_le_toLex.mpr
    exact Or.inl (by dsimp [lexKey]; linarith)
theorem linearIndependent_of_lexInitial {ι : Type*} (c : ι → Exponent → ℂ)
    (e : ι → Exponent) (t : ℝ) (he : ∀ i, LexInitial (c i) t (e i))
    (hinj : Function.Injective e) : LinearIndependent ℂ c := by
  classical
  rw [linearIndependent_iff']
  intro s a hsum i hi
  by_contra hai
  let A := s.filter (fun j => a j ≠ 0)
  have hAi : i ∈ A := Finset.mem_filter.mpr ⟨hi, hai⟩
  obtain ⟨j, hjA, hj⟩ := A.exists_min_image (fun j => lexKey t (e j)) ⟨i, hAi⟩
  have hjS := (Finset.mem_filter.mp hjA).1
  have haj := (Finset.mem_filter.mp hjA).2
  have hzero (l : ι) (hl : l ∈ s) (hlj : l ≠ j) : a l * c l (e j) = 0 := by
    by_cases hal : a l = 0
    · simp [hal]
    have hlA : l ∈ A := Finset.mem_filter.mpr ⟨hl, hal⟩
    have hcl : c l (e j) = 0 := by
      by_contra hcl
      have hkey := le_antisymm (hj l hlA) ((he l).key_le hcl)
      have hej : e j = e l := lexKey_injective t hkey
      exact hlj (hinj hej).symm
    simp [hcl]
  have hs : (∑ l ∈ s, a l * c l (e j)) = a j * c j (e j) := by
    exact Finset.sum_eq_single j hzero (fun h => (h hjS).elim)
  have hh := congrFun hsum (e j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  rw [hs] at hh
  exact (mul_ne_zero haj (he j).1) hh
public def initialExponentSet (V : Submodule ℂ (Exponent → ℂ)) (t : ℝ) : Set Exponent :=
  {e | ∃ c ∈ V, LexInitial c t e}
theorem exists_initial_basis (V : Submodule ℂ (Exponent → ℂ))
    [FiniteDimensional ℂ V] (t : ℝ) (ht : 0 < t) :
    (initialExponentSet V t).Finite ∧
      ∃ b : Module.Basis (initialExponentSet V t) ℂ V,
        ∀ e, LexInitial (b e : Exponent → ℂ) t e := by
  classical
  let E := initialExponentSet V t
  have hex (e : E) : ∃ c : V, LexInitial (c : Exponent → ℂ) t e := by
    obtain ⟨c, hc, he⟩ := e.property
    exact ⟨⟨c, hc⟩, he⟩
  choose c hc using hex
  have hli : LinearIndependent ℂ c := by
    apply LinearIndependent.of_comp V.subtype
    exact linearIndependent_of_lexInitial (fun e => (c e : Exponent → ℂ))
      (fun e => e.val) t hc Subtype.val_injective
  have : Finite E := hli.finite
  let := Fintype.ofFinite E
  let ev : V →ₗ[ℂ] (E → ℂ) := LinearMap.pi (fun e => (LinearMap.proj e.val).comp V.subtype)
  have hev : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro f hf
    by_contra hf0
    have hcoeff : (f : Exponent → ℂ) ≠ 0 := by
      intro h
      exact hf0 (Subtype.ext h)
    obtain ⟨e, he⟩ := exists_lexInitial f t ht hcoeff
    let ee : E := ⟨e, ⟨f, f.property, he⟩⟩
    have hh := congrFun (LinearMap.mem_ker.mp hf) ee
    exact he.1 hh
  have hcard : Fintype.card E = Module.finrank ℂ V := by
    apply le_antisymm hli.fintype_card_le_finrank
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hev
  refine ⟨Set.toFinite _, ?_⟩
  refine ⟨Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge, ?_⟩
  intro e
  simpa only [Module.Basis.mk_apply] using hc e
end MaximalSeshadri
end
end
section -- MOD 315: OAI.AlgebraicGeometry.Seshadri.Lattice.NodePolygon
section
namespace MaximalSeshadri.NodalLocal
noncomputable section
open PowerSeries
open scoped BigOperators
public def bivariateCoeff {K : Type*} [Field K] (f : Bivariate K) (e : Exponent) : K :=
  coeff e.1 (coeff e.2 f)
lemma bivariateCoeff_x {K : Type*} [Field K] (f : Bivariate K) (n : ℕ) :
    bivariateCoeff f (n, 0) = coeff n (restrictX K f) := by
  simp [bivariateCoeff, coeff_zero_eq_constantCoeff_apply]
lemma bivariateCoeff_z {K : Type*} [Field K] (f : Bivariate K) (n : ℕ) :
    bivariateCoeff f (0, n) = coeff n (restrictZ K f) := by
  simp [bivariateCoeff, coeff_zero_eq_constantCoeff_apply]
public def bivariateCoeffEquiv : Bivariate ℂ ≃ₗ[ℂ] (Exponent → ℂ) where
  toFun := bivariateCoeff
  invFun c := PowerSeries.mk (fun n => PowerSeries.mk (fun k => c (k, n)))
  left_inv f := by
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    simp [bivariateCoeff]
  right_inv c := by ext e; simp [bivariateCoeff]
  map_add' f g := by ext e; simp [bivariateCoeff]
  map_smul' a f := by ext e; simp [bivariateCoeff]
theorem nodal_initial_weight_bound (f : Bivariate ℂ) (t : ℝ) (ht : 0 < t)
    (e : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hx : restrictX ℂ f ≠ 0) (hz : restrictZ ℂ f ≠ 0) :
    exponentWeight t e * (1 + 1 / t) ≤
      (Module.finrank ℂ (Bivariate ℂ ⧸ intersectionIdeal ℂ f) : ℝ) := by
  have hx' : bivariateCoeff f ((restrictX ℂ f).order.toNat, 0) ≠ 0 := by
    rw [bivariateCoeff_x]
    exact PowerSeries.coeff_order hx
  have hz' : bivariateCoeff f (0, (restrictZ ℂ f).order.toNat) ≠ 0 := by
    rw [bivariateCoeff_z]
    exact PowerSeries.coeff_order hz
  have ha := (he.2 _ hx').1
  have hb := (he.2 _ hz').1
  simp only [exponentWeight, Nat.cast_zero, mul_zero, add_zero, zero_add] at ha hb
  have hc : exponentWeight t e / t ≤ ((restrictZ ℂ f).order.toNat : ℝ) := by
    apply (div_le_iff₀ ht).mpr
    simpa [exponentWeight, mul_comm] using hb
  rw [nodal_intersection_colength ℂ f hx hz, Nat.cast_add]
  dsimp [exponentWeight] at hc ⊢
  have heq : ((e.1 : ℝ) + t * e.2) * (1 + 1 / t) =
      ((e.1 : ℝ) + t * e.2) + ((e.1 : ℝ) + t * e.2) / t := by ring
  rw [heq]
  exact add_le_add ha hc
theorem residual_initial_weight_bound (f : Bivariate ℂ) (d H t n : ℝ)
    (ht : 0 < t) (e : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hx : restrictX ℂ f ≠ 0) (hz : restrictZ ℂ f ≠ 0)
    (hcolength : (Module.finrank ℂ (Bivariate ℂ ⧸ intersectionIdeal ℂ f) : ℝ)
      ≤ n * d * H) :
    exponentWeight t e ≤ n * (d * H * t / (1 + t)) := by
  have h := (nodal_initial_weight_bound f t ht e he hx hz).trans hcolength
  have hden : 0 < 1 + t := by positivity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hden).mpr
  have hs : (1 + 1 / t) * t = 1 + t := by field_simp; ring
  calc
    exponentWeight t e * (1 + t) =
        (exponentWeight t e * (1 + 1 / t)) * t := by rw [mul_assoc, hs]
    _ ≤ (n * d * H) * t := mul_le_mul_of_nonneg_right h ht.le
    _ = n * (d * H * t) := by ring
lemma exponentWeight_add (t : ℝ) (p q : Exponent) :
    exponentWeight t (p + q) = exponentWeight t p + exponentWeight t q := by
  simp only [exponentWeight, Prod.fst_add, Prod.snd_add, Nat.cast_add]
  ring
lemma exponentWeight_pos (t : ℝ) (ht : 0 < t) (p : Exponent) (hp : p ≠ 0) :
    0 < exponentWeight t p := by
  by_cases hx : p.1 = 0
  · have hy : 0 < p.2 := by
      by_contra h
      apply hp
      exact Prod.ext hx (by change p.2 = 0; omega)
    simp only [exponentWeight, hx, Nat.cast_zero, zero_add]
    exact mul_pos ht (by exact_mod_cast hy)
  · have hx' : 0 < p.1 := Nat.pos_of_ne_zero hx
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hx')
      (mul_nonneg ht.le (Nat.cast_nonneg _))
lemma bivariateCoeff_mul (f g : Bivariate ℂ) (e : Exponent) :
    bivariateCoeff (f * g) e =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal e.2, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e.1,
        bivariateCoeff f (p.1, q.1) * bivariateCoeff g (p.2, q.2) := by
  simp only [bivariateCoeff, PowerSeries.coeff_mul, map_sum]
lemma bivariateCoeff_eq_zero_of_weight_lt (f : Bivariate ℂ) (t : ℝ)
    (e p : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hp : exponentWeight t p < exponentWeight t e) : bivariateCoeff f p = 0 := by
  by_contra h
  exact (not_lt_of_ge (he.2 p h).1) hp
lemma bivariateCoeff_eq_zero_of_proper_subterm (f : Bivariate ℂ) (t : ℝ) (ht : 0 < t)
    (e p q v : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hs : p + q = v) (hp : p ≠ 0)
    (hv : exponentWeight t v ≤ exponentWeight t e) : bivariateCoeff f q = 0 := by
  apply bivariateCoeff_eq_zero_of_weight_lt f t e q he
  have hsum := congrArg (exponentWeight t) hs
  rw [exponentWeight_add] at hsum
  have hpos := exponentWeight_pos t ht p hp
  linarith
lemma bivariateCoeff_mul_of_weight_le (u f : Bivariate ℂ) (t : ℝ) (ht : 0 < t)
    (e v : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hv : exponentWeight t v ≤ exponentWeight t e) :
    bivariateCoeff (u * f) v = bivariateCoeff u (0, 0) * bivariateCoeff f v := by
  classical
  rw [bivariateCoeff_mul]
  rw [Finset.sum_eq_single (0, v.2)]
  · rw [Finset.sum_eq_single (0, v.1)]
    · intro p hp hpne
      apply mul_eq_zero_of_right
      apply bivariateCoeff_eq_zero_of_proper_subterm f t ht e (p.1, 0) (p.2, v.2) v he
      · apply Prod.ext
        · exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        · simp
      · intro h
        have hp1 : p.1 = 0 := congrArg Prod.fst h
        apply hpne
        apply Prod.ext hp1
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        omega
      · exact hv
    · intro h
      exact (h (by simp)).elim
  · intro q hq hqne
    apply Finset.sum_eq_zero
    intro p hp
    apply mul_eq_zero_of_right
    apply bivariateCoeff_eq_zero_of_proper_subterm f t ht e (p.1, q.1) (p.2, q.2) v he
    · exact Prod.ext (Finset.HasAntidiagonal.mem_antidiagonal.mp hp) (Finset.HasAntidiagonal.mem_antidiagonal.mp hq)
    · intro h
      have hq1 : q.1 = 0 := congrArg Prod.snd h
      apply hqne
      apply Prod.ext hq1
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      omega
    · exact hv
  · intro h
    exact (h (by simp)).elim
theorem lexInitial_unit_mul (u f : Bivariate ℂ) (t : ℝ) (ht : 0 < t)
    (e : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hu : bivariateCoeff u (0, 0) ≠ 0) :
    LexInitial (bivariateCoeff (u * f)) t e := by
  constructor
  · rw [bivariateCoeff_mul_of_weight_le u f t ht e e he le_rfl]
    exact mul_ne_zero hu he.1
  · intro v hv
    by_cases hle : exponentWeight t v ≤ exponentWeight t e
    · rw [bivariateCoeff_mul_of_weight_le u f t ht e v he hle] at hv
      exact he.2 v (right_ne_zero_of_mul hv)
    · exact ⟨(lt_of_not_ge hle).le, fun h => (hle h.symm.le).elim⟩
lemma bivariateCoeff_node_pow_mul (f : Bivariate ℂ) (j : ℕ) (v : Exponent) :
    bivariateCoeff (nodeEquation ℂ ^ j * f) v =
      if j ≤ v.1 ∧ j ≤ v.2 then bivariateCoeff f (v.1 - j, v.2 - j) else 0 := by
  have heq : nodeEquation ℂ ^ j * f =
      C ((X : PowerSeries ℂ) ^ j) * ((X : Bivariate ℂ) ^ j * f) := by
    rw [nodeEquation, mul_pow, ← map_pow, mul_assoc]
  rw [heq]
  simp only [bivariateCoeff, coeff_C_mul, coeff_X_pow_mul']
  by_cases hx : j ≤ v.1 <;> by_cases hz : j ≤ v.2 <;>
    simp [hx, hz]
lemma bivariateCoeff_node_pow_mul_add (f : Bivariate ℂ) (j : ℕ) (e : Exponent) :
    bivariateCoeff (nodeEquation ℂ ^ j * f) (e + (j, j)) = bivariateCoeff f e := by
  simp [bivariateCoeff_node_pow_mul]
theorem lexInitial_node_pow_mul (f : Bivariate ℂ) (j : ℕ) (t : ℝ)
    (e : Exponent) (he : LexInitial (bivariateCoeff f) t e) :
    LexInitial (bivariateCoeff (nodeEquation ℂ ^ j * f)) t (e + (j, j)) := by
  constructor
  · rw [bivariateCoeff_node_pow_mul_add]
    exact he.1
  · intro p hp
    have hpp : j ≤ p.1 ∧ j ≤ p.2 := by
      by_contra h
      rw [bivariateCoeff_node_pow_mul, if_neg h] at hp
      exact hp rfl
    let q : Exponent := (p.1 - j, p.2 - j)
    have heqp : p = q + (j, j) := by
      apply Prod.ext <;> dsimp [q] <;> omega
    have hq : bivariateCoeff f q ≠ 0 := by
      simpa only [bivariateCoeff_node_pow_mul, if_pos hpp] using hp
    obtain ⟨hw, hb⟩ := he.2 q hq
    constructor
    · rw [heqp, exponentWeight_add, exponentWeight_add]
      linarith
    · intro h
      rw [heqp, exponentWeight_add, exponentWeight_add] at h
      have hb' := hb (add_right_cancel h)
      simpa only [heqp, Prod.snd_add] using Nat.add_le_add_right hb' j
theorem lexInitial_nodal_factor (u f : Bivariate ℂ) (j : ℕ) (t : ℝ) (ht : 0 < t)
    (e : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hu : bivariateCoeff u (0, 0) ≠ 0) :
    LexInitial (bivariateCoeff ((u * nodeEquation ℂ) ^ j * f)) t (e + (j, j)) := by
  have huj : bivariateCoeff (u ^ j) (0, 0) ≠ 0 := by
    simpa only [bivariateCoeff, coeff_zero_eq_constantCoeff_apply, map_pow] using
      pow_ne_zero j hu
  have hh := lexInitial_unit_mul (u ^ j) (nodeEquation ℂ ^ j * f) t ht (e + (j, j))
    (lexInitial_node_pow_mul f j t e he) huj
  simpa only [mul_pow, mul_assoc] using hh
end
end MaximalSeshadri.NodalLocal
namespace MaximalSeshadri
noncomputable section
open scoped BigOperators
public def nodeQuadrilateral (a b c : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), (a, 0), (c, c), (0, b)}
theorem mem_nodeQuadrilateral_of_residual (a b c k x y j : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hj : 0 ≤ j)
    (h : x / a + y / b + j / c ≤ k) :
    (x + j, y + j) ∈ nodeQuadrilateral (k * a) (k * b) (k * c) := by
  let w : Fin 4 → ℝ := ![1 - (x / a + y / b + j / c) / k,
    x / (k * a), j / (k * c), y / (k * b)]
  let z : Fin 4 → ℝ × ℝ := ![(0, 0), (k * a, 0), (k * c, k * c), (0, k * b)]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · dsimp [w]
      have hh := (div_le_one hk).mpr h
      linarith
    · exact div_nonneg hx (mul_pos hk ha).le
    · exact div_nonneg hj (mul_pos hk hc).le
    · exact div_nonneg hy (mul_pos hk hb).le
  have hsum : ∑ i : Fin 4, w i = 1 := by
    simp only [Fin.sum_univ_four]
    dsimp [w]
    field_simp
    ring
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 4)), z i ∈
      nodeQuadrilateral (k * a) (k * b) (k * c) := by
    intro i _
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [z]
  have hm := (convex_convexHull ℝ _).sum_mem hw hsum hz
  have heq : ∑ i : Fin 4, w i • z i = (x + j, y + j) := by
    simp only [Fin.sum_univ_four]
    apply Prod.ext <;> dsimp [w, z] <;> field_simp <;> ring
  rwa [heq] at hm
namespace NodalLocal
theorem nodal_factor_quadrilateral (u f : Bivariate ℂ) (j : ℕ)
    (d H t k n : ℝ) (hd : 0 < d) (hH : 0 < H) (ht : 0 < t) (hk : 0 < k)
    (e : Exponent) (he : LexInitial (bivariateCoeff f) t e)
    (hu : bivariateCoeff u (0, 0) ≠ 0)
    (hx : restrictX ℂ f ≠ 0) (hz : restrictZ ℂ f ≠ 0)
    (hcolength : (Module.finrank ℂ (Bivariate ℂ ⧸ intersectionIdeal ℂ f) : ℝ)
      ≤ n * d * H) (hdegree : n + (j : ℝ) * d = k) :
    ∀ p, LexInitial (bivariateCoeff ((u * nodeEquation ℂ) ^ j * f)) t p →
      ((p.1 : ℝ), (p.2 : ℝ)) ∈ nodeQuadrilateral
        (k * (d * H * t / (1 + t))) (k * (d * H / (1 + t))) (k / d) := by
  intro p hp
  have hpe := hp.unique (lexInitial_nodal_factor u f j t ht e he hu)
  subst p
  have hweight := residual_initial_weight_bound f d H t n ht e he hx hz hcolength
  have hden : 0 < 1 + t := by positivity
  have ha : 0 < d * H * t / (1 + t) := by positivity
  have hb : 0 < d * H / (1 + t) := by positivity
  have hres : (e.1 : ℝ) / (d * H * t / (1 + t)) +
      (e.2 : ℝ) / (d * H / (1 + t)) ≤ n := by
    have heq : (e.1 : ℝ) / (d * H * t / (1 + t)) +
        (e.2 : ℝ) / (d * H / (1 + t)) =
        exponentWeight t e / (d * H * t / (1 + t)) := by
      dsimp [exponentWeight]
      field_simp
    rw [heq]
    exact (div_le_iff₀ ha).mpr hweight
  have hh : (e.1 : ℝ) / (d * H * t / (1 + t)) +
      (e.2 : ℝ) / (d * H / (1 + t)) + (j : ℝ) / (1 / d) ≤ k := by
    simp only [div_div_eq_mul_div, div_one]
    linarith
  have hm := mem_nodeQuadrilateral_of_residual
    (d * H * t / (1 + t)) (d * H / (1 + t)) (1 / d) k e.1 e.2 j
    ha hb (by positivity) hk (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hh
  simpa only [Prod.fst_add, Prod.snd_add, Nat.cast_add, mul_one_div] using hm
end NodalLocal
end
end MaximalSeshadri
end
end
section -- MOD 316: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionGermSystem
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory Abelian TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.ActualInterpolation MaximalSeshadri.LocalComparison
variable {X : Scheme.{0}}
lemma global_smul_eq_scalarEnd {M : X.Modules} (r : Γ(X,⊤)) (s : O X ⟶ M) :
    r • s = scalarEnd r ≫ s := by
  ext U a
  change Γ(X,U) at a
  change (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) • s.app U a =
    s.app U ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) * a)
  exact (s.app_smul _ _).symm
public def affineCoefficientLinear (g : X ⟶ Spec (CommRingCat.of ℂ))
    {M : X.Modules} (U : X.affineOpens) (e : M.restrict U.1.ι ≅ O U.1.toScheme) :
    letI := complexSectionModule g M
    letI : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
    GlobalSections X M →ₗ[ℂ] Γ(X,U.1) := by
  letI := complexSectionModule g M
  letI : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
  refine { toFun := affineCoefficient U e
           map_add' := ?_
           map_smul' := ?_ }
  · intro s t
    exact (congrArg (fun sectionValue => U.1.topIso.hom (coefficient e sectionValue))
      (restrictSection_add U.1.ι s t)).trans
      ((congrArg U.1.topIso.hom
        (coefficient_add e (restrictSection U.1.ι s) (restrictSection U.1.ι t))).trans
        (map_add U.1.topIso.hom.hom _ _))
  · intro c s
    change affineCoefficient U e (baseScalars g c • s) =
      openScalars g U.1 c * affineCoefficient U e s
    refine (congrArg (affineCoefficient U e)
      (global_smul_eq_scalarEnd (baseScalars g c) s)).trans ?_
    refine (congrArg U.1.topIso.hom
      (coefficient_restrict_scalar_comp U.1.ι e (baseScalars g c) s)).trans ?_
    refine (map_mul U.1.topIso.hom.hom _ _).trans ?_
    apply congrArg (fun value => value * affineCoefficient U e s)
    change (U.1.ι.appTop ≫ U.1.topIso.hom) (baseScalars g c) = openScalars g U.1 c
    have H := congrArg (fun f : ℂ →+* Γ(X,U.1) => f c) (topIso_baseScalars g U.1)
    rw [baseScalars_comp_actual] at H
    exact H
lemma affineCoefficientLinear_injective [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (U : X.affineOpens) [Nonempty U.1]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Function.Injective (affineCoefficientLinear g U e) := by
  intro s t h
  apply L.restricted_coefficient_injective U.1.ι e
  exact (ConcreteCategory.bijective_of_isIso U.1.topIso.hom).injective h
lemma Surface.sections_finite (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (M : LineBundle S.scheme) :
    letI := complexSectionModule S.structureMap M.sheaf
    Module.Finite ℂ (GlobalSections S.scheme M.sheaf) := by
  let := complexSectionModule S.structureMap M.sheaf
  let := Module.compHom (cohomology M.sheaf 0) (baseScalars S.structureMap)
  let := S.H0_finite L hL M
  let e := Ext.linearEquiv₀ (R := Γ(S.scheme,⊤)) (X := structureSheaf S.scheme) (Y := M.sheaf)
  exact Module.Finite.equiv (show cohomology M.sheaf 0 ≃ₗ[ℂ] GlobalSections S.scheme M.sheaf from
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (baseScalars S.structureMap r) x })
lemma germCoefficients_eq_bivariate {A M : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] (coord : M →ₗ[ℂ] A)
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ)) (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0) (s : M) :
    germCoefficients coord q hq s = NodalLocal.bivariateCoeff (bivariateTaylor q hq (coord s)) := by
  funext e
  exact (biCoeff_biSeries _ e).symm
lemma germCoefficients_injective_of_taylor {A M : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] (coord : M →ₗ[ℂ] A)
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ)) (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hc : Function.Injective coord) (ht : Function.Injective (analyticTaylor q hq)) :
    Function.Injective (germCoefficients coord q hq) := by
  intro s t h
  apply hc
  apply ht
  exact congrArg (fun c => (FormalCoordinates.binaryEquiv ℂ).symm (biSeries c)) h
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 317: OAI.AlgebraicGeometry.Seshadri.Jets.BinaryJetDimension
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped BigOperators
lemma binary_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]
public def binaryJetEquiv (n : ℕ) : JetIndex (Fin 2) n ≃ (i : Fin n) × Fin (i.val+1) where
  toFun d := ⟨⟨d.val.degree,d.property⟩,⟨d.val 0,by change d.val 0 < d.val.degree+1; rw [binary_degree]; omega⟩⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm ![a.2.val,a.1.val-a.2.val],by
    rw [binary_degree]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h := a.2.isLt
    have h' := a.1.isLt
    omega⟩
  left_inv d := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp
    · change d.val.degree - d.val 0 = d.val 1
      rw [binary_degree]
      omega
  right_inv a := by
    rcases a with ⟨i,j⟩
    have hd : (Finsupp.equivFunOnFinite.symm ![j.val,i.val-j.val]).degree = i.val := by
      rw [binary_degree]
      simp only [Finsupp.coe_equivFunOnFinite_symm,Matrix.cons_val_zero,Matrix.cons_val_one]
      omega
    exact Sigma.ext (Fin.ext hd) ((Fin.heq_ext_iff (congrArg (·+1) hd)).mpr rfl)
lemma card_binaryJet (n : ℕ) :
    2 * Nat.card (JetIndex (Fin 2) n) = n*(n+1) := by
  rw [Nat.card_congr (binaryJetEquiv n)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin]
  have h : ∀ n : ℕ, 2 * (∑ i ∈ Finset.range n, (i+1)) = n*(n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; nlinarith
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1) n]
  exact h n
end
end MaximalSeshadri.AlgebraicJets
end
end
section -- MOD 318: OAI.AlgebraicGeometry.Seshadri.Jets.SectionJetDimensions
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.AlgebraicJets MaximalSeshadri.ProjectiveBertini
lemma Surface.sections_finrank (S : Surface) (M : LineBundle S.scheme) :
    letI := complexSectionModule S.structureMap M.sheaf
    Module.finrank ℂ (GlobalSections S.scheme M.sheaf) =
      cohomologyDimension S.structureMap M.sheaf 0 := by
  let := complexSectionModule S.structureMap M.sheaf
  let := Module.compHom (cohomology M.sheaf 0) (baseScalars S.structureMap)
  let e := Ext.linearEquiv₀ (R := Γ(S.scheme,⊤)) (X := structureSheaf S.scheme) (Y := M.sheaf)
  let e' : cohomology M.sheaf 0 ≃ₗ[ℂ] GlobalSections S.scheme M.sheaf :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (baseScalars S.structureMap r) x }
  exact e'.finrank_eq.symm
lemma finite_affine_jet_test {A : Type} [CommRing A] [Algebra ℂ A]
    (t : Fin 2 → A) (het : (MvPolynomial.aeval (R := ℂ) t).toRingHom.Etale)
    (ρ : A →ₐ[ℂ] ℂ) (n : ℕ) :
    ∃ J : A →ₗ[ℂ] (JetIndex (Fin 2) n → ℂ),
      ∀ a, J a = 0 ↔ a ∈ (RingHom.ker ρ)^n := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨0,fun a => ?_⟩
    simp
  let φ := MvPolynomial.aeval (R := ℂ) t
  let := φ.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) A :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) A := RingHom.etale_algebraMap.mp het
  obtain ⟨D,hD⟩ := exists_regular_jet_coeffs (σ := Fin 2) (F := ℂ) (S := A) n (Nat.pos_of_ne_zero hn)
  let J : A →ₗ[ℂ] (JetIndex (Fin 2) n → ℂ) :=
    LinearMap.pi fun d => ρ.toLinearMap.comp ((LinearMap.proj d).comp D)
  refine ⟨J,fun a => ?_⟩
  rw [hD ρ a,funext_iff]
  rfl
theorem Surface.exists_section_with_point_orders (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme)
    {r : ℕ} (U : Fin r → S.scheme.affineOpens)
    (e : ∀ i, M.sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme)
    (t : ∀ i, Fin 2 → Γ(S.scheme,(U i).1))
    (het : ∀ i, (MvPolynomial.eval₂Hom (openScalars S.structureMap (U i).1) (t i)).Etale)
    (ρ : ∀ i, letI := (openScalars S.structureMap (U i).1).toAlgebra;
      Γ(S.scheme,(U i).1) →ₐ[ℂ] ℂ) (n : Fin r → ℕ)
    (hd : ∑ i, n i*(n i+1) < 2*cohomologyDimension S.structureMap M.sheaf 0) :
    ∃ s : O S.scheme ⟶ M.sheaf, s ≠ 0 ∧
      ∀ i, affineCoefficient (U i) (e i) s ∈ (RingHom.ker (ρ i))^(n i) := by
  classical
  let := complexSectionModule S.structureMap M.sheaf
  let := S.sections_finite L hL M
  let (i : Fin r) : Algebra ℂ Γ(S.scheme,(U i).1) := (openScalars S.structureMap (U i).1).toAlgebra
  choose J hJ using fun i => finite_affine_jet_test (t i) (het i) (ρ i) (n i)
  let T : GlobalSections S.scheme M.sheaf →ₗ[ℂ] ((i : Fin r) → JetIndex (Fin 2) (n i) → ℂ) :=
    LinearMap.pi fun i => (J i).comp (affineCoefficientLinear S.structureMap (U i) (e i))
  have hT (s : GlobalSections S.scheme M.sheaf) : T s = 0 ↔
      ∀ i, affineCoefficient (U i) (e i) s ∈ (RingHom.ker (ρ i))^(n i) := by
    rw [funext_iff]
    exact forall_congr' fun i => hJ i _
  have hdim : 2 * Module.finrank ℂ ((i : Fin r) → JetIndex (Fin 2) (n i) → ℂ) =
      ∑ i, n i*(n i+1) := by
    let (i : Fin r) : Fintype (JetIndex (Fin 2) (n i)) := Fintype.ofFinite _
    rw [Module.finrank_pi_fintype,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Module.finrank_pi]
    simpa only [Nat.card_eq_fintype_card,Finset.card_univ] using card_binaryJet (n i)
  by_contra hnon
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    by_contra hn
    exact hnon ⟨s,hn,(hT s).mp hs⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [S.sections_finrank M] at hle
  omega
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 319: OAI.AlgebraicGeometry.Seshadri.Sheaves.PullbackSectionLinear
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
variable {X Y : Scheme.{0}}
lemma pullbackSection_linear [IsIntegral Y] (g : X ⟶ complexBase) (h : Y ⟶ complexBase)
    (f : Y ⟶ X) (hf : f ≫ g = h) (L : LineBundle X) :
    letI (M : X.Modules) : Module ℂ (O X ⟶ M) := complexSectionModule g M
    letI (M : Y.Modules) : Module ℂ (O Y ⟶ M) := complexSectionModule h M
    (∀ s t : (O X ⟶ L.sheaf), pullbackSection f (s+t) = pullbackSection f s + pullbackSection f t) ∧
    (∀ (c : ℂ) (s : (O X ⟶ L.sheaf)), pullbackSection f (c • s) = c • (pullbackSection f s : (O Y ⟶ (L.pullback f).sheaf))) := by
  classical
  let (M : X.Modules) : Module ℂ (O X ⟶ M) := complexSectionModule g M
  let (M : Y.Modules) : Module ℂ (O Y ⟶ M) := complexSectionModule h M
  let y : Y := Classical.arbitrary Y
  obtain ⟨V,hyV,⟨eV⟩,-⟩ := common_affine_frames L L (f y)
  obtain ⟨eF,heF⟩ := pullback_affine_coefficient f V eV
  obtain ⟨_,⟨W,hW,rfl⟩,hyW,hWV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ f ⁻¹ᵁ V.1 from hyV) (f ⁻¹ᵁ V.1).isOpen
  let U : Y.affineOpens := ⟨W,hW⟩
  let eU := frameOnSmaller eF U.1 hWV
  let : Nonempty U.1 := ⟨⟨y,hyW⟩⟩
  let : Algebra ℂ Γ(X,V.1) := (openScalars g V.1).toAlgebra
  let : Algebra ℂ Γ(Y,U.1) := (openScalars h U.1).toAlgebra
  let A := affineCoefficientLinear h U eU
  let B := affineCoefficientLinear g V eV
  let F := affineMapAlgHom h g f hf V U hWV
  have hA := affineCoefficientLinear_injective h (L.pullback f) U eU
  have he (s : (O X ⟶ L.sheaf)) : A (pullbackSection f s) = F (B s) := heF U hWV s
  let := complexSectionModule g L.sheaf
  let := complexSectionModule h ((Scheme.Modules.pullback f).obj L.sheaf)
  constructor
  · intro s t
    apply hA
    change A (pullbackSection f (s+t)) = A (pullbackSection f s + pullbackSection f t)
    calc
      A (pullbackSection f (s+t)) = F (B (s+t)) := he _
      _ = F (B s + B t) := congrArg F (B.map_add s t)
      _ = F (B s) + F (B t) := map_add F _ _
      _ = A (pullbackSection f s) + A (pullbackSection f t) :=
        congrArg₂ (· + ·) (he s).symm (he t).symm
      _ = A (pullbackSection f s + pullbackSection f t) := (A.map_add _ _).symm
  · intro c s
    apply hA
    change A (pullbackSection f (c • s)) = A (c • pullbackSection f s)
    calc
      A (pullbackSection f (c • s)) = F (B (c • s)) := he _
      _ = F (c • B s) := congrArg F (B.map_smul c s)
      _ = c • F (B s) := map_smul F c (B s)
      _ = c • A (pullbackSection f s) := congrArg (c • ·) (he s).symm
      _ = A (c • pullbackSection f s) := (A.map_smul c _).symm
public def pullbackSectionLinear [IsIntegral Y] (g : X ⟶ complexBase) (h : Y ⟶ complexBase)
    (f : Y ⟶ X) (hf : f ≫ g = h) (L : LineBundle X) :
    letI (M : X.Modules) : Module ℂ (O X ⟶ M) := complexSectionModule g M
    letI (M : Y.Modules) : Module ℂ (O Y ⟶ M) := complexSectionModule h M
    (O X ⟶ L.sheaf) →ₗ[ℂ] (O Y ⟶ (L.pullback f).sheaf) := by
  letI (M : X.Modules) : Module ℂ (O X ⟶ M) := complexSectionModule g M
  letI (M : Y.Modules) : Module ℂ (O Y ⟶ M) := complexSectionModule h M
  exact { toFun := pullbackSection f
          map_add' := (pullbackSection_linear g h f hf L).1
          map_smul' := (pullbackSection_linear g h f hf L).2 }
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 320: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupSectionDimensions
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini MaximalSeshadri.AlgebraicJets
lemma finrank_bound_of_kernel_in_range {V W Q : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup Q]
    [Module ℂ V] [Module ℂ W] [Module ℂ Q] [Module.Finite ℂ V] [Module.Finite ℂ W]
    [Module.Finite ℂ Q] (D : W →ₗ[ℂ] V) (T : V →ₗ[ℂ] Q)
    (hD : Function.Injective D) (hT : T.ker ≤ D.range) :
    Module.finrank ℂ V ≤ Module.finrank ℂ W + Module.finrank ℂ Q := by
  have h₁ := Submodule.finrank_mono hT
  rw [LinearMap.finrank_range_of_inj hD] at h₁
  have h₂ : Module.finrank ℂ T.range ≤ Module.finrank ℂ Q := T.range.finrank_le
  have h₃ := T.finrank_range_add_finrank_ker
  omega
public def sectionPostcompose {X : Scheme.{0}} (g : X ⟶ complexBase) {M N : X.Modules}
    (φ : M ⟶ N) :
    letI (P : X.Modules) : Module ℂ (O X ⟶ P) := complexSectionModule g P
    (O X ⟶ M) →ₗ[ℂ] (O X ⟶ N) := by
  let (P : X.Modules) : Module ℂ (O X ⟶ P) := complexSectionModule g P
  refine { toFun := fun s => s ≫ φ
           map_add' := fun s t => Preadditive.add_comp _ _ _ s t φ
           map_smul' := fun c s => ?_ }
  exact Linear.smul_comp _ _ _ (baseScalars g c) s φ
theorem Surface.exceptional_twist_sections_bounds (S T : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple)
    (A : LineBundle T.scheme) (hA : A.IsAmple)
    {r : ℕ} (p : Configuration S r) (f : T.scheme ⟶ S.scheme)
    (hf : f ≫ S.structureMap = T.structureMap)
    (hbl : IsBlowup (centreIdeal S r p) f)
    (J : LineBundle T.scheme) (ι : J.sheaf ⟶ O T.scheme)
    (hJ : PresentsPullbackIdeal (centreIdeal S r p) f J ι)
    (M : LineBundle S.scheme) (n : ℕ) :
    cohomologyDimension T.structureMap ((J.pow n).tensor (M.pullback f)).sheaf 0 ≤
      cohomologyDimension S.structureMap M.sheaf 0 ∧
    2*cohomologyDimension S.structureMap M.sheaf 0 ≤
      2*cohomologyDimension T.structureMap ((J.pow n).tensor (M.pullback f)).sheaf 0 + r*n*(n+1) := by
  classical
  have : IsProper (f ≫ S.structureMap) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f S.structureMap
  have := S.blowup_structureMap_isIso p hbl
  have hmono : Mono (C := T.scheme.Modules) (idealPowerInclusion J ι n) :=
    @idealPowerInclusion_mono T.scheme J ι hJ.1 n
  have : Mono (C := T.scheme.Modules)
      (tensorInclusion (J.pow n) (M.pullback f) (idealPowerInclusion J ι n)) :=
    @tensorInclusion_mono T.scheme (J.pow n) (M.pullback f) (idealPowerInclusion J ι n) hmono
  let B := (J.pow n).tensor (M.pullback f)
  let φ := tensorInclusion (J.pow n) (M.pullback f) (idealPowerInclusion J ι n)
  let (P : S.scheme.Modules) : Module ℂ (O S.scheme ⟶ P) := complexSectionModule S.structureMap P
  let (P : T.scheme.Modules) : Module ℂ (O T.scheme ⟶ P) := complexSectionModule T.structureMap P
  have : Module.Finite ℂ (O S.scheme ⟶ M.sheaf) := S.sections_finite L hL M
  have : Module.Finite ℂ (O T.scheme ⟶ B.sheaf) := T.sections_finite A hA B
  let E := LinearEquiv.ofBijective (pullbackSectionLinear S.structureMap T.structureMap f hf M)
    (M.pullbackSection_bijective f)
  let D : (O T.scheme ⟶ B.sheaf) →ₗ[ℂ] (O S.scheme ⟶ M.sheaf) :=
    E.symm.toLinearMap.comp (sectionPostcompose T.structureMap φ)
  have hD : Function.Injective D := E.symm.injective.comp (fun a b h => (cancel_mono φ).mp h)
  have hS : Module.finrank ℂ (O S.scheme ⟶ M.sheaf) = cohomologyDimension S.structureMap M.sheaf 0 := S.sections_finrank M
  have hT : Module.finrank ℂ (O T.scheme ⟶ B.sheaf) = cohomologyDimension T.structureMap B.sheaf 0 := T.sections_finrank B
  have hup := LinearMap.finrank_le_finrank_of_injective hD
  rw [hS,hT] at hup
  refine ⟨hup,?_⟩
  choose U hp hU e t het using fun i : Fin r => S.etale_line_frame_inside M ⊤
    (p.val i).image (by trivial)
  choose ρ hρ using fun i => affineComplexPoint_factor S.structureMap (U i) (p.val i) (hp i)
  let (i : Fin r) : Algebra ℂ Γ(S.scheme,(U i).1) := (openScalars S.structureMap (U i).1).toAlgebra
  choose K hK using fun i => finite_affine_jet_test (t i) (het i) (ρ i) n
  let F : (O S.scheme ⟶ M.sheaf) →ₗ[ℂ] (Fin r → JetIndex (Fin 2) n → ℂ) :=
    LinearMap.pi fun i => (K i).comp (affineCoefficientLinear S.structureMap (U i) (e i))
  have hker : F.ker ≤ D.range := by
    intro s hs
    have hs' : ∀ i, affineCoefficient (U i) (e i) s ∈ (RingHom.ker (ρ i))^n := by
      intro i
      apply (hK i _).mp
      exact congrFun hs i
    obtain ⟨q,hq,-⟩ := lift_section_of_local_ideal_power f (centreIdeal S r p) J ι hJ M n s
      (centre_local_power_membership S p M n s U e ρ hρ hs')
    refine ⟨q,?_⟩
    exact (congrArg E.symm.toFun hq).trans (E.symm_apply_apply s)
  have H := finrank_bound_of_kernel_in_range D F hD hker
  rw [hS,hT] at H
  have hdim : 2*Module.finrank ℂ (Fin r → JetIndex (Fin 2) n → ℂ) = r*n*(n+1) := by
    let : Fintype (JetIndex (Fin 2) n) := Fintype.ofFinite _
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn := card_binaryJet n
    simp only [Nat.card_eq_fintype_card] at hn
    nlinarith
  change 2*cohomologyDimension S.structureMap M.sheaf 0 ≤
    2*cohomologyDimension T.structureMap B.sheaf 0 + r*n*(n+1)
  omega
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 321: OAI.AlgebraicGeometry.Seshadri.Cohomology.CurveH1Bound
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
lemma curve_euler_expansion (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    eulerCharacteristic p 1 M =
      (cohomologyDimension p M 0 : ℤ) - (cohomologyDimension p M 1 : ℤ) := by
  simp [eulerCharacteristic,Finset.sum_range_succ,sub_eq_add_neg]
theorem projective_curve_H1_le {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (M : LineBundle X)
    (hdeg : 0 ≤ eulerCharacteristic p 1 M.sheaf - eulerCharacteristic p 1 (O X)) :
    cohomologyDimension p M.sheaf 1 ≤ cohomologyDimension p (O X) 1 := by
  classical
  have : IsClosedImmersion (sectionsMorphism
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a ha) :=
      inferInstanceAs (IsClosedImmersion (sectionsMorphism (baseScalars p) a ha))
  by_cases h : ∃ s : O X ⟶ M.sheaf, s ≠ 0
  · obtain ⟨s,hs⟩ := h
    have : Subsingleton (cohomology (cokernel s) 1) := ⟨fun x y =>
      (M.cokernel_ext_zero hd.le s hs 0 x).trans (M.cokernel_ext_zero hd.le s hs 0 y).symm⟩
    let B : LineBundle X := ⟨O X, fun x =>
      ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩⟩
    exact cohomologyDimension_le_of_shortExact p (M.section_shortExact s hs) 1
      (projective_curve_cohomology_finite p hd a ha B 1)
  · have hz : cohomologyDimension p M.sheaf 0 = 0 := by
      let := Module.compHom (cohomology M.sheaf 0) (baseScalars p)
      have : Subsingleton (cohomology M.sheaf 0) := ⟨fun x y => by
        apply (Ext.linearEquiv₀ (R := Γ(X,⊤))).injective
        apply Eq.trans (not_exists.mp h _ |> not_not.mp)
        exact (not_exists.mp h _ |> not_not.mp).symm⟩
      exact Module.finrank_zero_of_subsingleton
    rw [curve_euler_expansion,curve_euler_expansion,hz] at hdeg
    have h0 : (0 : ℤ) ≤ cohomologyDimension p (O X) 0 := Nat.cast_nonneg _
    exact_mod_cast (show (cohomologyDimension p M.sheaf 1 : ℤ) ≤
      cohomologyDimension p (O X) 1 by omega)
theorem IntegralCurve.H1_le (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (M : LineBundle C.scheme)
    (hdeg : 0 ≤ eulerCharacteristic (C.embedding ≫ S.structureMap) 1 M.sheaf -
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme)) :
    cohomologyDimension (C.embedding ≫ S.structureMap) M.sheaf 1 ≤
      cohomologyDimension (C.embedding ≫ S.structureMap) (O C.scheme) 1 := by
  obtain ⟨σ,hσ,N,a,ha,hclosed⟩ := C.exists_projective_sections S A hA
  let := hσ
  have := hclosed
  exact projective_curve_H1_le (C.embedding ≫ S.structureMap) C.dimension a ha M hdeg
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 322: OAI.AlgebraicGeometry.Seshadri.Intersection.ExactDimensionBound
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames
lemma finrank_middle_le_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K U]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Module.finrank K V ≤ Module.finrank K U + Module.finrank K W := by
  have he := g.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp h] at he
  have hf := f.finrank_range_le
  have hg := g.range.finrank_le
  omega
variable {X : Scheme.{0}}
local instance : HasExt.{1} X.Modules := schemeHasExt
theorem cohomologyDimension_untwist_bound (p : X ⟶ Spec (CommRingCat.of ℂ))
    {T : ShortComplex X.Modules} (hT : T.ShortExact) (n : ℕ)
    (hf₁ : letI := Module.compHom (cohomology T.X₁ (n+1)) (baseScalars p)
      Module.Finite ℂ (cohomology T.X₁ (n+1)))
    (hf₂ : letI := Module.compHom (cohomology T.X₂ (n+1)) (baseScalars p)
      Module.Finite ℂ (cohomology T.X₂ (n+1)))
    (hf₃ : letI := Module.compHom (cohomology T.X₃ n) (baseScalars p)
      Module.Finite ℂ (cohomology T.X₃ n)) :
    cohomologyDimension p T.X₁ (n+1) ≤
      cohomologyDimension p T.X₃ n + cohomologyDimension p T.X₂ (n+1) := by
  let := sheafComplexLinear p
  let h₁ : Module.Finite ℂ (Ext (O X) T.X₁ (n+1)) := by
    change @Module.Finite ℂ (cohomology T.X₁ (n+1)) _ _ (complexExtModule p T.X₁ (n+1))
    rw [complexExtModule_eq]
    exact hf₁
  let h₂ : Module.Finite ℂ (Ext (O X) T.X₂ (n+1)) := by
    change @Module.Finite ℂ (cohomology T.X₂ (n+1)) _ _ (complexExtModule p T.X₂ (n+1))
    rw [complexExtModule_eq]
    exact hf₂
  let h₃ : Module.Finite ℂ (Ext (O X) T.X₃ n) := by
    change @Module.Finite ℂ (cohomology T.X₃ n) _ _ (complexExtModule p T.X₃ n)
    rw [complexExtModule_eq]
    exact hf₃
  have H := finrank_middle_le_of_exact
    (Cohomology.cohomologyBoundary (K := ℂ) (O X) hT n)
    (Cohomology.cohomologyMap₁ (K := ℂ) (O X) (S := T) (n+1))
    (Cohomology.cohomology_exact₁ (K := ℂ) (O X) hT n)
  change @Module.finrank ℂ (cohomology T.X₁ (n+1)) _ _ (complexExtModule p T.X₁ (n+1)) ≤
    @Module.finrank ℂ (cohomology T.X₃ n) _ _ (complexExtModule p T.X₃ n) +
    @Module.finrank ℂ (cohomology T.X₂ (n+1)) _ _ (complexExtModule p T.X₂ (n+1)) at H
  rw [complexExtModule_eq, complexExtModule_eq, complexExtModule_eq] at H
  exact H
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 323: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceH2Untwist
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
lemma cohomologyDimension_pushforward {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    cohomologyDimension p ((Scheme.Modules.pushforward i).obj M) n =
      cohomologyDimension (i ≫ p) M n := by
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward i).obj M) n) (baseScalars p)
  let := Module.compHom (cohomology M n) (baseScalars (i ≫ p))
  exact (ClosedPushforward.cohomologyEquiv i p M n).finrank_eq.symm
theorem generated_section_H2_untwist (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L M : LineBundle S.scheme)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ L.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1)
    (hdeg : let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
      0 ≤ curveDegree S (L.tensor M) C) :
    cohomologyDimension S.structureMap M.sheaf 2 ≤
      cohomologyDimension ((sectionIdeal k s hs v).subschemeι ≫ S.structureMap)
        (O (sectionIdeal k s hs v).subscheme) 1 +
      cohomologyDimension S.structureMap (L.tensor M).sheaf 2 := by
  let I := sectionIdeal k s hs v
  let C : IntegralCurve S := ⟨I.subscheme,I.subschemeι,inferInstance,inferInstance,hd⟩
  let N := (L.tensor M).pullback C.embedding
  let φ : M.sheaf ⟶ (L.tensor M).sheaf :=
    sectionMultiply L M (sectionCombination k s v)
  let : Mono φ := sectionMultiply_mono L M (sectionCombination k s v) hne
  obtain ⟨hz,hseq⟩ := CartierSequence.exact S.structureMap M (L.tensor M) φ I (by
    intro x
    obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
    refine ⟨U,hx,f,tensorFrame L M U.1 e f,?_⟩
    exact (sectionIdeal_on_any_frame k s hs v U e).trans
      (tensor_multiply_ideal L M (sectionCombination k s v) U e f).symm)
  have H := cohomologyDimension_untwist_bound S.structureMap hseq 1
    (S.cohomology_finite A hA M 2) (S.cohomology_finite A hA (L.tensor M) 2)
    (C.pushforward_cohomology_finite S A hA N 1)
  change cohomologyDimension S.structureMap M.sheaf 2 ≤
    cohomologyDimension S.structureMap ((Scheme.Modules.pushforward C.embedding).obj N.sheaf) 1 +
    cohomologyDimension S.structureMap (L.tensor M).sheaf 2 at H
  rw [cohomologyDimension_pushforward] at H
  exact H.trans (Nat.add_le_add_right (C.H1_le S A hA N hdeg) _)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 324: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceH1Growth
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}}
local instance : HasExt.{1} X.Modules := schemeHasExt
lemma cohomologyDimension_middle_bound (p : X ⟶ Spec (CommRingCat.of ℂ))
    {T : ShortComplex X.Modules} (hT : T.ShortExact) (n : ℕ)
    (hf₁ : letI := Module.compHom (cohomology T.X₁ n) (baseScalars p)
      Module.Finite ℂ (cohomology T.X₁ n))
    (hf₂ : letI := Module.compHom (cohomology T.X₂ n) (baseScalars p)
      Module.Finite ℂ (cohomology T.X₂ n))
    (hf₃ : letI := Module.compHom (cohomology T.X₃ n) (baseScalars p)
      Module.Finite ℂ (cohomology T.X₃ n)) :
    cohomologyDimension p T.X₂ n ≤ cohomologyDimension p T.X₁ n +
      cohomologyDimension p T.X₃ n := by
  let := Module.compHom (cohomology T.X₁ n) (baseScalars p)
  let := Module.compHom (cohomology T.X₂ n) (baseScalars p)
  let := Module.compHom (cohomology T.X₃ n) (baseScalars p)
  let := hf₁
  let := hf₂
  let := hf₃
  let f : cohomology T.X₁ n →ₗ[ℂ] cohomology T.X₂ n :=
    { toFun := (Ext.mk₀ T.f).postcompOfLinear Γ(X,⊤) (O X) (add_zero n)
      map_add' := (Ext.mk₀ T.f).postcompOfLinear Γ(X,⊤) (O X) (add_zero n) |>.map_add
      map_smul' := fun r x => ((Ext.mk₀ T.f).postcompOfLinear Γ(X,⊤) (O X) (add_zero n)).map_smul (baseScalars p r) x }
  let g : cohomology T.X₂ n →ₗ[ℂ] cohomology T.X₃ n :=
    { toFun := (Ext.mk₀ T.g).postcompOfLinear Γ(X,⊤) (O X) (add_zero n)
      map_add' := (Ext.mk₀ T.g).postcompOfLinear Γ(X,⊤) (O X) (add_zero n) |>.map_add
      map_smul' := fun r x => ((Ext.mk₀ T.g).postcompOfLinear Γ(X,⊤) (O X) (add_zero n)).map_smul (baseScalars p r) x }
  apply finrank_middle_le_of_exact f g
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₂ (O X) hT x
  · rintro ⟨y,rfl⟩
    change (y.comp (Ext.mk₀ T.f) (add_zero n)).comp (Ext.mk₀ T.g) (add_zero n) = 0
    rw [Ext.comp_assoc,Ext.mk₀_comp_mk₀,T.zero,Ext.mk₀_zero,Ext.comp_zero] <;> omega
theorem Surface.power_H1_linear_bound (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ B G : ℕ, ∀ n : ℕ, cohomologyDimension S.structureMap (L.pow n).sheaf 1 ≤ B+G*n := by
  classical
  obtain ⟨d,hd,-,N,s,hs,v,hne,hi,hC⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let I := sectionIdeal k s hs v
  let C : IntegralCurve S := ⟨I.subscheme,I.subschemeι,inferInstance,inferInstance,hC⟩
  let G := cohomologyDimension (C.embedding ≫ S.structureMap) (O C.scheme) 1
  let f (n : ℕ) := cohomologyDimension S.structureMap (L.pow n).sheaf 1
  have hstep (n : ℕ) : f (n+d) ≤ f n+G := by
    let M := L.pow n
    let P := L.pow d
    let Q := (P.tensor M).pullback C.embedding
    let φ : M.sheaf ⟶ (P.tensor M).sheaf :=
      sectionMultiply P M (sectionCombination k s v)
    let : Mono φ := sectionMultiply_mono P M (sectionCombination k s v) hne
    obtain ⟨hz,hseq⟩ := CartierSequence.exact S.structureMap M (P.tensor M) φ I (by
      intro x
      obtain ⟨U,hx,⟨e⟩,⟨g⟩⟩ := common_affine_frames P M x
      refine ⟨U,hx,g,tensorFrame P M U.1 e g,?_⟩
      exact (sectionIdeal_on_any_frame k s hs v U e).trans
        (tensor_multiply_ideal P M (sectionCombination k s v) U e g).symm)
    have H := cohomologyDimension_middle_bound S.structureMap hseq 1
      (S.cohomology_finite L hL M 1) (S.cohomology_finite L hL (P.tensor M) 1)
      (C.pushforward_cohomology_finite S L hL Q 1)
    rw [cohomologyDimension_pushforward] at H
    have hdeg : 0 ≤ curveDegree S (P.tensor M) C := by
      rw [curveDegree_tensor S L hL,curveDegree_pow S L hL,curveDegree_pow S L hL]
      have hp := (C.ample_degree_positive S L hL).le
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (mul_nonneg (Nat.cast_nonneg _) hp)
    have hg := C.H1_le S L hL Q hdeg
    have he := cohomologyDimension_iso S.structureMap (linePowerAdd L d n) 1
    change f (d+n) = cohomologyDimension S.structureMap (P.tensor M).sheaf 1 at he
    rw [Nat.add_comm d n] at he
    rw [he]
    exact H.trans (Nat.add_le_add_left hg _)
  let B := ∑ j ∈ Finset.range d, f j
  refine ⟨B,G,?_⟩
  intro n
  change f n ≤ B+G*n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · have H : f n ≤ B := Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_range.mpr hn)
      exact H.trans (Nat.le_add_right _ _)
    · have hdn : d ≤ n := by omega
      have H := hstep (n-d)
      rw [Nat.sub_add_cancel hdn] at H
      have HH := ih (n-d) (by omega)
      have hm : G*(n-d)+G ≤ G*n := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
theorem Surface.power_H0_quadratic_upper (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ B G : ℕ, ∀ n : ℕ,
      2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) ≤
      (n : ℤ)*((n : ℤ)-1)*selfIntersection S L +
      2*(n : ℤ)*(eulerCharacteristic S.structureMap 2 L.sheaf -
        eulerCharacteristic S.structureMap 2 (O S.scheme)) +
      2*eulerCharacteristic S.structureMap 2 (O S.scheme) + 2*B+2*G*n := by
  obtain ⟨B,G,hG⟩ := S.power_H1_linear_bound L hL
  refine ⟨B,G,fun n => ?_⟩
  have he := S.power_euler_quadratic L hL n
  rw [surface_euler_expansion] at he
  have h := hG n
  have hb : (cohomologyDimension S.structureMap (L.pow n).sheaf 1 : ℤ) ≤ B+(G:ℤ)*n := by exact_mod_cast h
  have hn : (0:ℤ) ≤ cohomologyDimension S.structureMap (L.pow n).sheaf 2 := Nat.cast_nonneg _
  nlinarith
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 325: OAI.AlgebraicGeometry.Seshadri.Interpolation.PolynomialBounds
section
namespace MaximalSeshadri.NefNumerics
lemma quadratic_nonpos_leading (a b c : ℤ)
    (h : ∀ n : ℕ, a*(n:ℤ)^2+b*n+c ≤ 0) : a ≤ 0 := by
  by_contra hn
  have ha : 1 ≤ a := by omega
  let n := (2*|b|+2*|c|+3).toNat
  have he : (n:ℤ) = 2*|b|+2*|c|+3 := Int.toNat_of_nonneg (by positivity)
  have hp : 0 ≤ (n:ℤ) := Nat.cast_nonneg n
  have hm := mul_le_mul_of_nonneg_right ha (sq_nonneg (n:ℤ))
  have hb := mul_le_mul_of_nonneg_right (neg_abs_le b) hp
  have hc := neg_abs_le c
  have H := h n
  have hab := abs_nonneg b
  have hac := abs_nonneg c
  nlinarith
lemma linear_nonpos_leading (a c : ℤ)
    (h : ∀ n : ℕ, a*(n:ℤ)+c ≤ 0) : a ≤ 0 := by
  by_contra hn
  have ha : 1 ≤ a := by omega
  let n := (|c|+1).toNat
  have he : (n:ℤ) = |c|+1 := Int.toNat_of_nonneg (by positivity)
  have hm := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n : (0:ℤ) ≤ n)
  have hc := neg_abs_le c
  have H := h n
  nlinarith [abs_nonneg c]
lemma quadratic_bounded (a b c lo hi : ℤ)
    (h : ∀ n : ℕ, lo ≤ a*(n:ℤ)^2+b*n+c ∧ a*(n:ℤ)^2+b*n+c ≤ hi) :
    a = 0 ∧ b = 0 ∧ lo ≤ c ∧ c ≤ hi := by
  have ha₁ := quadratic_nonpos_leading a b (c-hi) (fun n => by have := (h n).2; linarith)
  have ha₂ := quadratic_nonpos_leading (-a) (-b) (lo-c) (fun n => by have := (h n).1; nlinarith)
  have ha : a = 0 := by omega
  subst a
  simp only [zero_mul,zero_add] at h
  have hb₁ := linear_nonpos_leading b (c-hi) (fun n => by have := (h n).2; omega)
  have hb₂ := linear_nonpos_leading (-b) (lo-c) (fun n => by have := (h n).1; nlinarith)
  have hb : b = 0 := by omega
  subst b
  simpa using h 0
lemma quadratic_growth_compare (f g : ℕ → ℕ) (a d b c e z : ℤ)
    (hf : ∀ n : ℕ, a*(n:ℤ)^2+b*n+c ≤ 2*(f n:ℤ))
    (hg : ∀ n, 2*(g n:ℤ) ≤ d*(n:ℤ)^2+e*n+z)
    (hfg : ∀ n, f n ≤ g n) : a ≤ d := by
  have H := quadratic_nonpos_leading (a-d) (b-e) (c-z) (fun n => by
    have h₁ := hf n
    have h₂ := hg n
    have h₃ : (f n:ℤ) ≤ g n := by exact_mod_cast hfg n
    nlinarith only [h₁,h₂,h₃])
  omega
end MaximalSeshadri.NefNumerics
end
end
section -- MOD 326: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupIntersectionGrowth
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.NefNumerics
lemma Surface.power_H0_bounds (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ b c e z : ℤ, ∀ n : ℕ,
      selfIntersection S L*(n:ℤ)^2+b*n+c ≤ 2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) ∧
      2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) ≤ selfIntersection S L*(n:ℤ)^2+e*n+z := by
  obtain ⟨B,hB⟩ := S.power_H0_quadratic_lower L hL
  obtain ⟨C,G,hC⟩ := S.power_H0_quadratic_upper L hL
  let d := eulerCharacteristic S.structureMap 2 L.sheaf-eulerCharacteristic S.structureMap 2 (O S.scheme)
  let q := selfIntersection S L
  refine ⟨-q+2*d,2*eulerCharacteristic S.structureMap 2 (O S.scheme)-2*B,
    -q+2*d+2*G,2*eulerCharacteristic S.structureMap 2 (O S.scheme)+2*C,fun n => ⟨?_,?_⟩⟩
  · have H := hB n
    dsimp [q,d]
    nlinarith only [H]
  · have H := hC n
    dsimp [q,d]
    nlinarith only [H]
lemma Surface.square_squeeze_of_sections (S T : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple)
    (D : LineBundle T.scheme) (hD : D.IsAmple) (k r : ℕ)
    (hb : ∀ n : ℕ,
      cohomologyDimension T.structureMap (D.pow n).sheaf 0 ≤ cohomologyDimension S.structureMap (L.pow (k*n)).sheaf 0 ∧
      2*cohomologyDimension S.structureMap (L.pow (k*n)).sheaf 0 ≤
        2*cohomologyDimension T.structureMap (D.pow n).sheaf 0 + r*n*(n+1)) :
    (k:ℤ)^2*selfIntersection S L-r ≤ selfIntersection T D ∧
    selfIntersection T D ≤ (k:ℤ)^2*selfIntersection S L := by
  obtain ⟨b,c,e,z,hS⟩ := S.power_H0_bounds L hL
  obtain ⟨b',c',e',z',hT⟩ := T.power_H0_bounds D hD
  have h₁ := quadratic_nonpos_leading (selfIntersection T D-(k:ℤ)^2*selfIntersection S L)
    (b'-(k:ℤ)*e) (c'-z) (fun n => by
      have H := (hT n).1
      have G := (hS (k*n)).2
      have F : (cohomologyDimension T.structureMap (D.pow n).sheaf 0 : ℤ) ≤
        cohomologyDimension S.structureMap (L.pow (k*n)).sheaf 0 := by exact_mod_cast (hb n).1
      push_cast at G
      nlinarith only [H,G,F])
  have h₂ := quadratic_nonpos_leading ((k:ℤ)^2*selfIntersection S L-(r:ℤ)-selfIntersection T D)
    ((k:ℤ)*b-r-e') (c-z') (fun n => by
      have H := (hT n).2
      have G := (hS (k*n)).1
      have F : 2*(cohomologyDimension S.structureMap (L.pow (k*n)).sheaf 0 : ℤ) ≤
        2*(cohomologyDimension T.structureMap (D.pow n).sheaf 0 : ℤ)+(r:ℤ)*n*(n+1) := by exact_mod_cast (hb n).2
      push_cast at G
      nlinarith only [H,G,F])
  omega
theorem Surface.ample_exceptional_square_squeeze (S T : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple)
    {r : ℕ} (p : Configuration S r) (f : T.scheme ⟶ S.scheme)
    (hf : f ≫ S.structureMap = T.structureMap)
    (hbl : IsBlowup (centreIdeal S r p) f)
    (J : LineBundle T.scheme) (ι : J.sheaf ⟶ O T.scheme)
    (hJ : PresentsPullbackIdeal (centreIdeal S r p) f J ι)
    (k : ℕ) (hD : (((L.pullback f).pow k).tensor J).IsAmple) :
    (k:ℤ)^2*selfIntersection S L-r ≤ selfIntersection T (((L.pullback f).pow k).tensor J) ∧
    selfIntersection T (((L.pullback f).pow k).tensor J) ≤ (k:ℤ)^2*selfIntersection S L := by
  let D := ((L.pullback f).pow k).tensor J
  refine S.square_squeeze_of_sections T L hL D hD k r ?_
  intro n
  have H := S.exceptional_twist_sections_bounds T L hL D hD p f hf hbl J ι hJ (L.pow (k*n)) n
  let e : (D.pow n).sheaf ≅ ((J.pow n).tensor ((L.pow (k*n)).pullback f)).sheaf :=
    lineTwistPower (L.pullback f) J k n ≪≫
    moduleTensorIso (PullbackTensor.powIso f L (k*n)).symm (Iso.refl _) ≪≫
    moduleTensorComm ((L.pow (k*n)).pullback f).sheaf (J.pow n).sheaf
  have he := cohomologyDimension_iso T.structureMap e 0
  change cohomologyDimension T.structureMap (D.pow n).sheaf 0 = _ at he
  rwa [he]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 327: OAI.AlgebraicGeometry.Seshadri.Blowup.EventualExceptionalAmple
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.SectionOpens MaximalSeshadri.Projective
variable {X : Scheme.{0}}
theorem LineBundle.eventual_twist_affine_cover [IsIntegral X] [CompactSpace X]
    (P J : LineBundle X) {κ : Type} (t : κ → (O X ⟶ P.sheaf))
    (ht : (⨆ i,isoOpen (t i)) = ⊤)
    (hlocal : ∀ i, ∃ (α : Type)
      (w : α → (O (isoOpen (t i)).toScheme ⟶ J.sheaf.restrict (isoOpen (t i)).ι)),
        (⨆ a,isoOpen (w a)) = ⊤ ∧ ∀ a, IsAffineOpen (isoOpen (w a))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (σ : Type) (_ : Fintype σ)
      (s : σ → (O X ⟶ ((P.pow (n+1)).tensor J).sheaf)),
        (⨆ a,isoOpen (s a)) = ⊤ ∧
        (∀ a, IsAffineOpen (isoOpen (s a))) ∧
        (∀ a, (isoOpen (s a) : Set X).Nonempty) := by
  classical
  choose α w hw hwa using hlocal
  have hex (x : X) : ∃ i, x ∈ isoOpen (t i) := by
    apply Opens.mem_iSup.mp
    rw [ht]; trivial
  choose i hi using hex
  have hex' (x : X) : ∃ a, (⟨x,hi x⟩ : (isoOpen (t (i x))).toScheme) ∈
      isoOpen (w (i x) a) := by
    apply Opens.mem_iSup.mp
    exact (hw (i x)).ge trivial
  choose a ha using hex'
  let V (x : X) : X.Opens := (isoOpen (t (i x))).ι ''ᵁ isoOpen (w (i x) (a x))
  have hxV (x : X) : x ∈ V x := ⟨⟨x,hi x⟩,ha x,rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hxV x⟩)
  choose N hN using fun x : F => P.mixed_section_open_extension J (t (i x.val))
    ⟨x.val,hi x.val⟩ (w (i x.val) (a x.val))
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  choose s hs using fun x : F => hN x n ((Finset.le_sup (Finset.mem_univ x)).trans hn)
  refine ⟨F,inferInstance,s,?_,?_,?_⟩
  · apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF (show x ∈ Set.univ from trivial))
    obtain ⟨hyF,hxy⟩ := Set.mem_iUnion.mp hy
    apply Opens.mem_iSup.mpr
    refine ⟨⟨y,hyF⟩,?_⟩
    rw [show isoOpen (s ⟨y,hyF⟩) = V y from hs ⟨y,hyF⟩]
    exact hxy
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact (hwa (i x.val) (a x.val)).image_of_isOpenImmersion _
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact ⟨x.val,hxV x.val⟩
variable {B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
theorem IsBlowup.eventual_ample_exceptional_twist [IsIntegral B] [CompactSpace B]
    [CompactSpace X] (hπ : IsBlowup I π) (L : LineBundle X) (hL : L.IsAmple)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n : ℕ, N ≤ n →
      ((((L.pow a).pullback π).pow (n+1)).tensor J).IsAmple := by
  classical
  obtain ⟨a,ha,l,s,hs,hsa,-⟩ := L.ample_common_degree_cover hL
  let P := (L.pow a).pullback π
  let t (i : Fin l) : O B ⟶ P.sheaf := pullbackSection π (s i)
  have ht i : isoOpen (t i) = π ⁻¹ᵁ isoOpen (s i) := pullback_isoOpen_eq (L.pow a) (s i) π
  have hc : (⨆ i,isoOpen (t i)) = ⊤ := pullback_sections_cover s hs π
  have hloc (i : Fin l) : ∃ (α : Type)
      (w : α → (O (isoOpen (t i)).toScheme ⟶ J.sheaf.restrict (isoOpen (t i)).ι)),
        (⨆ a,isoOpen (w a)) = ⊤ ∧ ∀ a, IsAffineOpen (isoOpen (w a)) := by
    rw [ht]
    let U : X.affineOpens := ⟨isoOpen (s i),hsa i⟩
    let : IsAffine U.1.toScheme := U.2
    exact (hπ.morphismRestrict U.1).affine_section_cover (J.restrict (π ⁻¹ᵁ U.1).ι)
      (InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι)
      (presents_morphismRestrict J ι hJ U)
  obtain ⟨N,hN⟩ := P.eventual_twist_affine_cover J t hc hloc
  refine ⟨a,N,ha,fun n hn => ?_⟩
  obtain ⟨σ,hσ,q,hq,hqa,-⟩ := hN n hn
  exact ((P.pow (n+1)).tensor J).ample_of_affine_section_cover q hq hqa
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 328: OAI.AlgebraicGeometry.Seshadri.Intersection.IntersectionBilinear
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
lemma mixedEuler_ample_twist_left (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (M N : LineBundle S.scheme) (d : ℕ) :
    mixedEuler S ((A.pow d).tensor M) N =
      (d : ℤ)*mixedEuler S A N + mixedEuler S M N := by
  have h₁ := S.twist_euler A hA (M.tensor N) d
  have h₂ := S.twist_euler A hA M d
  rw [mixedEuler_tensor_right S A hA] at h₁
  have he := eulerCharacteristic_iso S.structureMap
    (lineTensorAssoc (A.pow d) M N) 2
  change eulerCharacteristic S.structureMap 2 (((A.pow d).tensor M).tensor N).sheaf =
    eulerCharacteristic S.structureMap 2 ((A.pow d).tensor (M.tensor N)).sheaf at he
  unfold mixedEuler
  rw [he,h₁,h₂]
  unfold mixedEuler
  ring
lemma mixedEuler_tensor_right_general (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (M N P : LineBundle S.scheme) :
    mixedEuler S M (N.tensor P) = mixedEuler S M N + mixedEuler S M P := by
  obtain ⟨d,hd,hB⟩ := A.exists_ample_twist M hA
  have H := mixedEuler_tensor_right S ((A.pow d).tensor M) hB N P
  rw [mixedEuler_ample_twist_left S A hA,mixedEuler_ample_twist_left S A hA,
    mixedEuler_ample_twist_left S A hA,mixedEuler_tensor_right S A hA] at H
  linarith
lemma mixedEuler_pow_right_general (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (M N : LineBundle S.scheme) (n : ℕ) :
    mixedEuler S M (N.pow n) = (n : ℤ)*mixedEuler S M N := by
  obtain ⟨d,hd,hB⟩ := A.exists_ample_twist M hA
  have H := mixedEuler_pow_right S ((A.pow d).tensor M) hB N n
  rw [mixedEuler_ample_twist_left S A hA,mixedEuler_ample_twist_left S A hA,
    mixedEuler_pow_right S A hA] at H
  nlinarith only [H]
lemma mixedEuler_tensor_left_general (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (M N P : LineBundle S.scheme) :
    mixedEuler S (M.tensor N) P = mixedEuler S M P + mixedEuler S N P := by
  rw [mixedEuler_comm,mixedEuler_tensor_right_general S A hA,
    mixedEuler_comm S P M,mixedEuler_comm S P N]
lemma mixedEuler_pow_left_general (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (M N : LineBundle S.scheme) (n : ℕ) :
    mixedEuler S (M.pow n) N = (n : ℤ)*mixedEuler S M N := by
  rw [mixedEuler_comm,mixedEuler_pow_right_general S A hA,mixedEuler_comm S N M]
lemma Surface.selfIntersection_tensor_general (S : Surface) (A : LineBundle S.scheme)
    (hA : A.IsAmple) (M N : LineBundle S.scheme) :
    selfIntersection S (M.tensor N) = selfIntersection S M +
      2*mixedEuler S M N+selfIntersection S N := by
  rw [← mixedEuler_self,mixedEuler_tensor_left_general S A hA,
    mixedEuler_tensor_right_general S A hA,mixedEuler_tensor_right_general S A hA,
    mixedEuler_self,mixedEuler_self,mixedEuler_comm S N M]
  ring
lemma Surface.selfIntersection_twist_general (S : Surface) (A : LineBundle S.scheme)
    (hA : A.IsAmple) (M N : LineBundle S.scheme) (a b : ℕ) :
    selfIntersection S ((M.pow a).tensor (N.pow b)) =
      (a : ℤ)^2*selfIntersection S M + 2*(a : ℤ)*(b : ℤ)*mixedEuler S M N +
        (b : ℤ)^2*selfIntersection S N := by
  rw [S.selfIntersection_tensor_general A hA,S.selfIntersection_pow A hA,
    S.selfIntersection_pow A hA,mixedEuler_pow_left_general S A hA,
    mixedEuler_pow_right_general S A hA]
  ring
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 329: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupIntersection
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.NefNumerics
lemma LineBundle.ample_of_iso {X : Scheme.{0}} (L M : LineBundle X)
    (e : L.sheaf ≅ M.sheaf) (hL : L.IsAmple) : M.IsAmple := by
  intro x V hx
  obtain ⟨n,hn,s,hs,hsub,ha⟩ := hL x V hx
  let c := (modulePowFunctor n).mapIso e
  have he : sectionOpen X (s ≫ c.hom) = sectionOpen X s :=
    SectionOpens.isoOpen_postcomp _ _
  exact ⟨n,hn,s ≫ c.hom,he ▸ hs,he ▸ hsub,he ▸ ha⟩
lemma IsBlowup.eventual_ample_power_twist {X Y : Scheme.{0}} [IsIntegral Y]
    [CompactSpace Y] [CompactSpace X] {I : X.IdealSheafData} {f : Y ⟶ X}
    (hb : IsBlowup I f) (L : LineBundle X) (hL : L.IsAmple)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n : ℕ, N ≤ n →
      (((L.pullback f).pow (a*(n+1))).tensor J).IsAmple := by
  obtain ⟨a,N,ha,h⟩ := hb.eventual_ample_exceptional_twist L hL J ι hJ
  refine ⟨a,N,ha,fun n hn => ?_⟩
  apply LineBundle.ample_of_iso _ _ _ (h n hn)
  exact moduleTensorIso ((modulePowFunctor (n+1)).mapIso (PullbackTensor.powIso f L a) ≪≫
    linePowerMul (L.pullback f) a (n+1)) (Iso.refl _)
theorem Surface.blowup_intersections (S T : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple)
    {r : ℕ} (p : Configuration S r) (f : T.scheme ⟶ S.scheme)
    (hf : f ≫ S.structureMap = T.structureMap)
    (hbl : IsBlowup (centreIdeal S r p) f)
    (J : LineBundle T.scheme) (ι : J.sheaf ⟶ O T.scheme)
    (hJ : PresentsPullbackIdeal (centreIdeal S r p) f J ι) :
    selfIntersection T (L.pullback f) = selfIntersection S L ∧
    mixedEuler T (L.pullback f) J = 0 ∧
    -(r:ℤ) ≤ selfIntersection T J ∧ selfIntersection T J ≤ 0 := by
  obtain ⟨a,N,ha,hA⟩ := hbl.eventual_ample_power_twist L hL J ι hJ
  let P := L.pullback f
  let A := (P.pow (a*(N+1))).tensor J
  have hAA : A.IsAmple := hA N le_rfl
  let q := selfIntersection T P-selfIntersection S L
  let b := mixedEuler T P J
  let c := selfIntersection T J
  have H (n : ℕ) : -(r:ℤ) ≤ (a:ℤ)^2*q*(n:ℤ)^2+
      (2*(a:ℤ)^2*(N+1)*q+2*a*b)*n+
      ((a:ℤ)^2*(N+1)^2*q+2*a*(N+1)*b+c) ∧
      (a:ℤ)^2*q*(n:ℤ)^2+(2*(a:ℤ)^2*(N+1)*q+2*a*b)*n+
      ((a:ℤ)^2*(N+1)^2*q+2*a*(N+1)*b+c) ≤ 0 := by
    have hh := S.ample_exceptional_square_squeeze T L hL p f hf hbl J ι hJ
      (a*((n+N)+1)) (hA (n+N) (by omega))
    rw [T.selfIntersection_tensor_general A hAA,T.selfIntersection_pow A hAA,
      mixedEuler_pow_left_general T A hAA] at hh
    dsimp [q,b,c,P]
    push_cast at hh
    constructor <;> nlinarith only [hh.1,hh.2]
  obtain ⟨hq,hb,hlo,hhi⟩ := quadratic_bounded _ _ _ (-(r:ℤ)) 0 H
  have haZ : (a:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hq0 : q = 0 := (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ haZ)
  have hb0 : b = 0 := by
    rw [hq0,mul_zero,zero_add] at hb
    exact (mul_eq_zero.mp hb).resolve_left (mul_ne_zero (by norm_num) haZ)
  dsimp [q] at hq0
  refine ⟨sub_eq_zero.mp hq0,hb0,?_,?_⟩
  · simpa only [show q=0 from sub_eq_zero.mpr (sub_eq_zero.mp hq0),hb0,mul_zero,zero_add] using hlo
  · simpa only [show q=0 from sub_eq_zero.mpr (sub_eq_zero.mp hq0),hb0,mul_zero,zero_add] using hhi
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 330: OAI.AlgebraicGeometry.Seshadri.Blowup.NefPerturbation
section
namespace MaximalSeshadri.NefNumerics
noncomputable section
lemma negative_boundary_perturbation (H c u v z α : ℤ) (r : ℕ) (w : ℝ)
    (_hH : 0 < H) (_hr : 0 < r) (hw : 0 < w) (hvol : (H:ℝ) = r*w^2)
    (hc : -(r:ℤ) ≤ c) (hneg : (u:ℝ)+w*v < 0)
    (hpos : 0 < (α:ℝ)*H+w*c) :
    ∃ k m b : ℕ, 0 < k ∧ 0 < m ∧ 0 < b ∧ (k:ℝ)*w < m ∧
      0 < (k:ℤ)^2*H+(m:ℤ)^2*c-2*b*((k:ℤ)*u+(m:ℤ)*v)+(b:ℤ)^2*z ∧
      0 ≤ (α:ℤ)*k*H+m*c-b*(α*u+v) := by
  let A : ℝ := -((u:ℝ)+w*v)
  let B : ℝ := (α:ℝ)*H+w*c
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := hpos
  let d := min (A/(|(z:ℝ)|+1)) (B/(|(α:ℝ)*u+v|+1)) / 2
  have hz : (0:ℝ) < |(z:ℝ)|+1 := by positivity
  have hy : (0:ℝ) < |(α:ℝ)*u+v|+1 := by positivity
  have hd : 0 < d := div_pos (lt_min (div_pos hA hz) (div_pos hB hy)) (by norm_num)
  have hd₁ : d < A/(|(z:ℝ)|+1) := by
    have hh := min_le_left (A/(|(z:ℝ)|+1)) (B/(|(α:ℝ)*u+v|+1))
    dsimp [d] at *
    linarith
  have hd₂ : d < B/(|(α:ℝ)*u+v|+1) := by
    have hh := min_le_right (A/(|(z:ℝ)|+1)) (B/(|(α:ℝ)*u+v|+1))
    dsimp [d] at *
    linarith
  have hdA : d*(|(z:ℝ)|+1) < A := (lt_div_iff₀ hz).mp hd₁
  have hdB : d*(|(α:ℝ)*u+v|+1) < B := (lt_div_iff₀ hy).mp hd₂
  let F : ℝ × ℝ → ℝ := fun p => H+c*p.1^2-2*p.2*(u+p.1*v)+p.2^2*z
  let G : ℝ × ℝ → ℝ := fun p => (α:ℝ)*H+p.1*c-p.2*(α*u+v)
  have hbase : 0 ≤ (H:ℝ)+c*w^2 := by
    have hcR : -(r:ℝ) ≤ c := by exact_mod_cast hc
    have hh := mul_le_mul_of_nonneg_right hcR (sq_nonneg w)
    nlinarith only [hh,hvol]
  have hf : 0 < F (w,d) := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le (z:ℝ)) hd.le
    have hlin : 0 < 2*A+d*z := by nlinarith only [hh,hdA,hA,hd]
    have hp := mul_pos hd hlin
    dsimp [F,A] at *
    nlinarith only [hbase,hp]
  have hg : 0 < G (w,d) := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self ((α:ℝ)*u+v)) hd.le
    dsimp [G,B] at *
    nlinarith only [hh,hdB,hd]
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have he : ∀ᶠ p in nhds (w,d), 0 < F p ∧ 0 < G p :=
    (hF.continuousAt.eventually (Ioi_mem_nhds hf)).and
      (hG.continuousAt.eventually (Ioi_mem_nhds hg))
  obtain ⟨ε,hε,heε⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨s,hws,hs⟩ := exists_rat_btwn (show w < w+ε/2 by linarith)
  obtain ⟨t,hdt,ht⟩ := exists_rat_btwn (show d < d+ε/2 by linarith)
  have hst : dist ((s:ℝ),(t:ℝ)) (w,d) < ε := by
    rw [Prod.dist_eq, max_lt_iff,Real.dist_eq,Real.dist_eq,
      abs_of_pos (sub_pos.mpr hws),abs_of_pos (sub_pos.mpr hdt)]
    constructor <;> linarith
  obtain ⟨hFs,hGs⟩ := heε hst
  have hs0 : 0 < s := by exact_mod_cast (hw.trans hws)
  have ht0 : 0 < t := by exact_mod_cast (hd.trans hdt)
  let k := s.den*t.den
  let m := s.num.toNat*t.den
  let b := t.num.toNat*s.den
  have hk : 0 < k := Nat.mul_pos s.den_pos t.den_pos
  have hm : 0 < m := Nat.mul_pos (by have := Rat.num_pos.mpr hs0; omega) t.den_pos
  have hb : 0 < b := Nat.mul_pos (by have := Rat.num_pos.mpr ht0; omega) s.den_pos
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have em : (m:ℝ) = (k:ℝ)*(s:ℝ) := by
    dsimp [m,k]
    rw [Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_pos.mpr hs0).le,Rat.cast_def]
    have hz : (s.den:ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    field_simp
  have eb : (b:ℝ) = (k:ℝ)*(t:ℝ) := by
    dsimp [b,k]
    rw [Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_pos.mpr ht0).le,Rat.cast_def]
    have hz : (t.den:ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
    field_simp
  refine ⟨k,m,b,hk,hm,hb,?_,?_,?_⟩
  · rw [em]; exact mul_lt_mul_of_pos_left hws hkR
  · have hh := mul_pos (sq_pos_of_pos hkR) hFs
    have hh' : 0 < (k:ℝ)^2*H+(m:ℝ)^2*c-2*b*((k:ℝ)*u+(m:ℝ)*v)+(b:ℝ)^2*z := by
      rw [em,eb]
      dsimp [F] at hh
      nlinarith only [hh]
    exact_mod_cast hh'
  · have hh := mul_pos hkR hGs
    have hh' : 0 ≤ (α:ℝ)*k*H+m*c-b*(α*u+v) := by
      rw [em,eb]
      dsimp [G] at hh
      nlinarith only [hh]
    exact_mod_cast hh'
end
end MaximalSeshadri.NefNumerics
end
end
section -- MOD 331: OAI.AlgebraicGeometry.Seshadri.Geometry.AmplePowers
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
variable {X : Scheme.{0}}
theorem LineBundle.IsAmple.pow {L : LineBundle X} (hL : L.IsAmple) (d : ℕ) (hd : 0 < d) :
    (L.pow d).IsAmple := by
  intro x V hx
  obtain ⟨n,hn,s,hs,hsub,ha⟩ := hL x V hx
  let e : ((L.pow n).pow d).sheaf ≅ ((L.pow d).pow n).sheaf :=
    linePowerMul L n d ≪≫ eqToIso (congrArg (fun j => (L.pow j).sheaf) (Nat.mul_comm n d)) ≪≫
      (linePowerMul L d n).symm
  let t := powerSection s d ≫ e.hom
  have ht : sectionOpen X t = sectionOpen X s := by
    change SectionOpens.isoOpen (powerSection s d ≫ e.hom) = _
    erw [SectionOpens.isoOpen_postcomp]
    exact (L.pow n).sectionOpen_power s hd
  refine ⟨n,hn,t,?_,?_,?_⟩ <;> (erw [ht]; assumption)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 332: OAI.AlgebraicGeometry.Seshadri.Cohomology.GeneralSurfaceH2
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem Surface.power_H2_linear_bound (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme)
    (hM : 0 ≤ mixedEuler S L M) :
    ∃ B C : ℕ, ∀ n : ℕ, cohomologyDimension S.structureMap (M.pow n).sheaf 2 ≤ B+C*n := by
  classical
  obtain ⟨d,hd,-,N,s,hs,v,hne,hi,hC⟩ := S.coprime_integral_section L hL 1 (by decide)
  let := hi
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
    (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hC⟩
  let P := L.pow d
  have hP : P.IsAmple := hL.pow d hd
  have hdegP : 0 ≤ curveDegree S P C := le_of_lt (C.ample_degree_positive S P hP)
  have hdegM : 0 ≤ curveDegree S M C := by
    have H := generated_curveDegree_eq_mixedEuler S L hL M d k s hs v hne hC
    change curveDegree S M C = (d : ℤ)*mixedEuler S L M at H
    rw [H]
    exact mul_nonneg (Nat.cast_nonneg _) hM
  obtain ⟨e,he,hA⟩ := P.exists_ample_twist M hP
  let A := (P.pow e).tensor M
  obtain ⟨B,hB⟩ := S.power_H2_bounded A hA
  let g := cohomologyDimension (C.embedding ≫ S.structureMap) (O C.scheme) 1
  refine ⟨B,e*g,fun n => ?_⟩
  let T (j : ℕ) := (P.pow j).tensor (M.pow n)
  let f (j : ℕ) := cohomologyDimension S.structureMap (T j).sheaf 2
  have hstep (j : ℕ) : f j ≤ g+f (j+1) := by
    have hdeg : 0 ≤ curveDegree S (P.tensor (T j)) C := by
      rw [curveDegree_tensor S L hL]
      change 0 ≤ curveDegree S P C + curveDegree S ((P.pow j).tensor (M.pow n)) C
      rw [curveDegree_tensor S L hL (P.pow j) (M.pow n) C,
        curveDegree_pow S L hL P C j,curveDegree_pow S L hL M C n]
      exact add_nonneg hdegP (add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) hdegP) (mul_nonneg (Nat.cast_nonneg _) hdegM))
    have H := generated_section_H2_untwist S L hL P (T j) k s hs v hne hC hdeg
    let e' : (P.tensor (T j)).sheaf ≅ (T (j+1)).sheaf :=
      (lineTensorAssoc P (P.pow j) (M.pow n)).symm
    have E := cohomologyDimension_iso S.structureMap e' 2
    rw [E] at H
    exact H
  have H (j : ℕ) : f 0 ≤ j*g+f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hstep j
      rw [Nat.succ_mul]
      omega
  have E := cohomologyDimension_iso S.structureMap (lineTwistPower P M e n) 2
  change cohomologyDimension S.structureMap (A.pow n).sheaf 2 = f (e*n) at E
  have hlast : f (e*n) ≤ B := E ▸ hB n
  have hzero : f 0 = cohomologyDimension S.structureMap (M.pow n).sheaf 2 :=
    cohomologyDimension_iso S.structureMap (moduleTensorUnit (M.pow n).sheaf) 2
  calc
    cohomologyDimension S.structureMap (M.pow n).sheaf 2 = f 0 := hzero.symm
    _ ≤ (e*n)*g+f (e*n) := H (e*n)
    _ ≤ (e*n)*g+B := Nat.add_le_add_left hlast _
    _ = B+(e*g)*n := by ring
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 333: OAI.AlgebraicGeometry.Seshadri.Intersection.PositiveSquareEffectivity
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem Surface.positive_square_eventually_effective (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme)
    (hq : 0 < selfIntersection S M) (hm : 0 ≤ mixedEuler S L M) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ s : O S.scheme ⟶ (M.pow n).sheaf, s ≠ 0 := by
  obtain ⟨B,C,hB⟩ := S.power_H2_linear_bound L hL M hm
  obtain ⟨N,hN,hpos⟩ := quadratic_lower_eventually_pos (selfIntersection S M)
    (eulerCharacteristic S.structureMap 2 M.sheaf -
      eulerCharacteristic S.structureMap 2 (O S.scheme) - C)
    (eulerCharacteristic S.structureMap 2 (O S.scheme)) hq B
  refine ⟨N,hN,fun n hn => ?_⟩
  have hd : 0 < cohomologyDimension S.structureMap (M.pow n).sheaf 0 := by
    have hp := hpos n hn
    have he := S.arbitrary_power_euler_quadratic L hL M n
    rw [surface_euler_expansion] at he
    have hb : (cohomologyDimension S.structureMap (M.pow n).sheaf 2 : ℤ) ≤
        B+(C:ℤ)*n := by exact_mod_cast hB n
    have hi : (0 : ℤ) ≤ cohomologyDimension S.structureMap (M.pow n).sheaf 1 := Nat.cast_nonneg _
    have H : (0 : ℤ) < 2*(cohomologyDimension S.structureMap (M.pow n).sheaf 0 : ℤ) := by
      nlinarith
    exact_mod_cast (by omega : (0 : ℤ) < cohomologyDimension S.structureMap (M.pow n).sheaf 0)
  let := Module.compHom (cohomology (M.pow n).sheaf 0) (baseScalars S.structureMap)
  let := S.H0_finite L hL (M.pow n)
  let : Nontrivial (cohomology (M.pow n).sheaf 0) := Module.finrank_pos_iff.mp hd
  obtain ⟨x,hx⟩ := exists_ne (0 : cohomology (M.pow n).sheaf 0)
  refine ⟨Ext.homEquiv₀ x,?_⟩
  intro hs
  apply hx
  have he := congrArg Ext.mk₀ hs
  exact (Ext.mk₀_homEquiv₀_apply x).symm.trans (he.trans (Ext.mk₀_zero _ _))
theorem Surface.positive_square_effective_divisible (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme)
    (hq : 0 < selfIntersection S M) (hm : 0 ≤ mixedEuler S L M)
    (q : ℕ) (hqpos : 0 < q) :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k → q ∣ k →
      ∃ s : O S.scheme ⟶ (M.pow (k/q)).sheaf, s ≠ 0 := by
  obtain ⟨N,hN,h⟩ := S.positive_square_eventually_effective L hL M hq hm
  refine ⟨q*N,Nat.mul_pos hqpos hN,fun k hk hdiv => h _ ?_⟩
  rw [Nat.le_div_iff_mul_le hqpos]
  simpa only [Nat.mul_comm] using hk
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 334: OAI.AlgebraicGeometry.Seshadri.Blowup.BoundaryNef
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.NefNumerics
theorem PointBlowup.boundaryNef_of_curve_bound (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} (hr : 0 < r) {p : Configuration S r}
    (B : PointBlowup S r p)
    (hC : ∀ C : IntegralCurve S,
      Real.sqrt ((selfIntersection S L:ℝ)/r)*(totalMultiplicity S r C p:ℝ) ≤
        (curveDegree S L C:ℝ)) : B.BoundaryNef L := by
  classical
  let T := B.surface
  let P := L.pullback B.projection
  let H := selfIntersection S L
  let w := Real.sqrt ((H:ℝ)/r)
  have hH : 0 < H := S.selfIntersection_pos L hL
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hHR hrR)
  have hvol : (H:ℝ) = (r:ℝ)*w^2 := by
    have hh : w^2 = (H:ℝ)/r := Real.sq_sqrt (div_nonneg hHR.le hrR.le)
    have he := (eq_div_iff (ne_of_gt hrR)).mp hh
    nlinarith only [he]
  obtain ⟨J,ι,hJ⟩ := B.isBlowup.1
  obtain ⟨hPP,hPJ,hc,hc0⟩ := S.blowup_intersections T L hL p B.projection
    B.overComplex B.isBlowup J ι hJ
  let c := selfIntersection T J
  obtain ⟨a,N,ha,hA'⟩ := B.isBlowup.eventual_ample_power_twist L hL J ι hJ
  obtain ⟨t,ht⟩ := exists_nat_gt (-(w*(c:ℝ))/(H:ℝ))
  let α := a*(max N t+1)
  let A := (P.pow α).tensor J
  have hA : A.IsAmple := hA' (max N t) (le_max_left _ _)
  have hα : t ≤ α := by dsimp [α]; nlinarith [le_max_right N t]
  have hpos : 0 < (α:ℝ)*H+w*c := by
    have ht' := (div_lt_iff₀ hHR).mp ht
    have hαR : (t:ℝ) ≤ α := by exact_mod_cast hα
    nlinarith only [ht',mul_le_mul_of_nonneg_right hαR hHR.le]
  intro C
  change 0 ≤ (curveDegree T P C:ℝ)+w*∑ i,(curveDegree T (B.exceptionalIdeal i) C:ℝ)
  rw [← Int.cast_sum,← B.total_ideal_degree S A hA J ι hJ C]
  by_contra hnot
  have hneg : (curveDegree T P C:ℝ)+w*curveDegree T J C < 0 := lt_of_not_ge hnot
  let u := curveDegree T P C
  let v := curveDegree T J C
  obtain ⟨I,τ,hI⟩ := C.invertible_ideal T
  have hPI : mixedEuler T P I = -u := C.ideal_mixed_degree T A hA I τ hI P
  have hJI : mixedEuler T J I = -v := C.ideal_mixed_degree T A hA I τ hI J
  obtain ⟨k,m,b,hk,hm,hb,hmk,hq,hample⟩ := negative_boundary_perturbation
    H c u v (selfIntersection T I) (α:ℤ) r w hH hr hw hvol hc hneg hpos
  let D := (P.pow k).tensor (J.pow m)
  let M := (D.pow 1).tensor (I.pow b)
  have hJP : mixedEuler T J P = 0 := by rw [mixedEuler_comm]; exact hPJ
  have hAP : mixedEuler T A P = (α:ℤ)*H := by
    change mixedEuler T ((P.pow α).tensor J) P = _
    rw [mixedEuler_tensor_left_general T A hA,mixedEuler_pow_left_general T A hA,
      mixedEuler_self,hPP,hJP]
    ring
  have hAJ : mixedEuler T A J = c := by
    change mixedEuler T ((P.pow α).tensor J) J = _
    rw [mixedEuler_tensor_left_general T A hA,mixedEuler_pow_left_general T A hA,
      hPJ,mixedEuler_self]
    ring
  have hAI : mixedEuler T A I = -((α:ℤ)*u+v) := by
    change mixedEuler T ((P.pow α).tensor J) I = _
    rw [mixedEuler_tensor_left_general T A hA,mixedEuler_pow_left_general T A hA,hPI,hJI]
    ring
  have hAD : mixedEuler T A D = (α:ℤ)*k*H+m*c := by
    change mixedEuler T A ((P.pow k).tensor (J.pow m)) = _
    rw [mixedEuler_tensor_right_general T A hA,mixedEuler_pow_right_general T A hA,
      mixedEuler_pow_right_general T A hA,hAP,hAJ]
    ring
  have hDI : mixedEuler T D I = -((k:ℤ)*u+(m:ℤ)*v) := by
    change mixedEuler T ((P.pow k).tensor (J.pow m)) I = _
    rw [mixedEuler_tensor_left_general T A hA,mixedEuler_pow_left_general T A hA,
      mixedEuler_pow_left_general T A hA,hPI,hJI]
    ring
  have hDD : selfIntersection T D = (k:ℤ)^2*H+(m:ℤ)^2*c := by
    change selfIntersection T ((P.pow k).tensor (J.pow m)) = _
    rw [T.selfIntersection_twist_general A hA,hPP,hPJ]
    ring
  have hMM : 0 < selfIntersection T M := by
    change 0 < selfIntersection T ((D.pow 1).tensor (I.pow b))
    rw [T.selfIntersection_twist_general A hA,hDD,hDI]
    convert hq using 1
    push_cast
    ring
  have hAM : 0 ≤ mixedEuler T A M := by
    change 0 ≤ mixedEuler T A ((D.pow 1).tensor (I.pow b))
    rw [mixedEuler_tensor_right_general T A hA,mixedEuler_pow_right_general T A hA,
      mixedEuler_pow_right_general T A hA,hAD,hAI]
    convert hample using 1
    push_cast
    ring
  obtain ⟨n,hn,hs⟩ := T.positive_square_eventually_effective A hA M hMM hAM
  obtain ⟨s,hs0⟩ := hs n le_rfl
  have hbound := @PointBlowup.effective_twist_bound S L hL r p B J ι hJ w hw.le hC
    I τ hI.1 k m b n hn s hs0
  have hlt := mul_lt_mul_of_pos_left hmk (mul_pos hw hrR)
  have hv := congrArg (fun z : ℝ => (k:ℝ)*z) hvol
  push_cast at hbound
  nlinarith only [hbound,hlt,hv]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 335: OAI.AlgebraicGeometry.Seshadri.Cohomology.CycleStructures
section
namespace MaximalSeshadri.PlaneCech
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
public instance cyclesAddCommGroup (A B C : Submodule K M) : AddCommGroup (cycles A B C) :=
  Submodule.addCommGroup _
public instance cyclesModule (A B C : Submodule K M) : Module K (cycles A B C) :=
  Submodule.module _
public instance cyclesHasQuotient (A B C : Submodule K M) :
    HasQuotient (cycles A B C) (Submodule K (cycles A B C)) :=
  Submodule.hasQuotient
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 336: OAI.AlgebraicGeometry.Seshadri.Blowup.UnequalNefNumerics
section
namespace MaximalSeshadri.NefNumerics
noncomputable section
open Set Topology
lemma exists_bounded_rational_perturbation {H r w d E B : ℝ}
    (hH : 0 < H) (hw : 0 < w) (hd : 0 < d) (hE : 0 ≤ E)
    (hsquare : H-r*w^2=0) (hneg : d-w*E<0) :
    ∃ δ s : ℚ, 0 < δ ∧ 0 < s ∧ w < (s:ℝ) ∧ (δ:ℝ)*E < w ∧
      0 < H-r*(s:ℝ)^2-2*(δ:ℝ)*(d-(s:ℝ)*E)+(δ:ℝ)^2*B ∧
      0 < H-(δ:ℝ)*d := by
  have hb : 0 < |B|+1 := by positivity
  have hh : 0 < min (H/(d+1)) (min (-(d-w*E)/(|B|+1)) (w/(E+1))) := by
    exact lt_min (div_pos hH (by linarith))
      (lt_min (div_pos (neg_pos.mpr hneg) hb) (div_pos hw (by linarith)))
  obtain ⟨δ,hδ,hδb⟩ := exists_rat_btwn hh
  have hδd := (lt_div_iff₀ (show 0 < d+1 by linarith)).mp
    (hδb.trans_le (min_le_left _ _))
  have hδB := (lt_div_iff₀ hb).mp
    (hδb.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hδE := (lt_div_iff₀ (show 0 < E+1 by linarith)).mp
    (hδb.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hmul := mul_le_mul_of_nonneg_left (neg_abs_le B) hδ.le
  have hfac : 0 < -2*(d-w*E)+(δ:ℝ)*B := by nlinarith
  have hquad : 0 < -2*(δ:ℝ)*(d-w*E)+(δ:ℝ)^2*B := by
    nlinarith only [mul_pos hδ hfac]
  let f : ℝ → ℝ := fun s => H-r*s^2-2*(δ:ℝ)*(d-s*E)+(δ:ℝ)^2*B
  have hfw : 0 < f w := by dsimp [f]; rw [hsquare]; simpa using hquad
  have hopen : IsOpen {s | 0 < f s} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen w hfw
  obtain ⟨s,hsw,hsε⟩ := exists_rat_btwn (show w<w+ε by linarith)
  have hsball : (s:ℝ) ∈ Metric.ball w ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hsw)]; linarith
  exact ⟨δ,s,by exact_mod_cast hδ,by exact_mod_cast hw.trans hsw,hsw,
    by linarith,hball hsball,by linarith⟩
lemma rational_positive_common_scale (δ s : ℚ) (hδ : 0 < δ) (hs : 0 < s) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ 0 < m ∧
      (b:ℝ) = (a:ℝ)*(δ:ℝ) ∧ (m:ℝ) = (a:ℝ)*(s:ℝ) := by
  have hd : 0 < δ.num := Rat.num_pos.mpr hδ
  have ht : 0 < s.num := Rat.num_pos.mpr hs
  refine ⟨δ.den*s.den,δ.num.toNat*s.den,s.num.toNat*δ.den,
    Nat.mul_pos δ.den_pos s.den_pos,
    Nat.mul_pos (by omega) s.den_pos,
    Nat.mul_pos (by omega) δ.den_pos,?_,?_⟩
  · have he : (δ.num.toNat:ℝ) = (δ.num:ℝ) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hd.le]
    rw [Nat.cast_mul,Nat.cast_mul,he,Rat.cast_def]
    have hn : (δ.den:ℝ) ≠ 0 := by exact_mod_cast δ.den_ne_zero
    field_simp
  · have he : (s.num.toNat:ℝ) = (s.num:ℝ) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg ht.le]
    rw [Nat.cast_mul,Nat.cast_mul,he,Rat.cast_def]
    have hn : (s.den:ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    field_simp
theorem exists_integral_unequal_perturbation {r : ℕ} (μ : Fin r → ℕ)
    (H d Q : ℤ) (hH : 0 < H) (hr : 0 < r) (hd : 0 < d)
    (hneg : (d:ℝ)-Real.sqrt ((H:ℝ)/r)*(∑ i, μ i : ℕ) < 0) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ 0 < m ∧
      (a:ℝ)*Real.sqrt ((H:ℝ)/r) < m ∧
      (∀ i, b*μ i ≤ m) ∧ 0 ≤ (a:ℤ)*H-(b:ℤ)*d ∧
      (∑ i, (m-b*μ i)^2 : ℕ) <
        (a:ℤ)^2*H-2*(a:ℤ)*(b:ℤ)*d+(b:ℤ)^2*Q := by
  let w := Real.sqrt ((H:ℝ)/r)
  let E : ℕ := ∑ i, μ i
  let W : ℕ := ∑ i, (μ i)^2
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hrr : 0 < (r:ℝ) := by exact_mod_cast hr
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hHr hrr)
  have hsquare : (H:ℝ)-(r:ℝ)*w^2=0 := by
    dsimp [w]; rw [Real.sq_sqrt (div_nonneg hHr.le hrr.le)]; field_simp; ring
  obtain ⟨δ,s,hδ,hs,hsw,hδE,hquad,hmix⟩ := exists_bounded_rational_perturbation
    hHr hw (show 0 < (d:ℝ) by exact_mod_cast hd) (Nat.cast_nonneg E) hsquare
    (B := (Q:ℝ)-W) hneg
  obtain ⟨a,b,m,ha,hb,hm,eb,em⟩ := rational_positive_common_scale δ s hδ hs
  have har : 0 < (a:ℝ) := by exact_mod_cast ha
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hbm (i : Fin r) : b*μ i ≤ m := by
    have hi : μ i ≤ E := Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
    have hE' : (δ:ℝ)*(μ i:ℝ) < (s:ℝ) :=
      (mul_le_mul_of_nonneg_left (show (μ i:ℝ) ≤ (E:ℝ) by exact_mod_cast hi) (show 0 ≤ (δ:ℝ) by exact_mod_cast hδ.le)).trans_lt (hδE.trans hsw)
    have H' := mul_lt_mul_of_pos_left hE' har
    rw [← mul_assoc,← eb,← em] at H'
    exact_mod_cast H'.le
  refine ⟨a,b,m,ha,hb,hm,?_,hbm,?_,?_⟩
  · rw [em]; exact mul_lt_mul_of_pos_left hsw har
  · have hh := mul_pos har hmix
    rw [mul_sub,← mul_assoc,← eb] at hh
    exact_mod_cast hh.le
  · have hsum : ((∑ i, (m-b*μ i)^2 : ℕ):ℝ) =
        (r:ℝ)*(m:ℝ)^2-2*(m:ℝ)*(b:ℝ)*E+(b:ℝ)^2*W := by
      simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_sub (hbm _),Nat.cast_mul]
      calc
        ∑ i : Fin r, ((m:ℝ)-(b:ℝ)*(μ i:ℝ))^2 =
            ∑ i : Fin r, ((m:ℝ)^2-2*(m:ℝ)*(b:ℝ)*(μ i:ℝ)+(b:ℝ)^2*(μ i:ℝ)^2) := by
          apply Finset.sum_congr rfl; intro i hi; ring
        _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,E,W]
    have hquad' := mul_pos (sq_pos_of_pos har) hquad
    have hh : ((∑ i, (m-b*μ i)^2 : ℕ):ℝ) <
        (a:ℝ)^2*H-2*(a:ℝ)*(b:ℝ)*d+(b:ℝ)^2*Q := by
      rw [hsum,eb,em]
      nlinarith only [hquad']
    exact_mod_cast hh
end
end MaximalSeshadri.NefNumerics
end
end
section -- MOD 337: OAI.AlgebraicGeometry.Seshadri.Geometry.CurveMultiplicity
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini
lemma ideal_le_order_power {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) :
    I ≤ IsLocalRing.maximalIdeal R ^ idealOrder I := by
  by_cases h : idealOrder I = 0
  · simp [h]
  · by_contra hn
    have hh : idealOrder I - 1 ∈ {n : ℕ | ¬ I ≤ IsLocalRing.maximalIdeal R^(n+1)} := by
      simpa only [Set.mem_ofPred_eq,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] using hn
    have := Nat.sInf_le hh
    change idealOrder I ≤ idealOrder I-1 at this
    omega
theorem IntegralCurve.affine_ideal_le_multiplicity (S : Surface) (C : IntegralCurve S)
    (U : S.scheme.affineOpens)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ) :
    C.embedding.ker.ideal U ≤
      (RingHom.ker ρ) ^ curveMultiplicity S C (affineComplexPoint S.structureMap U ρ) := by
  classical
  let := (openScalars S.structureMap U.1).toAlgebra
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  let p : ComplexPoint S := affineComplexPoint S.structureMap U ρ
  change C.embedding.ker.ideal U ≤ (RingHom.ker ρ)^curveMultiplicity S C p
  unfold curveMultiplicity
  split_ifs with h
  · let q := h.choose
    have hq : C.embedding q = p.image := h.choose_spec
    have hpU : p.image ∈ U.1 := by
      have H := Set.mem_range_self (f := U.2.fromSpec) (⟨RingHom.ker ρ, RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(S.scheme,U.1))
      rw [U.2.range_fromSpec] at H
      exact H
    have hqu : C.embedding q ∈ U.1 := hq ▸ hpU
    let : Algebra Γ(S.scheme,U.1) (S.scheme.presheaf.stalk (C.embedding q)) :=
      TopCat.Presheaf.algebra_section_stalk S.scheme.presheaf ⟨C.embedding q,hqu⟩
    have hp : RingHom.ker ρ = (U.2.isoSpec.hom ⟨C.embedding q,hqu⟩).asIdeal := by
      change (⟨RingHom.ker ρ, RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(S.scheme,U.1)).asIdeal = _
      apply congrArg PrimeSpectrum.asIdeal
      apply U.2.fromSpec.isOpenEmbedding.injective
      change p.image = U.2.fromSpec (U.2.isoSpec.hom ⟨C.embedding q,hqu⟩)
      exact hq.symm.trans (congrArg
        (fun morphism : U.1.toScheme ⟶ S.scheme => morphism ⟨C.embedding q,hqu⟩)
        U.2.isoSpec_hom_fromSpec).symm
    let : (RingHom.ker ρ).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨algebraMap ℂ _ z,ρ.commutes z⟩)
    have : (U.2.isoSpec.hom ⟨C.embedding q,hqu⟩).asIdeal.IsPrime :=
      (U.2.isoSpec.hom ⟨C.embedding q,hqu⟩).isPrime
    let : IsLocalization.AtPrime (S.scheme.presheaf.stalk (C.embedding q)) (RingHom.ker ρ) := by
      change IsLocalization (RingHom.ker ρ).primeCompl _
      have he : (RingHom.ker ρ).primeCompl = (U.2.isoSpec.hom ⟨C.embedding q,hqu⟩).asIdeal.primeCompl := by
        ext a
        simp only [Ideal.mem_primeCompl_iff,hp]
      rw [he]
      exact U.2.isLocalization_stalk ⟨C.embedding q,hqu⟩
    have H := ideal_le_order_power (RingHom.ker (C.embedding.stalkMap q).hom)
    conv_lhs at H => rw [closedImmersion_stalk_kernel C.embedding U q hqu]
    rw [Ideal.map_le_iff_le_comap] at H
    have E := IsLocalization.AtPrime.under_maximalIdeal_pow (RingHom.ker ρ)
      (S.scheme.presheaf.stalk (C.embedding q))
      (idealOrder (RingHom.ker (C.embedding.stalkMap q).hom))
    change C.embedding.ker.ideal U ≤
      (IsLocalRing.maximalIdeal (S.scheme.presheaf.stalk (C.embedding q))^
        idealOrder (RingHom.ker (C.embedding.stalkMap q).hom)).under Γ(S.scheme,U.1) at H
    rw [E] at H
    exact H
  · simp
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 338: OAI.AlgebraicGeometry.Seshadri.Configurations.Configurations
section
namespace MaximalSeshadri
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open scoped TensorProduct
variable {F : Type} [Field F] [IsAlgClosed F] [Uncountable F]
omit [Uncountable F] in
lemma affine_pullback_isIntegral {A B : CommRingCat} [IsDomain A] [IsDomain B]
    (f : Spec A ⟶ Spec (CommRingCat.of F))
    (g : Spec B ⟶ Spec (CommRingCat.of F))
    [LocallyOfFiniteType f] : IsIntegral (pullback f g) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  have hft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp
    (inferInstance : LocallyOfFiniteType (Spec.map φ))
  algebraize [φ.hom, ψ.hom]
  let : IsDomain (A ⊗[F] B) := tensorProduct_isDomain
  exact IsIntegral.of_isIso (pullbackSpecIso F A B).inv
public def nonemptyAffineCover (X : Scheme) : X.OpenCover where
  I₀ := { U : X.Opens // IsAffineOpen U ∧ Nonempty U }
  X i := Spec Γ(X, i.1)
  f i := i.2.1.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ (⊤ : X.Opens) from trivial)
    let i : { U : X.Opens // IsAffineOpen U ∧ Nonempty U } :=
      ⟨U, hU, ⟨⟨x, hxU⟩⟩⟩
    refine ⟨i, ?_⟩
    rw [hU.range_fromSpec]
    exact hxU
public instance nonemptyAffineCover_nonempty (X : Scheme) (i : (nonemptyAffineCover X).I₀) :
    Nonempty ((nonemptyAffineCover X).X i) := by
  let : Nonempty i.1 := i.2.2
  exact Nonempty.map i.2.1.isoSpec.hom inferInstance
public instance nonemptyAffineCover_integral (X : Scheme) [IsIntegral X]
    (i : (nonemptyAffineCover X).I₀) : IsIntegral ((nonemptyAffineCover X).X i) :=
  isIntegral_of_isOpenImmersion ((nonemptyAffineCover X).f i)
omit [Uncountable F] in
theorem scheme_product_isIntegral {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Spec (CommRingCat.of F)) (g : Y ⟶ Spec (CommRingCat.of F))
    [LocallyOfFiniteType f] : IsIntegral (pullback f g) := by
  classical
  let C := Scheme.Pullback.openCoverOfLeftRight (nonemptyAffineCover X)
    (nonemptyAffineCover Y) f g
  have hInt (i : C.I₀) : IsIntegral (C.X i) := by
    change IsIntegral (pullback ((nonemptyAffineCover X).f i.1 ≫ f)
      ((nonemptyAffineCover Y).f i.2 ≫ g))
    let : Nonempty i.1.1 := i.1.2.2
    let : Nonempty i.2.1 := i.2.2.2
    let : IsOpenImmersion ((nonemptyAffineCover X).f i.1) := inferInstance
    let : LocallyOfFiniteType ((nonemptyAffineCover X).f i.1) := inferInstance
    let hfcomp : LocallyOfFiniteType ((nonemptyAffineCover X).f i.1 ≫ f) := inferInstance
    exact @affine_pullback_isIntegral F _ _ Γ(X, i.1.1) Γ(Y, i.2.1)
      inferInstance inferInstance ((nonemptyAffineCover X).f i.1 ≫ f)
      ((nonemptyAffineCover Y).f i.2 ≫ g) hfcomp
  let : ∀ i, IsReduced (C.X i) := fun i => by
    let := hInt i
    infer_instance
  let : IsReduced (pullback f g) := IsReduced.of_openCover _ C
  let x : X := Classical.ofNonempty
  let y : Y := Classical.ofNonempty
  obtain ⟨i, a, _⟩ := (nonemptyAffineCover X).exists_eq x
  obtain ⟨j, b, _⟩ := (nonemptyAffineCover Y).exists_eq y
  let c : C.I₀ := (i, j)
  let := hInt c
  have hdx : Dense (Set.range ((nonemptyAffineCover X).f i)) :=
    ((nonemptyAffineCover X).f i).isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty _)
  have hdy : Dense (Set.range ((nonemptyAffineCover Y).f j)) :=
    ((nonemptyAffineCover Y).f j).isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty _)
  have hdc : Dense (Set.range (C.f c)) := by
    change Dense (Set.range (pullback.map
      ((nonemptyAffineCover X).f i ≫ f) ((nonemptyAffineCover Y).f j ≫ g)
      f g ((nonemptyAffineCover X).f i) ((nonemptyAffineCover Y).f j)
      (𝟙 _) (Category.comp_id _) (Category.comp_id _)))
    rw [Scheme.Pullback.range_map]
    exact (hdx.preimage (pullback.fst f g).isOpenMap).inter_of_isOpen_left
      (hdy.preimage (pullback.snd f g).isOpenMap)
      (((nonemptyAffineCover X).f i).isOpenEmbedding.isOpen_range.preimage
        (pullback.fst f g).continuous)
  have hic : IsIrreducible (Set.range (C.f c)) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := C.X c)).image (C.f c)
        (C.f c).continuous.continuousOn
  let : IrreducibleSpace (pullback f g : Scheme) :=
    (irreducibleSpace_def (pullback f g : Scheme)).mpr (by
      change IsIrreducible (Set.univ : Set (pullback f g : Scheme))
      rw [← hdc.closure_eq]
      exact hic.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end
end MaximalSeshadri
namespace MaximalSeshadri
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
public def powerSuccIso {C : Type*} [Category C] [HasFiniteProducts C] (X : C) (n : ℕ) :
    (∏ᶜ (fun _ : Fin (n + 1) => X)) ≅ X ⨯ (∏ᶜ (fun _ : Fin n => X)) where
  hom := prod.lift (Pi.π _ 0) (Pi.lift fun i => Pi.π _ i.succ)
  inv := Pi.lift (Fin.cases prod.fst (fun i => prod.snd ≫ Pi.π _ i))
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Category.assoc, CategoryTheory.Limits.Pi.lift_π, Fin.cases_zero, CategoryTheory.Limits.prod.lift_fst, Category.id_comp]
    · rw [Category.assoc, CategoryTheory.Limits.Pi.lift_π, Fin.cases_succ, CategoryTheory.Limits.prod.lift_snd_assoc, CategoryTheory.Limits.Pi.lift_π, Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext
    · simp [CategoryTheory.Limits.prod.lift_fst, CategoryTheory.Limits.Pi.lift_π]
    · apply Pi.hom_ext
      intro i
      simp [CategoryTheory.Limits.prod.lift_snd, CategoryTheory.Limits.Pi.lift_π]
public def overPowerZeroIso {C : Type*} [Category C] [HasFiniteLimits C] {B : C}
    (X : Over B) : (∏ᶜ (fun _ : Fin 0 => X)) ≅ Over.mk (𝟙 B) where
  hom := Over.homMk (∏ᶜ (fun _ : Fin 0 => X)).hom
  inv := Pi.lift (fun i => i.elim0)
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    exact i.elim0
  inv_hom_id := Over.mkIdTerminal.hom_ext _ _
public def overLeftIso {C : Type*} [Category C] {B : C} {X Y : Over B} (e : X ≅ Y) :
    X.left ≅ Y.left where
  hom := e.hom.left
  inv := e.inv.left
  hom_inv_id := by simp [← Over.comp_left]
  inv_hom_id := by simp [← Over.comp_left]
theorem scheme_power_isIntegral {F : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    (X : Over (Spec (CommRingCat.of F))) [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] (n : ℕ) :
    IsIntegral (∏ᶜ (fun _ : Fin n => X)).left := by
  induction n with
  | zero =>
    let : IsIntegral (Over.mk (𝟙 (Spec (CommRingCat.of F)))).left :=
      inferInstanceAs (IsIntegral (Spec (CommRingCat.of F)))
    exact IsIntegral.of_isIso (overLeftIso (overPowerZeroIso X)).inv
  | succ n hn =>
    let : IsIntegral (∏ᶜ (fun _ : Fin n => X)).left := hn
    let : IsIntegral (pullback X.hom (∏ᶜ (fun _ : Fin n => X)).hom) :=
      scheme_product_isIntegral X.hom _
    let e : (∏ᶜ (fun _ : Fin (n + 1) => X)).left ≅
        pullback X.hom (∏ᶜ (fun _ : Fin n => X)).hom :=
      (overLeftIso (powerSuccIso X n)).trans
      (Over.prodLeftIsoPullback X (∏ᶜ (fun _ : Fin n => X)))
    exact IsIntegral.of_isIso e.inv
theorem scheme_power_locallyOfFiniteType {F : Type} [Field F]
    (X : Over (Spec (CommRingCat.of F))) [LocallyOfFiniteType X.hom] (n : ℕ) :
    LocallyOfFiniteType (∏ᶜ (fun _ : Fin n => X)).hom := by
  induction n with
  | zero =>
    change LocallyOfFiniteType (overLeftIso (overPowerZeroIso X)).hom
    infer_instance
  | succ n hn =>
    let e : (∏ᶜ (fun _ : Fin (n + 1) => X)).left ≅
        pullback X.hom (∏ᶜ (fun _ : Fin n => X)).hom :=
      (overLeftIso (powerSuccIso X n)).trans
      (Over.prodLeftIsoPullback X (∏ᶜ (fun _ : Fin n => X)))
    have he : (∏ᶜ (fun _ : Fin (n + 1) => X)).hom =
        e.hom ≫ pullback.fst _ _ ≫ X.hom := by
      dsimp only [e]
      simp only [Iso.trans_hom, Category.assoc,
        Over.prodLeftIsoPullback_hom_fst_assoc]
      change _ = (powerSuccIso X n).hom.left ≫
        (prod.fst : X ⨯ (∏ᶜ (fun _ : Fin n => X)) ⟶ X).left ≫ X.hom
      rw [Over.w, Over.w]
    let : LocallyOfFiniteType (∏ᶜ (fun _ : Fin n => X)).hom := hn
    rw [he]
    infer_instance
end
end MaximalSeshadri
namespace MaximalSeshadri
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
theorem scheme_rational_point_outside_countable_closed
    {F : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of F))
    [LocallyOfFiniteType f]
    (Z : ℕ → Set X) (hclosed : ∀ n, IsClosed (Z n))
    (hproper : ∀ n, Z n ≠ Set.univ) :
    ∃ p : Spec (CommRingCat.of F) ⟶ X,
      p ≫ f = 𝟙 _ ∧ ∀ n, p (fieldPoint F) ∉ Z n := by
  classical
  let x : X := Classical.ofNonempty
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  let : Nonempty U := ⟨⟨x, hxU⟩⟩
  let A := Γ(X, U)
  let i : Spec A ⟶ X := hU.fromSpec
  let g : CommRingCat.of F ⟶ A := Spec.homEquiv (i ≫ f)
  have hg : Spec.map g = i ≫ f := Spec.homEquiv.symm_apply_apply _
  let : LocallyOfFiniteType (Spec.map g) := hg ▸ inferInstance
  have hft : g.hom.FiniteType := HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Spec.map g))
  algebraize [g.hom]
  let Z' : ℕ → Set (PrimeSpectrum A) := fun n => i ⁻¹' Z n
  have hclosed' (n : ℕ) : IsClosed (Z' n) := (hclosed n).preimage i.continuous
  have hproper' (n : ℕ) : Z' n ≠ Set.univ := by
    intro heq
    have hUZ : (U : Set X) ⊆ Z n := by
      rw [← hU.range_fromSpec]
      rintro _ ⟨a, rfl⟩
      have : a ∈ Z' n := heq ▸ Set.mem_univ a
      exact this
    have hd : Dense (U : Set X) := U.isOpen.dense ⟨x, hxU⟩
    apply hproper n
    apply Set.eq_univ_of_univ_subset
    rw [← hd.closure_eq]
    exact (hclosed n).closure_subset_iff.mpr hUZ
  obtain ⟨φ, hφ⟩ := rational_point_outside_countable_closed (F := F) Z' hclosed' hproper'
  let p := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i
  refine ⟨p, ?_, fun n => ?_⟩
  · dsimp [p]
    rw [Category.assoc, ← hg, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    exact φ.comp_algebraMap
  · change i ((Spec.map (CommRingCat.ofHom φ.toRingHom)) (fieldPoint F)) ∉ Z n
    exact hφ n
end
end MaximalSeshadri
namespace MaximalSeshadri
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
theorem rationalPoint_image_injective {F : Type} [Field F]
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of F)) (o : Spec (CommRingCat.of F)) :
    Function.Injective
      (fun p : {p : Spec (CommRingCat.of F) ⟶ X // p ≫ f = 𝟙 _} => p.val o) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
  apply Subtype.ext
  obtain ⟨⟨x, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField F X).symm.surjective p
  obtain ⟨⟨y, ψ⟩, rfl⟩ := (Scheme.SpecToEquivOfField F X).symm.surjective q
  change (Spec.map φ ≫ X.fromSpecResidueField x) o =
    (Spec.map ψ ≫ X.fromSpecResidueField y) o at hpq
  have hxy : x = y := by simpa only [Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] using hpq
  subst y
  change Spec.map φ ≫ X.fromSpecResidueField x ≫ f = 𝟙 _ at hp
  change Spec.map ψ ≫ X.fromSpecResidueField x ≫ f = 𝟙 _ at hq
  let a : CommRingCat.of F ⟶ X.residueField x :=
    Spec.homEquiv (X.fromSpecResidueField x ≫ f)
  have ha : Spec.map a = X.fromSpecResidueField x ≫ f :=
    Spec.homEquiv.symm_apply_apply _
  have hap : a ≫ φ = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_id, ha]
    exact hp
  have haq : a ≫ ψ = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_id, ha]
    exact hq
  have has : Function.Surjective a.hom := by
    intro z
    refine ⟨φ.hom z, φ.hom.injective ?_⟩
    exact congrArg (fun k : CommRingCat.of F ⟶ CommRingCat.of F => k.hom (φ.hom z)) hap
  have hφψ : φ = ψ := by
    ext z
    obtain ⟨c, rfl⟩ := has z
    exact (congrArg (fun k : CommRingCat.of F ⟶ CommRingCat.of F => k.hom c) hap).trans
      (congrArg (fun k : CommRingCat.of F ⟶ CommRingCat.of F => k.hom c) haq).symm
  exact congrArg (fun k => (Scheme.SpecToEquivOfField F X).symm ⟨x, k⟩) hφψ
end
end MaximalSeshadri
namespace MaximalSeshadri
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {F : Type} [Field F]
public abbrev RationalPoint (X : Over (Spec (CommRingCat.of F))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ X
public def rationalImage {X : Over (Spec (CommRingCat.of F))} (p : RationalPoint X) : X.left :=
  p.left (fieldPoint F)
theorem rationalImage_injective (X : Over (Spec (CommRingCat.of F))) :
    Function.Injective (rationalImage (X := X)) := by
  intro p q h
  have hh := rationalPoint_image_injective X.hom (fieldPoint F)
    (a₁ := ⟨p.left, Over.w p⟩) (a₂ := ⟨q.left, Over.w q⟩) h
  apply Over.OverMorphism.ext
  exact congrArg Subtype.val hh
public def rationalTupleImage (X : Over (Spec (CommRingCat.of F))) (r : ℕ)
    (p : Fin r → RationalPoint X) : (∏ᶜ (fun _ : Fin r => X)).left :=
  (Pi.lift p).left (fieldPoint F)
lemma rationalImage_projection (X : Over (Spec (CommRingCat.of F))) (r : ℕ)
    (p : Fin r → RationalPoint X) (i : Fin r) :
    (Pi.π (fun _ : Fin r => X) i).left (rationalTupleImage X r p) =
      rationalImage (p i) := by
  change ((Pi.lift p).left ≫ (Pi.π (fun _ : Fin r => X) i).left) (fieldPoint F) = _
  rw [← Over.comp_left, Pi.lift_π]
  rfl
theorem exists_distinct_rational_tuple [IsAlgClosed F] [Uncountable F]
    (X : Over (Spec (CommRingCat.of F))) [IsIntegral X.left]
    (n : ℕ) (hn : 0 < n) [SmoothOfRelativeDimension n X.hom] (r : ℕ) :
    ∃ p : Fin r → RationalPoint X, Function.Injective (fun i => rationalImage (p i)) := by
  classical
  have hu := smooth_scheme_uncountable_rational_points X.hom n hn
  let R := Set.range fun p : {p : Spec (CommRingCat.of F) ⟶ X.left // p ≫ X.hom = 𝟙 _} =>
    p.val (fieldPoint F)
  let : Infinite R := (show R.Infinite from fun h => hu h.countable).to_subtype
  let b : ℕ ↪ R := Infinite.natEmbedding R
  choose p hp using (fun k : ℕ => (b k).property)
  refine ⟨fun i => Over.homMk (p i.val).val (p i.val).property, ?_⟩
  intro i j h
  apply Fin.val_injective
  apply b.injective
  apply Subtype.ext
  change (p i.val).val (fieldPoint F) = (p j.val).val (fieldPoint F) at h
  simpa only [hp] using h
public def pairProjection (X : Over (Spec (CommRingCat.of F))) (r : ℕ) (i j : Fin r) :
    (∏ᶜ (fun _ : Fin r => X)).left ⟶ pullback X.hom X.hom :=
  pullback.lift (Pi.π (fun _ : Fin r => X) i).left
    (Pi.π (fun _ : Fin r => X) j).left ((Over.w _).trans (Over.w _).symm)
public def pairDiagonal (X : Over (Spec (CommRingCat.of F))) (r : ℕ) (i j : Fin r) :
    Set (∏ᶜ (fun _ : Fin r => X)).left :=
  pairProjection X r i j ⁻¹' Set.range (pullback.diagonal X.hom)
lemma pairDiagonal_closed (X : Over (Spec (CommRingCat.of F))) [IsSeparated X.hom]
    (r : ℕ) (i j : Fin r) : IsClosed (pairDiagonal X r i j) := by
  exact (pullback.diagonal X.hom).isClosedEmbedding.isClosed_range.preimage
    (pairProjection X r i j).continuous
lemma pairDiagonal_tuple_iff (X : Over (Spec (CommRingCat.of F))) (r : ℕ)
    (p : Fin r → RationalPoint X) (i j : Fin r) :
    rationalTupleImage X r p ∈ pairDiagonal X r i j ↔
      rationalImage (p i) = rationalImage (p j) := by
  constructor
  · rintro ⟨x, hx⟩
    have hi := congrArg (pullback.fst X.hom X.hom) hx
    have hj := congrArg (pullback.snd X.hom X.hom) hx
    have hfst : (pullback.fst X.hom X.hom) (pairProjection X r i j
        (rationalTupleImage X r p)) = rationalImage (p i) := by
      change (pairProjection X r i j ≫ pullback.fst X.hom X.hom)
        (rationalTupleImage X r p) = _
      simp only [pairProjection, pullback.lift_fst, rationalImage_projection]
    have hsnd : (pullback.snd X.hom X.hom) (pairProjection X r i j
        (rationalTupleImage X r p)) = rationalImage (p j) := by
      change (pairProjection X r i j ≫ pullback.snd X.hom X.hom)
        (rationalTupleImage X r p) = _
      simp only [pairProjection, pullback.lift_snd, rationalImage_projection]
    have hid : (pullback.fst X.hom X.hom) ((pullback.diagonal X.hom) x) = x := by
      change (pullback.diagonal X.hom ≫ pullback.fst X.hom X.hom) x = x
      simp
    have hjd : (pullback.snd X.hom X.hom) ((pullback.diagonal X.hom) x) = x := by
      change (pullback.diagonal X.hom ≫ pullback.snd X.hom X.hom) x = x
      simp
    exact (hfst.symm.trans (hi.symm.trans hid)).trans (hjd.symm.trans (hj.trans hsnd))
  · intro h
    have hp := rationalImage_injective X h
    refine ⟨rationalImage (p i), ?_⟩
    have hm : (Pi.lift p).left ≫ pairProjection X r i j =
        (p i).left ≫ pullback.diagonal X.hom := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pairProjection, pullback.lift_fst,
          pullback.diagonal_fst, Category.comp_id, ← Over.comp_left, Pi.lift_π]
      · simp only [Category.assoc, pairProjection, pullback.lift_snd,
          pullback.diagonal_snd, Category.comp_id, ← Over.comp_left, Pi.lift_π, hp]
    exact (congrArg (fun f : Spec (CommRingCat.of F) ⟶ pullback X.hom X.hom =>
      f (fieldPoint F)) hm).symm
public def collisionLocus (X : Over (Spec (CommRingCat.of F))) (r : ℕ) :
    Set (∏ᶜ (fun _ : Fin r => X)).left :=
  ⋃ ij : {ij : Fin r × Fin r // ij.1 ≠ ij.2}, pairDiagonal X r ij.val.1 ij.val.2
lemma collisionLocus_closed (X : Over (Spec (CommRingCat.of F))) [IsSeparated X.hom]
    (r : ℕ) : IsClosed (collisionLocus X r) := by
  exact isClosed_iUnion_of_finite (fun ij => pairDiagonal_closed X r ij.val.1 ij.val.2)
lemma tuple_not_collision_iff (X : Over (Spec (CommRingCat.of F))) (r : ℕ)
    (p : Fin r → RationalPoint X) :
    rationalTupleImage X r p ∉ collisionLocus X r ↔
      Function.Injective (fun i => rationalImage (p i)) := by
  constructor
  · intro h i j hij
    by_contra hne
    apply h
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩,
      (pairDiagonal_tuple_iff X r p i j).mpr hij⟩
  · intro h hbad
    obtain ⟨⟨⟨i, j⟩, hne⟩, hij⟩ := Set.mem_iUnion.mp hbad
    exact hne (h ((pairDiagonal_tuple_iff X r p i j).mp hij))
lemma collisionLocus_proper [IsAlgClosed F] [Uncountable F]
    (X : Over (Spec (CommRingCat.of F))) [IsIntegral X.left]
    (n : ℕ) (hn : 0 < n) [SmoothOfRelativeDimension n X.hom] (r : ℕ) :
    collisionLocus X r ≠ Set.univ := by
  obtain ⟨p, hp⟩ := exists_distinct_rational_tuple X n hn r
  intro heq
  exact (tuple_not_collision_iff X r p).mpr hp (heq ▸ Set.mem_univ _)
lemma rationalTupleImage_projections (X : Over (Spec (CommRingCat.of F))) (r : ℕ)
    (q : RationalPoint (∏ᶜ (fun _ : Fin r => X))) :
    rationalTupleImage X r (fun i => q ≫ Pi.π _ i) = rationalImage q := by
  have heq : Pi.lift (fun i => q ≫ Pi.π (fun _ : Fin r => X) i) = q := by
    apply Pi.hom_ext
    intro i
    simp
  exact congrArg (fun p : RationalPoint (∏ᶜ (fun _ : Fin r => X)) =>
    p.left (fieldPoint F)) heq
public def SchemeConfiguration (X : Over (Spec (CommRingCat.of F))) (r : ℕ) :=
  {p : Fin r → RationalPoint X // Function.Injective (fun i => rationalImage (p i))}
public instance schemeConfigurationTopology (X : Over (Spec (CommRingCat.of F))) (r : ℕ) :
    TopologicalSpace (SchemeConfiguration X r) :=
  TopologicalSpace.induced (fun p => rationalTupleImage X r p.val) inferInstance
theorem configuration_outside_countable_closed [IsAlgClosed F] [Uncountable F]
    (X : Over (Spec (CommRingCat.of F))) [IsIntegral X.left] [IsSeparated X.hom]
    (n : ℕ) (hn : 0 < n) [SmoothOfRelativeDimension n X.hom] (r : ℕ)
    (Z : ℕ → Set (SchemeConfiguration X r)) (hclosed : ∀ k, IsClosed (Z k))
    (hproper : ∀ k, Z k ≠ Set.univ) :
    ∃ p : SchemeConfiguration X r, ∀ k, p ∉ Z k := by
  classical
  have hex (k : ℕ) : ∃ W : Set (∏ᶜ (fun _ : Fin r => X)).left,
      IsClosed W ∧ (fun p : SchemeConfiguration X r => rationalTupleImage X r p.val) ⁻¹' W = Z k :=
    isClosed_induced_iff.mp (hclosed k)
  choose W hW hWZ using hex
  have hWP (k : ℕ) : W k ≠ Set.univ := by
    intro heq
    apply hproper k
    rw [← hWZ k, heq]
    exact Set.preimage_univ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  let Y := ∏ᶜ (fun _ : Fin r => X)
  let : IsIntegral Y.left := scheme_power_isIntegral X r
  let : LocallyOfFiniteType Y.hom := scheme_power_locallyOfFiniteType X r
  let bad : ℕ → Set Y.left := fun k => Nat.casesOn k (collisionLocus X r) W
  have hbc (k : ℕ) : IsClosed (bad k) := by
    cases k with
    | zero => exact collisionLocus_closed X r
    | succ k => exact hW k
  have hbp (k : ℕ) : bad k ≠ Set.univ := by
    cases k with
    | zero => exact collisionLocus_proper X n hn r
    | succ k => exact hWP k
  obtain ⟨q, hq, ha⟩ := scheme_rational_point_outside_countable_closed Y.hom bad hbc hbp
  let q' : RationalPoint Y := Over.homMk q hq
  let p : Fin r → RationalPoint X := fun i => q' ≫ Pi.π _ i
  have hpi : rationalTupleImage X r p = q (fieldPoint F) :=
    rationalTupleImage_projections X r q'
  have hp : Function.Injective (fun i => rationalImage (p i)) := by
    apply (tuple_not_collision_iff X r p).mp
    rw [hpi]
    exact ha 0
  refine ⟨⟨p, hp⟩, fun k hk => ?_⟩
  apply ha (k + 1)
  change q (fieldPoint F) ∈ W k
  rw [← hpi]
  have hmem : (⟨p, hp⟩ : SchemeConfiguration X r) ∈
      (fun p : SchemeConfiguration X r => rationalTupleImage X r p.val) ⁻¹' W k := by
    rw [hWZ k]
    exact hk
  exact hmem
end
end MaximalSeshadri
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public instance complexUncountable : Uncountable ℂ := by
  apply not_countable_iff.mp
  intro h
  let := h
  exact not_countable Complex.ofReal_injective.countable
public instance projectiveSpaceToSpec_separated (N : ℕ) : IsSeparated (projectiveSpaceToSpec N) := by
  unfold projectiveSpaceToSpec
  exact IsSeparated.stableUnderComposition.comp_mem _ _ (Proj.isSeparated _) inferInstance
public instance Surface.separated (S : Surface) : IsSeparated S.structureMap := by
  rw [← S.overComplex]
  exact IsSeparated.stableUnderComposition.comp_mem _ _ inferInstance inferInstance
lemma configurationTopology_eq (S : Surface) (r : ℕ) :
    configurationTopology S r =
      schemeConfigurationTopology (Over.mk S.structureMap) r := by
  unfold configurationTopology schemeConfigurationTopology
  change TopologicalSpace.induced Subtype.val
      (TopologicalSpace.induced (tupleImage S r) inferInstance) = _
  rw [induced_compose]
  rfl
theorem surface_configuration_outside_countable_closed
    (S : Surface) (r : ℕ) (Z : ℕ → Set (Configuration S r))
    (hclosed : ∀ k, IsClosed (Z k)) (hproper : ∀ k, Z k ≠ Set.univ) :
    ∃ p : Configuration S r, ∀ k, p ∉ Z k := by
  let : IsIntegral (Over.mk S.structureMap).left := S.integral
  let : SmoothOfRelativeDimension 2 (Over.mk S.structureMap).hom := S.smooth
  let : IsSeparated (Over.mk S.structureMap).hom := S.separated
  have ht := configurationTopology_eq S r
  let T : ℕ → Set (SchemeConfiguration (Over.mk S.structureMap) r) := Z
  have hc : ∀ k, @IsClosed _ (schemeConfigurationTopology (Over.mk S.structureMap) r) (T k) := by
    intro k
    rw [← ht]
    exact hclosed k
  exact configuration_outside_countable_closed (Over.mk S.structureMap) 2 (by norm_num) r T hc hproper
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 339: OAI.AlgebraicGeometry.Seshadri.Geometry.ProperGlobalField
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public instance Surface.isProper_structureMap (surface : Surface) : IsProper surface.structureMap := by
  have constants_bijective : Function.Bijective
      (constantsInDegreeZero surface.embeddingDimension) := by
    constructor
    · intro left right equality
      have polynomial_equality : MvPolynomial.C left =
          (MvPolynomial.C right : MvPolynomial (Fin (surface.embeddingDimension + 1)) ℂ) :=
        congrArg Subtype.val equality
      exact MvPolynomial.C_injective _ _ polynomial_equality
    · intro polynomial
      have degree_zero : polynomial.val.totalDegree = 0 :=
        (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr polynomial.property
      refine ⟨polynomial.val.coeff 0, ?_⟩
      apply Subtype.ext
      exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp degree_zero).symm
  let constantsIso := (RingEquiv.ofBijective
    (constantsInDegreeZero surface.embeddingDimension) constants_bijective).toCommRingCatIso
  let : IsIso (CommRingCat.ofHom (constantsInDegreeZero surface.embeddingDimension)) :=
    constantsIso.isIso_hom
  let polynomialRing := MvPolynomial (Fin (surface.embeddingDimension + 1)) ℂ
  let grading := MvPolynomial.homogeneousSubmodule (Fin (surface.embeddingDimension + 1)) ℂ
  let : Algebra ℂ (grading 0) := SetLike.GradeZero.instAlgebra grading
  let : IsScalarTower ℂ (grading 0) polynomialRing := ⟨fun scalar homogeneous polynomial => by
    change (scalar • (homogeneous : polynomialRing)) * polynomial =
      scalar • ((homogeneous : polynomialRing) * polynomial)
    exact smul_mul_assoc scalar (homogeneous : polynomialRing) polynomial⟩
  let : Algebra.FiniteType (grading 0) polynomialRing :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (grading 0) polynomialRing
  have projective_proper : IsProper (Proj.toSpecZero grading) :=
    Proj.instIsProperToSpecZeroOfFiniteTypeSubtypeMemOfNatNat grading
  let : IsIso (Spec.map
      (CommRingCat.ofHom (constantsInDegreeZero surface.embeddingDimension))) := by
    infer_instance
  have : IsProper (projectiveSpaceToSpec surface.embeddingDimension) := by
    unfold projectiveSpaceToSpec
    exact IsProper.stableUnderComposition.comp_mem _ _ projective_proper inferInstance
  rw [← surface.overComplex]
  infer_instance
variable {X : Scheme.{0}} [IsIntegral X]
theorem proper_baseScalars_surjective (p : X ⟶ Spec (CommRingCat.of ℂ))
    [IsProper p] : Function.Surjective (baseScalars p) := by
  have hi : (baseScalars p).IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed p
  exact (IsAlgClosed.ringHom_bijective_of_isIntegral (baseScalars p) hi).2
theorem proper_cohomologyDimension_zero_structure
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] :
    cohomologyDimension p (structureSheaf X) 0 = 1 := by
  rw [cohomologyDimension_zero]
  let := Module.compHom Γ(structureSheaf X,⊤) (baseScalars p)
  let f : ℂ →ₗ[ℂ] Γ(structureSheaf X,⊤) :=
    { toFun := baseScalars p
      map_add' := (baseScalars p).map_add
      map_smul' := by intro a b; exact (baseScalars p).map_mul a b }
  have hsur : Function.Surjective f := proper_baseScalars_surjective p
  have hinj : Function.Injective f := (baseScalars p).injective
  let e := LinearEquiv.ofBijective f ⟨hinj,hsur⟩
  exact e.finrank_eq.symm.trans (Module.finrank_self ℂ)
theorem proper_structure_cohomology_zero_finite
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] :
    letI := Module.compHom (cohomology (structureSheaf X) 0) (baseScalars p)
    Module.Finite ℂ (cohomology (structureSheaf X) 0) := by
  let := Module.compHom (cohomology (structureSheaf X) 0) (baseScalars p)
  let := Module.compHom Γ(structureSheaf X,⊤) (baseScalars p)
  let f : ℂ →ₗ[ℂ] Γ(structureSheaf X,⊤) :=
    { toFun := baseScalars p
      map_add' := (baseScalars p).map_add
      map_smul' := by intro a b; exact (baseScalars p).map_mul a b }
  let : Module.Finite ℂ Γ(structureSheaf X,⊤) :=
    Module.Finite.of_surjective f (proper_baseScalars_surjective p)
  exact Module.Finite.of_surjective
    (cohomologyZeroSections p (structureSheaf X)).symm.toLinearMap
    (cohomologyZeroSections p (structureSheaf X)).symm.surjective
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 340: OAI.AlgebraicGeometry.Seshadri.Geometry.ResidualZero
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.SectionOpens
variable {X : Scheme.{0}} [IsIntegral X]
theorem proper_nonzero_structure_section_constant
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (s : O X ⟶ O X) (hs : s ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ s = scalarEnd (baseScalars p c) := by
  obtain ⟨c,hc⟩ := proper_baseScalars_surjective p (endValue s)
  have he : s = scalarEnd (baseScalars p c) := by
    apply endValue_injective
    rw [endValue_scalarEnd,hc]
  refine ⟨c,?_,he⟩
  intro hz
  apply hs
  apply endValue_injective
  rw [← hc,hz,map_zero]
  rfl
theorem proper_nonzero_structure_section_isIso
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (s : O X ⟶ O X) (hs : s ≠ 0) : IsIso s := by
  obtain ⟨c,hc,rfl⟩ := proper_nonzero_structure_section_constant p s hs
  apply (end_isIso_iff _).mpr
  rw [endValue_scalarEnd]
  exact (isUnit_iff_ne_zero.mpr hc).map (baseScalars p)
theorem Surface.zero_power_section_everywhere (S : Surface) (L : LineBundle S.scheme)
    (s : GlobalSections S.scheme (modulePow S.scheme L.sheaf 0)) (hs : s ≠ 0) :
    isoOpen s = ⊤ := by
  let : IsIso s := proper_nonzero_structure_section_isIso S.structureMap s hs
  apply top_unique
  intro x hx
  exact (mem_isoOpen_iff s x).mpr ⟨⊤,trivial,inferInstance⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 341: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.LocalContainment
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini MaximalSeshadri.Frames
variable {X Y : Scheme.{0}}
theorem pullback_section_zero_iff_local_coefficient
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (U : X.affineOpens) [Nonempty (I.subschemeι ⁻¹ᵁ U.1).toScheme]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    pullbackSection I.subschemeι s = 0 ↔
      U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) ∈ I.ideal U := by
  let : Algebra ℂ Γ(X,U.1) := (openScalars p U.1).toAlgebra
  let : Algebra ℂ Γ((I.subschemeι ⁻¹ᵁ U.1).toScheme,⊤) :=
    (baseScalars ((I.subschemeι ⁻¹ᵁ U.1).ι ≫ (I.subschemeι ≫ p))).toAlgebra
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame I.subschemeι U.1 e s
  let π := structuralOpenChartMap p I.subschemeι U.1
  let f := U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))
  have hcoeff : π f = coefficient eF
      (restrictSection (I.subschemeι ⁻¹ᵁ U.1).ι (pullbackSection I.subschemeι s)) := by
    rw [he]
    change (I.subschemeι ∣_ U.1).appTop
      (U.1.topIso.inv (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))) = _
    rw [U.1.topIso.hom_inv_id_apply]
  have hker : f ∈ I.ideal U ↔ π f = 0 := by
    rw [← structuralOpenChartMap_ker p I U]
    rfl
  rw [show U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) = f from rfl,
    hker, hcoeff]
  constructor
  · intro h
    rw [h,restrictSection_zero,coefficient_zero]
  · intro h
    apply (L.pullback I.subschemeι).restricted_coefficient_injective
      (I.subschemeι ⁻¹ᵁ U.1).ι eF
    change coefficient eF
      (restrictSection (I.subschemeι ⁻¹ᵁ U.1).ι (pullbackSection I.subschemeι s)) =
      coefficient eF (restrictSection (I.subschemeι ⁻¹ᵁ U.1).ι
        (0 : O I.subscheme ⟶ (Scheme.Modules.pullback I.subschemeι).obj L.sheaf))
    rw [restrictSection_zero,coefficient_zero]
    exact h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 342: OAI.AlgebraicGeometry.Seshadri.Cohomology.CartierExtraction
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}} [IsIntegral X]
theorem extract_power_with_order (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (d n j : ℕ) {σ : Type} [Fintype σ]
    (k : ℂ →+* Γ(X,⊤)) (s : σ → (O X ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (U : X.affineOpens) [Nonempty U.1]
    [Nonempty ((sectionIdeal k s hs v).subschemeι ⁻¹ᵁ U.1).toScheme]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (t : O X ⟶ (L.pow (d+n)).sheaf) (ht : t ≠ 0)
    (ho : (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v))^(j+1) ∣
      affineCoefficient U (localPowerFrame U.1 e (d+n)) t) :
    ∃ q : O X ⟶ (L.pow n).sheaf, q ≠ 0 ∧
      q ≫ sectionMultiply (L.pow d) (L.pow n) (sectionCombination k s v) ≫
        (linePowerAdd L d n).inv = t ∧
      (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v))^j ∣
        affineCoefficient U (localPowerFrame U.1 e n) q := by
  let f := affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v)
  have hf : f ≠ 0 := affineCoefficient_ne_zero (L.pow d) U _ _ hne
  have hv : pullbackSection (sectionIdeal k s hs v).subschemeι t = 0 := by
    apply (pullback_section_zero_iff_local_coefficient p _ (L.pow (d+n)) t U
      (localPowerFrame U.1 e (d+n))).mpr
    rw [sectionIdeal_on_any_frame k s hs v U (localPowerFrame U.1 e d),
      Ideal.mem_span_singleton]
    obtain ⟨b,hb⟩ := ho
    refine ⟨f^j*b,?_⟩
    change affineCoefficient U (localPowerFrame U.1 e (d+n)) t = f*(f^j*b)
    rw [hb]
    change f^(j+1)*b = _
    ring
  obtain ⟨q,hq,-⟩ := divide_by_power_section p L d n k s hs v hne t hv
  refine ⟨q,global_quotient_ne_zero _ t ht q hq,hq,?_⟩
  have he := affineCoefficient_division L U e d n (sectionCombination k s v) q
  rw [hq] at he
  have hd := he.dvd_iff_dvd_right.mpr ho
  change f^(j+1) ∣ f*affineCoefficient U (localPowerFrame U.1 e n) q at hd
  rw [pow_succ'] at hd
  exact (mul_dvd_mul_iff_left hf).mp hd
theorem power_multiple_order_bound (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (d : ℕ) {σ : Type} [Fintype σ]
    (k : ℂ →+* Γ(X,⊤)) (s : σ → (O X ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (U : X.affineOpens) [Nonempty U.1]
    [Nonempty ((sectionIdeal k s hs v).subschemeι ⁻¹ᵁ U.1).toScheme]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hnu : ¬ IsUnit (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v)))
    (m : ℕ) : ∀ t : O X ⟶ (L.pow (d*m)).sheaf, t ≠ 0 →
      ¬ ((affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v))^(m+1) ∣
        affineCoefficient U (localPowerFrame U.1 e (d*m)) t) := by
  induction m with
  | zero =>
    intro t ht hd
    have sectionIsIso : IsIso t := proper_nonzero_structure_section_isIso p t ht
    have hu : IsUnit (affineCoefficient U (localPowerFrame U.1 e (d*0)) t) := by
      apply IsUnit.map U.1.topIso.hom.hom
      apply (end_isIso_iff _).mp
      dsimp only [coefficient,restrictSection]
      exact IsIso.comp_isIso'
        (IsIso.comp_isIso' (Scheme.Modules.restrictUnitIso U.1.ι).isIso_inv
          ((Scheme.Modules.restrictFunctor U.1.ι).map_isIso t))
        (localPowerFrame U.1 e (d*0)).isIso_hom
    simp only [Nat.mul_zero,Nat.zero_add,pow_one] at hd
    exact hnu (isUnit_of_dvd_unit hd hu)
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (d*m) d]
    intro t ht hd
    obtain ⟨q,hq,he,ho⟩ := extract_power_with_order p L d (d*m) (m+1) k s hs v hne U e t ht hd
    exact ih q hq ho
theorem cartier_order_times_degree_le_power (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (d : ℕ) {σ : Type} [Fintype σ]
    (k : ℂ →+* Γ(X,⊤)) (s : σ → (O X ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (U : X.affineOpens) [Nonempty U.1]
    [Nonempty ((sectionIdeal k s hs v).subschemeι ⁻¹ᵁ U.1).toScheme]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hnu : ¬ IsUnit (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v)))
    (a i : ℕ) (t : O X ⟶ (L.pow a).sheaf) (ht : t ≠ 0)
    (ho : (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v))^i ∣
      affineCoefficient U (localPowerFrame U.1 e a) t) : i*d ≤ a := by
  let f := affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v)
  let b := affineCoefficient U (localPowerFrame U.1 e a) t
  let E : ((L.pow a).pow d).sheaf ≅ (L.pow (d*a)).sheaf :=
    linePowerMul L a d ≪≫ eqToIso (congrArg (fun n => modulePow X L.sheaf n) (Nat.mul_comm a d))
  let q : O X ⟶ (L.pow (d*a)).sheaf := powerSection t d ≫ E.hom
  have ha := affineCoefficient_power (L.pow a) U (localPowerFrame U.1 e a) t d
    (localPowerFrame U.1 (localPowerFrame U.1 e a) d)
  have hb := affineCoefficient_iso U (localPowerFrame U.1 (localPowerFrame U.1 e a) d)
    (localPowerFrame U.1 e (d*a)) E (powerSection t d)
  have H : Associated (b^d) (affineCoefficient U (localPowerFrame U.1 e (d*a)) q) := ha.trans hb
  have hq : q ≠ 0 := by
    intro hq
    have hz : affineCoefficient U (localPowerFrame U.1 e (d*a)) q = 0 := by
      rw [hq]
      let frame : (L.pow (d*a)).sheaf.restrict U.1.ι ≅ O U.1.toScheme :=
        localPowerFrame U.1 e (d*a)
      exact (congrArg (fun value => U.1.topIso.hom value)
        ((congrArg (coefficient frame) (restrictSection_zero U.1.ι)).trans
          (coefficient_zero frame))).trans (map_zero U.1.topIso.hom.hom)
    have hn : b ≠ 0 := affineCoefficient_ne_zero (L.pow a) U _ t ht
    exact (pow_ne_zero d hn) (H.eq_zero_iff.mpr hz)
  by_contra hle
  have hlt : a+1 ≤ i*d := by omega
  have hd : f^(i*d) ∣ b^d := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ho d
  have hdiv : f^(a+1) ∣ affineCoefficient U (localPowerFrame U.1 e (d*a)) q :=
    dvd_trans (pow_dvd_pow f hlt) (dvd_trans hd H.dvd)
  exact power_multiple_order_bound p L d k s hs v hne U e hnu a q hq hdiv
theorem small_power_restriction_ne_zero (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (d : ℕ) {σ : Type} [Fintype σ]
    (k : ℂ →+* Γ(X,⊤)) (s : σ → (O X ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (U : X.affineOpens) [Nonempty U.1]
    [Nonempty ((sectionIdeal k s hs v).subschemeι ⁻¹ᵁ U.1).toScheme]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hnu : ¬ IsUnit (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v)))
    (a : ℕ) (ha : a < d) (t : O X ⟶ (L.pow a).sheaf) (ht : t ≠ 0) :
    pullbackSection (sectionIdeal k s hs v).subschemeι t ≠ 0 := by
  intro hv
  have ho := (pullback_section_zero_iff_local_coefficient p _ (L.pow a) t U
    (localPowerFrame U.1 e a)).mp hv
  rw [sectionIdeal_on_any_frame k s hs v U (localPowerFrame U.1 e d),
    Ideal.mem_span_singleton] at ho
  change affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v) ∣
    affineCoefficient U (localPowerFrame U.1 e a) t at ho
  have hb := cartier_order_times_degree_le_power p L d k s hs v hne U e hnu a 1 t ht
    (by simpa only [pow_one] using ho)
  omega
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 343: OAI.AlgebraicGeometry.Seshadri.Divisors.MaximalCartier
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}} [IsIntegral X]
lemma associated_power_step {R : Type*} [CommMonoid R] (f b c z : R) (j : ℕ)
    (h : Associated (f^j*b) c) (h' : Associated (f*c) z) :
    Associated (f^(j+1)*b) z := by
  have H := h.mul_left f
  rw [← mul_assoc,← pow_succ'] at H
  exact H.trans h'
theorem maximal_cartier_extraction (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (d : ℕ) (hd : 0 < d) {σ : Type} [Fintype σ]
    (k : ℂ →+* Γ(X,⊤)) (s : σ → (O X ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (U : X.affineOpens) [Nonempty U.1]
    [Nonempty ((sectionIdeal k s hs v).subschemeι ⁻¹ᵁ U.1).toScheme]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hnu : ¬ IsUnit (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s v)))
    (a : ℕ) (t : O X ⟶ (L.pow a).sheaf) (ht : t ≠ 0) :
    ∃ j n : ℕ, a = j*d+n ∧ ∃ q : O X ⟶ (L.pow n).sheaf, q ≠ 0 ∧
      pullbackSection (sectionIdeal k s hs v).subschemeι q ≠ 0 ∧
      Associated ((affineCoefficient U (localPowerFrame U.1 e d)
        (sectionCombination k s v))^j * affineCoefficient U (localPowerFrame U.1 e n) q)
        (affineCoefficient U (localPowerFrame U.1 e a) t) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hv : pullbackSection (sectionIdeal k s hs v).subschemeι t = 0
    · have hda : d ≤ a := by
        by_contra h
        exact small_power_restriction_ne_zero p L d k s hs v hne U e hnu a
          (by omega) t ht hv
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hda
      obtain ⟨q,hq,-⟩ := divide_by_power_section p L d n k s hs v hne t hv
      have hqn : q ≠ 0 := global_quotient_ne_zero _ t ht q hq
      obtain ⟨j,r,he,z,hz,hzv,hassoc⟩ := ih n (by omega) q hqn
      refine ⟨j+1,r,by rw [he]; ring,z,hz,hzv,?_⟩
      have ha := affineCoefficient_division L U e d n (sectionCombination k s v) q
      rw [hq] at ha
      exact associated_power_step _ _ _ _ j hassoc ha
    · exact ⟨0,a,by simp,t,ht,hv,by simpa only [pow_zero,one_mul] using (Associated.refl
        (affineCoefficient U (localPowerFrame U.1 e a) t))⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 344: OAI.AlgebraicGeometry.Seshadri.Divisors.MaximalCartierIso
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}} [IsIntegral X]
theorem maximal_cartier_extraction_of_iso (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L M : LineBundle X) (d : ℕ) (hd : 0 < d) (E : M.sheaf ≅ (L.pow d).sheaf)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → ℂ)
    (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (U : X.affineOpens) [Nonempty U.1]
    [Nonempty ((sectionIdeal k s hs v).subschemeι ⁻¹ᵁ U.1).toScheme]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (eM : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hnu : ¬ IsUnit (affineCoefficient U eM (sectionCombination k s v)))
    (a : ℕ) (t : O X ⟶ (L.pow a).sheaf) (ht : t ≠ 0)
    (eA : (L.pow a).sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    ∃ j n : ℕ, a = j*d+n ∧ ∃ q : O X ⟶ (L.pow n).sheaf, q ≠ 0 ∧
      pullbackSection (sectionIdeal k s hs v).subschemeι q ≠ 0 ∧
      Associated ((affineCoefficient U eM (sectionCombination k s v))^j *
        affineCoefficient U (localPowerFrame U.1 e n) q) (affineCoefficient U eA t) := by
  let s' := fun i => (Iso.refl (O X)).hom ≫ s i ≫ E.hom
  have hs' := twistedSections_cover (Iso.refl (O X)) E s hs
  have hI := sectionIdeal_twist k (Iso.refl (O X)) E s hs v
  have hc : sectionCombination k s' v = sectionCombination k s v ≫ E.hom := by
    simp only [sectionCombination,s',Iso.refl_hom,Category.id_comp,
      Preadditive.sum_comp,Category.assoc]
  have hn : sectionCombination k s' v ≠ 0 := by
    rw [hc]
    exact fun h => hne ((cancel_mono E.hom).mp (by simpa using h))
  let : IsIntegral (sectionIdeal k s' hs' v).subscheme := by rw [hI]; infer_instance
  let : Nonempty ((sectionIdeal k s' hs' v).subschemeι ⁻¹ᵁ U.1).toScheme := by
    rw [hI]; infer_instance
  have hass : Associated (affineCoefficient U eM (sectionCombination k s v))
      (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s' v)) := by
    have coefficient_eq := congrArg
      (fun globalSection : O X ⟶ (L.pow d).sheaf =>
        affineCoefficient U (localPowerFrame U.1 e d) globalSection) hc
    exact coefficient_eq.symm ▸ affineCoefficient_iso U eM _ E _
  have hnu' : ¬ IsUnit (affineCoefficient U (localPowerFrame U.1 e d) (sectionCombination k s' v)) :=
    fun h => hnu (hass.isUnit_iff.mpr h)
  obtain ⟨j,n,ha,q,hq,hqv,hqass⟩ :=
    maximal_cartier_extraction p L d hd k s' hs' v hn U e hnu' a t ht
  rw [hI] at hqv
  refine ⟨j,n,ha,q,hq,hqv,?_⟩
  exact (((hass.pow_pow (n := j)).mul_right _).trans hqass).trans
    (affineCoefficient_change U _ eA t)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 345: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalAssociated
section
namespace MaximalSeshadri.NodalLocal
noncomputable section
open PowerSeries
lemma bivariateCoeff_unit_ne_zero (u : Bivariate ℂ) (hu : IsUnit u) :
    bivariateCoeff u (0,0) ≠ 0 := by
  simpa only [bivariateCoeff,coeff_zero_eq_constantCoeff_apply,RingHom.comp_apply] using
    (hu.map ((constantCoeff : PowerSeries ℂ →+* ℂ).comp
      (constantCoeff : Bivariate ℂ →+* PowerSeries ℂ))).ne_zero
lemma lexInitial_associated {f g : Bivariate ℂ} (h : Associated f g)
    (t : ℝ) (ht : 0 < t) (e : Exponent) (he : LexInitial (bivariateCoeff f) t e) :
    LexInitial (bivariateCoeff g) t e := by
  obtain ⟨u,hu⟩ := h
  rw [← hu,mul_comm]
  exact lexInitial_unit_mul u f t ht e he (bivariateCoeff_unit_ne_zero u u.isUnit)
theorem nodal_associated_quadrilateral (u f g : Bivariate ℂ) (j : ℕ)
    (d H t k n : ℝ) (hd : 0 < d) (hH : 0 < H) (ht : 0 < t) (hk : 0 < k)
    (hu : IsUnit u) (hx : restrictX ℂ f ≠ 0) (hz : restrictZ ℂ f ≠ 0)
    (hcolength : (Module.finrank ℂ (Bivariate ℂ ⧸ intersectionIdeal ℂ f) : ℝ) ≤ n*d*H)
    (hdegree : n+(j:ℝ)*d=k) (hassoc : Associated ((u*nodeEquation ℂ)^j*f) g)
    (p : Exponent) (hp : LexInitial (bivariateCoeff g) t p) :
    ((p.1:ℝ),(p.2:ℝ)) ∈ nodeQuadrilateral
      (k*(d*H*t/(1+t))) (k*(d*H/(1+t))) (k/d) := by
  have hf : f ≠ 0 := fun h => hx (by rw [h,map_zero])
  have hc : bivariateCoeff f ≠ 0 := by
    intro h
    apply hf
    apply bivariateCoeffEquiv.injective
    change bivariateCoeff f = bivariateCoeff 0
    rw [h]
    funext p
    simp [bivariateCoeff]
  obtain ⟨e,he⟩ := exists_lexInitial _ t ht hc
  exact nodal_factor_quadrilateral u f j d H t k n hd hH ht hk e he
    (bivariateCoeff_unit_ne_zero u hu) hx hz hcolength hdegree p
    (lexInitial_associated hassoc.symm t ht p hp)
end
end MaximalSeshadri.NodalLocal
end
end
section -- MOD 346: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalIdealDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini MaximalSeshadri.Projective MaximalSeshadri.Frames
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
public def IntegralCurve.ofIdeal (S : Surface) (I : S.scheme.IdealSheafData)
    [IsIntegral I.subscheme] (hd : topologicalKrullDim I.subscheme = 1) : IntegralCurve S :=
  ⟨I.subscheme,I.subschemeι,inferInstance,inferInstance,hd⟩
theorem nodal_ideal_branch_sum_le_degree (S : Surface)
    (A : LineBundle S.scheme) (hA : LineBundle.IsAmple S.scheme A)
    (I : S.scheme.IdealSheafData) [IsIntegral I.subscheme]
    (hd : topologicalKrullDim I.subscheme = 1)
    (L : LineBundle S.scheme) (s : O S.scheme ⟶ L.sheaf)
    (U : S.scheme.affineOpens) (y : S.scheme) (hyU : y ∈ U.1) (hyI : y ∈ I.support)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hR : ringKrullDim Γ(S.scheme,U.1) ≤ 2)
    (q : letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
      (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ))
    (hq : ∀ t, AnalyticAt ℂ (fun z => q z t) 0)
    (hjets : letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
          (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (g : Γ(S.scheme,U.1)) (hg0 : g ≠ 0)
    (hI : I.ideal U = Ideal.span {g})
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2)
    (hf : U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) ∉ Ideal.span {g}) :
    letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
    let f := U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))
    (((restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat : ℕ) : ℤ) ≤
      curveDegree S L (IntegralCurve.ofIdeal S I hd) := by
  let : Nonempty U.1 := ⟨⟨y,hyU⟩⟩
  let hgp : (Ideal.span {g}).IsPrime := by
    rw [← hI]
    exact ideal_prime_of_integral_subscheme I U y hyU hyI
  have hy : y ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  obtain ⟨z,hz⟩ := hy
  let : Nonempty (I.subschemeι ⁻¹ᵁ U.1).toScheme :=
    ⟨⟨z,by change I.subschemeι z ∈ U.1; rwa [hz]⟩⟩
  let : Nonempty ((IntegralCurve.ofIdeal S I hd).embedding ⁻¹ᵁ U.1).toScheme :=
    inferInstanceAs (Nonempty (I.subschemeι ⁻¹ᵁ U.1).toScheme)
  have hker : RingHom.ker (I.subschemeι.app U.1).hom = Ideal.span {g} :=
    (I.ker_subschemeι_app U).trans hI
  exact (IntegralCurve.ofIdeal S I hd).nodal_branch_sum_le_degree_on_open
    S A hA L s U e hR q hq hjets g hg0 hker u hu hu0 hg hf
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 347: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalNumericalDegree
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem generated_power_euler_of_iso (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (M : LineBundle S.scheme) (d : ℕ) (e : M.sheaf ≅ (L.pow d).sheaf)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ M.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) (n : ℕ) :
    let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
    eulerCharacteristic S.structureMap 2 (L.pow (n+d)).sheaf -
      eulerCharacteristic S.structureMap 2 (L.pow n).sheaf =
        ((n+d : ℕ) : ℤ)*curveDegree S L C +
          eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) := by
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
    (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  let g : (M.tensor (L.pow n)).sheaf ≅ (L.pow (d+n)).sheaf :=
    moduleTensorIso e (Iso.refl (L.pow n).sheaf) ≪≫ (linePowerAdd L d n).symm
  have H := generated_section_euler_difference S L hL M (L.pow n) k s hs v hne hd
  have e₁ := eulerCharacteristic_iso S.structureMap g 2
  have e₂ := eulerCharacteristic_iso (C.embedding ≫ S.structureMap)
    ((Scheme.Modules.pullback C.embedding).mapIso g) 1
  have e₃ := curveDegree_pow S L hL L C (d+n)
  change eulerCharacteristic S.structureMap 2 (M.tensor (L.pow n)).sheaf =
    eulerCharacteristic S.structureMap 2 (L.pow (d+n)).sheaf at e₁
  change eulerCharacteristic (C.embedding ≫ S.structureMap) 1
      ((Scheme.Modules.pullback C.embedding).obj (M.tensor (L.pow n)).sheaf) =
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1
      ((Scheme.Modules.pullback C.embedding).obj (L.pow (d+n)).sheaf) at e₂
  change eulerCharacteristic S.structureMap 2 (M.tensor (L.pow n)).sheaf -
    eulerCharacteristic S.structureMap 2 (L.pow n).sheaf =
      eulerCharacteristic (C.embedding ≫ S.structureMap) 1
        ((Scheme.Modules.pullback C.embedding).obj (M.tensor (L.pow n)).sheaf) at H
  rw [e₁,e₂] at H
  unfold curveDegree at e₃
  change _ = ((d+n : ℕ) : ℤ)*curveDegree S L C at e₃
  rw [Nat.add_comm d n] at H e₃
  change eulerCharacteristic S.structureMap 2 (L.pow (n+d)).sheaf -
    eulerCharacteristic S.structureMap 2 (L.pow n).sheaf =
      ((n+d : ℕ) : ℤ)*curveDegree S L C +
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme)
  change eulerCharacteristic (C.embedding ≫ S.structureMap) 1
      ((Scheme.Modules.pullback C.embedding).obj (L.pow (n+d)).sheaf) -
    eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme) =
      ((n+d : ℕ) : ℤ)*curveDegree S L C at e₃
  linarith
theorem generated_curveDegree_of_power_iso (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (M : LineBundle S.scheme) (d : ℕ) (e : M.sheaf ≅ (L.pow d).sheaf)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ M.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1) :
    let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
      (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
    curveDegree S L C = (d : ℤ)*selfIntersection S L := by
  let C : IntegralCurve S := ⟨(sectionIdeal k s hs v).subscheme,
    (sectionIdeal k s hs v).subschemeι,inferInstance,inferInstance,hd⟩
  let f (n : ℕ) : ℤ := eulerCharacteristic S.structureMap 2 (L.pow n).sheaf
  apply EulerNumerics.slope_of_quadratic f (selfIntersection S L) _ d _
    ((d : ℤ)*curveDegree S L C + eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (O C.scheme))
  · intro n
    have H := generated_power_euler_of_iso S L hL M d e k s hs v hne hd n
    change f (n+d)-f n = _ at H
    push_cast at H
    linarith
  · intro n
    have H := S.power_euler_quadratic L hL n
    rw [← S.euler_power_one L] at H
    exact H
theorem doublePointQuartic_curveDegree (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (d a : ℕ) {σ : Type} [Fintype σ]
    (k : ℂ →+* Γ(S.scheme,⊤)) (s : Option σ → (O S.scheme ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : QuarticIndex σ → ℂ)
    (hne : sectionCombination k (doublePointQuartics s) v ≠ 0)
    [IsIntegral (doublePointQuarticIdeal k s hs v).subscheme]
    (hd : topologicalKrullDim (doublePointQuarticIdeal k s hs v).subscheme = 1) :
    curveDegree S (L.pow a) (IntegralCurve.ofIdeal S (doublePointQuarticIdeal k s hs v) hd) =
      (a : ℤ)*(d*4)*selfIntersection S L := by
  have hc : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) =
      sectionCombination k (doublePointQuartics s) v := by
    rw [sectionCombination_extend_zero]
    rfl
  have hn : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) ≠ 0 := by rwa [hc]
  have H := @generated_curveDegree_of_power_iso S L hL ((L.pow d).pow 4) (d*4)
    (linePowerMul L d 4) (Option (QuarticIndex σ)) inferInstance k
    (augmentedQuartics s) (augmentedQuartics_cover s hs) (fun j => j.elim 0 v) hn
    (inferInstanceAs (IsIntegral (doublePointQuarticIdeal k s hs v).subscheme)) hd
  rw [curveDegree_pow S L hL]
  change curveDegree S L (IntegralCurve.ofIdeal S (doublePointQuarticIdeal k s hs v) hd) =
    ((d*4 : ℕ) : ℤ)*selfIntersection S L at H
  rw [H]
  push_cast
  ring
end
end MaximalSeshadri.Geometry
end
end
namespace SeshBridge
open AlgebraicGeometry CategoryTheory OAI.MaximalSeshadri.Geometry
public def b3 : Prop := ∀ (S : Surface) (C : IntegralCurve S) (L : LineBundle S.scheme), L.IsAmple →
      0 < curveDegree S L C
end SeshBridge
end OAI
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
-/

namespace OAI
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X Y : Scheme}
theorem closed_local_colength_le (g : X ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X) [IsClosedImmersion f] [IsProper (f ≫ g)] [Finite Y]
    (U : X.affineOpens) (y : Y) (hy : f y ∈ U.1) :
    let _ := structuralStalkAlgebra g (f y)
    let _ : Algebra K Γ(Y,⊤) :=
      ((f ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    Module.finrank K ((X.presheaf.stalk (f y)) ⧸
      ((f.ker.ideal U).map (X.presheaf.germ U.1 (f y) hy).hom)) ≤
      Module.finrank K Γ(Y,⊤) := by
  dsimp only
  let := structuralStalkAlgebra g (f y)
  let := structuralStalkAlgebra (f ≫ g) y
  let : Algebra K Γ(Y,⊤) :=
    ((f ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  rw [(closedStalkQuotientEquiv g f U y hy).toLinearEquiv.finrank_eq]
  exact (proper_finite_stalk_finrank_le (f ≫ g) y).2
end
end MaximalSeshadri.Geometry
end
section -- MOD 348: OAI.AlgebraicGeometry.Seshadri.Interpolation.AllSectionQuadrilateral
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.NodalLocal
open MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.LocalComparison
open scoped Topology
theorem generated_nodal_all_section_quadrilateral (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme)
    (d : ℕ) (hd : 0 < d) (E : M.sheaf ≅ (L.pow d).sheaf)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(S.scheme,⊤))
    (s : σ → (O S.scheme ⟶ M.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    (hDim : topologicalKrullDim (sectionIdeal k s hs v).subscheme = 1)
    (U : S.scheme.affineOpens) (y : S.scheme) (hyU : y ∈ U.1)
    (hyI : y ∈ (sectionIdeal k s hs v).support)
    (eL : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (eM : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hR : ringKrullDim Γ(S.scheme,U.1) ≤ 2) :
    letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
    let g := affineCoefficient U eM (sectionCombination k s v)
    ∀ (q : (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ))
      (hq : ∀ b, AnalyticAt ℂ (fun z => q z b) 0)
      (_ : ∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom) = (RingHom.ker (q 0))^n ∧
        Function.Surjective ((Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom))
      (u : (ℂ × ℂ) → ℂ) (_ : AnalyticAt ℂ u 0) (_ : u 0 ≠ 0)
      (_ : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2) (_ : q 0 g = 0)
      (a : ℕ) (_ : 0 < a) (t : O S.scheme ⟶ (L.pow a).sheaf) (_ : t ≠ 0)
      (eA : (L.pow a).sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (w : ℝ) (_ : 0 < w) (p : Exponent),
      LexInitial (bivariateCoeff (bivariateTaylor q hq (affineCoefficient U eA t))) w p →
      ((p.1:ℝ),(p.2:ℝ)) ∈ nodeQuadrilateral
        ((a:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)*w/(1+w)))
        ((a:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)/(1+w))) ((a:ℝ)/d) := by
  let : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
  let g := affineCoefficient U eM (sectionCombination k s v)
  dsimp only
  intro q hq hjets u hu hu0 hg hg0 a ha t ht eA w hw p hp
  let I := sectionIdeal k s hs v
  let : Nonempty U.1 := ⟨⟨y,hyU⟩⟩
  have hy : y ∈ Set.range I.subschemeι := by rw [I.range_subschemeι]; exact hyI
  obtain ⟨z,hz⟩ := hy
  let : Nonempty (I.subschemeι ⁻¹ᵁ U.1).toScheme :=
    ⟨⟨z,by change I.subschemeι z ∈ U.1; rwa [hz]⟩⟩
  have hIp : I.ideal U = Ideal.span {g} := sectionIdeal_on_any_frame k s hs v U eM
  let : (Ideal.span {g}).IsPrime := by
    rw [← hIp]
    exact ideal_prime_of_integral_subscheme I U y hyU hyI
  have hgn : g ≠ 0 := affineCoefficient_ne_zero M U eM _ hne
  have hnu : ¬ IsUnit g := by
    intro h
    have H := h.map (q 0).toRingHom
    change IsUnit (q 0 (affineCoefficient U eM (sectionCombination k s v))) at H
    rw [hg0] at H
    exact not_isUnit_zero H
  obtain ⟨j,n,han,b,hb,hbv,hassoc⟩ := maximal_cartier_extraction_of_iso
    S.structureMap L M d hd E k s hs v hne U eL eM hnu a t ht eA
  let f := affineCoefficient U (localPowerFrame U.1 eL n) b
  have hf : f ∉ Ideal.span {g} := by
    intro h
    apply hbv
    apply (pullback_section_zero_iff_local_coefficient S.structureMap I (L.pow n) b U
      (localPowerFrame U.1 eL n)).mpr
    rw [hIp]
    exact h
  have hker := nodal_branch_kernels hR q hq (hjets 2).2 g hgn u hu hu0 hg
  have hx : restrictX ℂ (bivariateTaylor q hq f) ≠ 0 := by
    intro h
    apply hf
    rw [← hker.1]
    exact h
  have hz : restrictZ ℂ (bivariateTaylor q hq f) ≠ 0 := by
    intro h
    apply hf
    rw [← hker.2]
    exact h
  have hc := nodal_ideal_branch_sum_le_degree S L hL I hDim (L.pow n) b U y hyU hyI
    (localPowerFrame U.1 eL n) hR q hq hjets g hgn hIp u hu hu0 hg hf
  have hdeg := generated_curveDegree_of_power_iso S L hL M d E k s hs v hne hDim
  change curveDegree S L (IntegralCurve.ofIdeal S I hDim) = (d:ℤ)*selfIntersection S L at hdeg
  rw [curveDegree_pow S L hL,hdeg] at hc
  have hbound : (Module.finrank ℂ (Bivariate ℂ ⧸
      intersectionIdeal ℂ (bivariateTaylor q hq f)) : ℝ) ≤
      (n:ℝ)*(d:ℝ)*(selfIntersection S L:ℝ) := by
    rw [nodal_intersection_colength _ _ hx hz]
    change (((restrictX ℂ (bivariateTaylor q hq f)).order.toNat+
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat : ℕ):ℝ) ≤ _
    dsimp only at hc
    rw [← mul_assoc] at hc
    exact_mod_cast hc
  obtain ⟨u',hu',hg'⟩ := bivariateTaylor_node q hq g u hu hu0 hg
  have hassoc' := hassoc.map (bivariateTaylor q hq).toMonoidHom
  change Associated ((bivariateTaylor q hq) (g^j*f))
    ((bivariateTaylor q hq) (affineCoefficient U eA t)) at hassoc'
  rw [map_mul,map_pow,hg'] at hassoc'
  exact nodal_associated_quadrilateral u' (bivariateTaylor q hq f)
    (bivariateTaylor q hq (affineCoefficient U eA t)) j d (selfIntersection S L) w a n
    (by exact_mod_cast hd) (by exact_mod_cast S.selfIntersection_pos L hL) hw
    (by exact_mod_cast ha) hu' hx hz hbound (by exact_mod_cast (by omega : n+j*d=a))
    hassoc' p hp
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 349: OAI.AlgebraicGeometry.Seshadri.Blowup.HartogsPrincipal
section
noncomputable section
section
namespace MaximalSeshadri.Hartogs
noncomputable section
variable {A : Type*} [CommRing A] [IsDomain A]
lemma regular_pair_pow_left (x y : A) (hx : x ≠ 0)
    (hxy : ∀ a : A, x ∣ y * a → x ∣ a) (n : ℕ) :
    ∀ a : A, x ^ n ∣ y * a → x ^ n ∣ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro a ha
    have hxa : x ∣ a := hxy a ((dvd_pow_self x (Nat.succ_ne_zero n)).trans ha)
    obtain ⟨b, rfl⟩ := hxa
    have hb : x ^ n ∣ y * b := by
      rw [pow_succ, mul_comm (x ^ n) x] at ha
      have hleft : y * (x * b) = x * (y * b) := by ring
      rw [hleft, mul_dvd_mul_iff_left hx] at ha
      exact ha
    obtain ⟨c, hc⟩ := ih b hb
    refine ⟨c, ?_⟩
    rw [hc, pow_succ]
    ring
lemma regular_pair_powers (x y : A) (hx : x ≠ 0)
    (hxy : ∀ a : A, x ∣ y * a → x ∣ a) (n m : ℕ) :
    ∀ a : A, x ^ n ∣ y ^ m * a → x ^ n ∣ a := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro a ha
    apply ih
    apply regular_pair_pow_left x y hx hxy n
    simpa only [pow_succ', mul_assoc] using ha
theorem principal_regular_pair_saturation (x y f a : A) (hx : x ≠ 0)
    (hxy : ∀ b : A, x ∣ y * b → x ∣ b)
    (n m : ℕ) (hn : f ∣ x ^ n * a) (hm : f ∣ y ^ m * a) : f ∣ a := by
  by_cases hf : f = 0
  · subst f
    rw [zero_dvd_iff] at hn ⊢
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hx)
  obtain ⟨b, hb⟩ := hn
  obtain ⟨c, hc⟩ := hm
  have he : y ^ m * b = x ^ n * c := by
    apply mul_left_cancel₀ hf
    calc
      f * (y ^ m * b) = y ^ m * (x ^ n * a) := by rw [hb]; ring
      _ = x ^ n * (y ^ m * a) := by ring
      _ = f * (x ^ n * c) := by rw [hc]; ring
  have hb' : x ^ n ∣ b := regular_pair_powers x y hx hxy n m b ⟨c, he⟩
  obtain ⟨d, hd⟩ := hb'
  refine ⟨d, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero n hx)
  rw [hb, hd]
  ring
theorem principal_quotient_localizations_jointly_injective (x y f : A) (hx : x ≠ 0)
    (hxy : ∀ b : A, x ∣ y * b → x ∣ b) :
    let B := A ⧸ Ideal.span {f}
    let q := Ideal.Quotient.mk (Ideal.span {f})
    Function.Injective ((algebraMap B (Localization.Away (q x))).prod
      (algebraMap B (Localization.Away (q y)))) := by
  dsimp only
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  change (_, _) = (0, 0) at hz
  have hx0 := congrArg Prod.fst hz
  have hy0 := congrArg Prod.snd hz
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span {f}) x)) _ _).mp hx0
  obtain ⟨v, hv⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span {f}) y)) _ _).mp hy0
  obtain ⟨n, hn⟩ := u.property
  obtain ⟨m, hm⟩ := v.property
  rw [← hn] at hu
  dsimp only at hu
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hu
  rw [← hm] at hv
  dsimp only at hv
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hv
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (principal_regular_pair_saturation x y f a hx hxy n m hu hv))
end
end MaximalSeshadri.Hartogs
end
end
end
end
section -- MOD 350: OAI.AlgebraicGeometry.Seshadri.Blowup.HartogsScheme
section
noncomputable section
section
namespace MaximalSeshadri.Hartogs
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
lemma spec_restriction_algebraMap {B : CommRingCat}
    {U V : (Spec B).Opens} (h : U ≤ V) (b : B) :
    (Spec B).presheaf.map (homOfLE h).op
        (algebraMap B Γ(Spec B, V) b) =
      algebraMap B Γ(Spec B, U) b := by
  simp only [IsAffineOpen.algebraMap_Spec_obj, CommRingCat.hom_comp, RingHom.comp_apply]
  change ((Scheme.ΓSpecIso B).inv ≫
    (Spec B).presheaf.map (homOfLE le_top).op ≫
      (Spec B).presheaf.map (homOfLE h).op) b = _
  rw [← CategoryTheory.Functor.map_comp]
  rfl
theorem sections_injective_of_joint_localizations {B : CommRingCat}
    (x y : B)
    (hinj : Function.Injective ((algebraMap B (Localization.Away x)).prod
      (algebraMap B (Localization.Away y))))
    (U : (Spec B).Opens)
    (hx : PrimeSpectrum.basicOpen x ≤ U) (hy : PrimeSpectrum.basicOpen y ≤ U) :
    Function.Injective (algebraMap B Γ(Spec B, U)) := by
  let (element : B) : Algebra B Γ(Spec B, PrimeSpectrum.basicOpen element) := by
    exact StructureSheaf.openAlgebra B (Opposite.op (PrimeSpectrum.basicOpen element))
  let (element : B) : IsLocalization.Away element
      Γ(Spec B, PrimeSpectrum.basicOpen element) := by
    exact StructureSheaf.IsLocalization.to_basicOpen B element
  rw [injective_iff_map_eq_zero]
  intro b hb
  apply hinj
  apply Prod.ext
  · have hzero : algebraMap B Γ(Spec B, PrimeSpectrum.basicOpen x) b = 0 := by
      exact (spec_restriction_algebraMap hx b).symm.trans (by rw [hb, map_zero])
    have hh := congrArg (IsLocalization.algEquiv (Submonoid.powers x)
      Γ(Spec B, PrimeSpectrum.basicOpen x) (Localization.Away x)) hzero
    change algebraMap B (Localization.Away x) b = algebraMap B (Localization.Away x) 0
    rw [map_zero]
    simpa only [AlgEquiv.commutes, map_zero] using hh
  · have hzero : algebraMap B Γ(Spec B, PrimeSpectrum.basicOpen y) b = 0 := by
      exact (spec_restriction_algebraMap hy b).symm.trans (by rw [hb, map_zero])
    have hh := congrArg (IsLocalization.algEquiv (Submonoid.powers y)
      Γ(Spec B, PrimeSpectrum.basicOpen y) (Localization.Away y)) hzero
    change algebraMap B (Localization.Away y) b = algebraMap B (Localization.Away y) 0
    rw [map_zero]
    simpa only [AlgEquiv.commutes, map_zero] using hh
theorem nonempty_of_joint_localizations {B : CommRingCat} [Nontrivial B]
    (x y : B)
    (hinj : Function.Injective ((algebraMap B (Localization.Away x)).prod
      (algebraMap B (Localization.Away y))))
    (U : (Spec B).Opens)
    (hx : PrimeSpectrum.basicOpen x ≤ U) (hy : PrimeSpectrum.basicOpen y ≤ U) :
    Nonempty U := by
  have hi := sections_injective_of_joint_localizations x y hinj U hx hy
  let : Nontrivial Γ(Spec B, U) := hi.nontrivial
  have hUne : Nonempty U := by
    by_contra h
    let : IsEmpty U := not_nonempty_iff.mp h
    let : Subsingleton Γ(U.toScheme, ⊤) := inferInstance
    let : Subsingleton Γ(Spec B, U) :=
      U.topIso.commRingCatIsoToRingEquiv.symm.injective.subsingleton
    exact (zero_ne_one : (0 : Γ(Spec B, U)) ≠ 1) (Subsingleton.elim _ _)
  exact hUne
theorem domain_of_detecting_preintegral_open {B : CommRingCat} [Nontrivial B]
    (x y : B)
    (hinj : Function.Injective ((algebraMap B (Localization.Away x)).prod
      (algebraMap B (Localization.Away y))))
    (U : (Spec B).Opens)
    (hx : PrimeSpectrum.basicOpen x ≤ U) (hy : PrimeSpectrum.basicOpen y ≤ U)
    [IsReduced U.toScheme] [PreirreducibleSpace U] : IsDomain B := by
  have hi := sections_injective_of_joint_localizations x y hinj U hx hy
  have hUne := nonempty_of_joint_localizations x y hinj U hx hy
  let := hUne
  let : IrreducibleSpace U := { toPreirreducibleSpace := inferInstance, toNonempty := hUne }
  let : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let : IsDomain Γ(Spec B, U) :=
    U.topIso.commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  exact Function.Injective.isDomain (algebraMap B Γ(Spec B, U)) hi
theorem principal_quotient_domain_of_preintegral_open
    {A : Type} [CommRing A] [IsDomain A] (x y f : A) (hx : x ≠ 0)
    (hxy : ∀ b : A, x ∣ y * b → x ∣ b)
    [Nontrivial (A ⧸ Ideal.span {f})]
    (U : (Spec (CommRingCat.of (A ⧸ Ideal.span {f}))).Opens)
    (hUx : PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {f}) x) ≤ U)
    (hUy : PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {f}) y) ≤ U)
    [IsReduced U.toScheme] [PreirreducibleSpace U] :
    IsDomain (A ⧸ Ideal.span {f}) :=
  domain_of_detecting_preintegral_open _ _
    (principal_quotient_localizations_jointly_injective x y f hx hxy) U hUx hUy
end
end MaximalSeshadri.Hartogs
end
end
end
end
section -- MOD 351: OAI.AlgebraicGeometry.Seshadri.Cohomology.IntegralExtension
section
noncomputable section
section
namespace MaximalSeshadri.Hartogs
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open CategoryTheory.Limits
theorem integral_of_affine_extension {X : Scheme} (U : X.Opens)
    [IsIntegral U.toScheme] (B : CommRingCat) (f : Spec B ⟶ X) [IsOpenImmersion f]
    (hcover : U ⊔ f.opensRange = ⊤)
    (hB : Nontrivial B → IsDomain B)
    (hne : Nontrivial B → Nonempty (f ⁻¹ᵁ U)) : IsIntegral X := by
  classical
  by_cases hb : Nontrivial B
  · let := hb
    let : IsDomain B := hB hb
    let : IsIntegral (Spec B) := (affine_isIntegral_iff B).mpr inferInstance
    let C : X.OpenCover := .mkOfCovers Bool
      (fun b => if b then Spec B else U.toScheme)
      (fun b => by cases b; exact U.ι; exact f)
      (by
        intro x
        have hx : x ∈ U ⊔ f.opensRange := hcover.ge (Set.mem_univ x)
        rcases hx with hx | hx
        · exact ⟨false, ⟨x, hx⟩, rfl⟩
        · obtain ⟨y, hy⟩ := hx
          exact ⟨true, y, hy⟩)
      (by intro b; cases b <;> dsimp <;> infer_instance)
    let : ∀ i, IsIntegral (C.X i) := fun i => by
      cases i with
      | false => change IsIntegral U.toScheme; infer_instance
      | true => change IsIntegral (Spec B); infer_instance
    apply BertiniIntegral.integral_of_integral_open_cover C false
    intro i
    cases i with
    | false =>
      obtain ⟨x⟩ := (inferInstance : Nonempty U.toScheme)
      exact ⟨U.ι x, ⟨x, rfl⟩, ⟨x, rfl⟩⟩
    | true =>
      obtain ⟨x⟩ := hne hb
      exact ⟨f x.1, ⟨⟨f x.1, x.2⟩, rfl⟩, ⟨x.1, rfl⟩⟩
  · let : Subsingleton B := not_nontrivial_iff_subsingleton.mp hb
    let : IsEmpty (Spec B) := by
      change IsEmpty (PrimeSpectrum B)
      infer_instance
    have hU : U = ⊤ := by
      rw [← hcover]
      symm
      apply sup_eq_left.mpr
      rintro x ⟨y, rfl⟩
      exact isEmptyElim y
    let e : U.toScheme ≅ X :=
      eqToIso (congrArg Scheme.Opens.toScheme hU) ≪≫ Scheme.topIso X
    exact IsIntegral.of_isIso e.hom
theorem integral_of_principal_extension {X : Scheme} (V : X.Opens)
    [IsIntegral V.toScheme] {A : Type} [CommRing A] [IsDomain A]
    (I : Ideal A) (r : A) (hI : I = Ideal.span {r})
    (x y : A) (hx : x ≠ 0) (hxy : ∀ a : A, x ∣ y * a → x ∣ a)
    (f : Spec (CommRingCat.of (A ⧸ I)) ⟶ X) [IsOpenImmersion f]
    (hcover : V ⊔ f.opensRange = ⊤)
    (hVx : PrimeSpectrum.basicOpen (Ideal.Quotient.mk I x) ≤ f ⁻¹ᵁ V)
    (hVy : PrimeSpectrum.basicOpen (Ideal.Quotient.mk I y) ≤ f ⁻¹ᵁ V) : IsIntegral X := by
  have hi : Function.Injective ((algebraMap (A ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I x))).prod
        (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I y)))) := by
    subst I
    exact principal_quotient_localizations_jointly_injective x y r hx hxy
  let W := f ⁻¹ᵁ V
  let : IsReduced W.toScheme := isReduced_of_isOpenImmersion (f ∣_ V)
  let : PreirreducibleSpace W := (f ∣_ V).isOpenEmbedding.preirreducibleSpace
  apply integral_of_affine_extension V (CommRingCat.of (A ⧸ I)) f hcover
  · intro hB
    let := hB
    exact domain_of_detecting_preintegral_open _ _ hi W hVx hVy
  · intro hB
    let := hB
    exact nonempty_of_joint_localizations _ _ hi W hVx hVy
def restrictedIdealOpenIso {X : Scheme} (J : X.IdealSheafData) (V : X.Opens) :
    (J.comap V.ι).subscheme ≅ (J.subschemeι ⁻¹ᵁ V).toScheme := by
  let f := (J.comapIso V.ι).hom ≫ pullback.snd V.ι J.subschemeι
  have hf : f.opensRange = J.subschemeι ⁻¹ᵁ V := by
    dsimp [f]
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    rw [Scheme.Hom.opensRange_pullbackSnd]
    simp
  have hset : Set.range f = (J.subschemeι ⁻¹ᵁ V : Set J.subscheme) := congrArg SetLike.coe hf
  exact IsOpenImmersion.isoOfRangeEq f (J.subschemeι ⁻¹ᵁ V).ι
    (by simpa only [Scheme.Opens.range_ι] using hset)
end
end MaximalSeshadri.Hartogs
end
end
end
end
section -- MOD 352: OAI.AlgebraicGeometry.Seshadri.Cohomology.IntegralIdealExtension
section
noncomputable section
section
namespace MaximalSeshadri.Hartogs
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
lemma subscheme_chart_preimage_basicOpen {X : Scheme.{0}} (J : X.IdealSheafData)
    (U : X.affineOpens) (x : Γ(X, U.1)) :
    (J.subschemeCover.f U ≫ J.subschemeι) ⁻¹ᵁ X.basicOpen x =
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk (J.ideal U) x) := by
  rw [J.subschemeCover_map_subschemeι, J.glueDataObjι_ι]
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal U))) ≫
    U.2.fromSpec) ⁻¹ᵁ X.basicOpen x =
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk (J.ideal U) x)
  rw [Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_basicOpen]
  rfl
theorem integral_ideal_of_regular_chart {X : Scheme.{0}} [IsIntegral X]
    (J : X.IdealSheafData) (V : X.Opens) [IsIntegral (J.comap V.ι).subscheme]
    (U : X.affineOpens) [Nonempty U.1] (hcover : V ⊔ U.1 = ⊤)
    (r : Γ(X, U.1)) (hr : J.ideal U = Ideal.span {r})
    (x y : Γ(X, U.1)) (hx : x ≠ 0)
    (hxy : ∀ a, x ∣ y * a → x ∣ a)
    (hVx : X.basicOpen x ≤ V) (hVy : X.basicOpen y ≤ V) :
    IsIntegral J.subscheme := by
  let V' := J.subschemeι ⁻¹ᵁ V
  let e := restrictedIdealOpenIso J V
  let : IsIntegral V'.toScheme := IsIntegral.of_isIso e.hom
  refine @integral_of_principal_extension _ V' _ Γ(X, U.1) _ _
    (J.ideal U) r hr x y hx hxy (J.subschemeCover.f U)
    (J.subschemeCover.map_prop U) ?_ ?_ ?_
  · refine (congrArg (V' ⊔ ·) (J.opensRange_subschemeCover_map U)).trans ?_
    change (J.subschemeι ⁻¹ᵁ V) ⊔ (J.subschemeι ⁻¹ᵁ U.1) = ⊤
    rw [← Scheme.Hom.preimage_sup, hcover, Scheme.Hom.preimage_top]
  · rw [← subscheme_chart_preimage_basicOpen J U x, Scheme.Hom.comp_preimage]
    exact (J.subschemeCover.f U).preimage_mono (J.subschemeι.preimage_mono hVx)
  · rw [← subscheme_chart_preimage_basicOpen J U y, Scheme.Hom.comp_preimage]
    exact (J.subschemeCover.f U).preimage_mono (J.subschemeι.preimage_mono hVy)
end
end MaximalSeshadri.Hartogs
end
end
end
end
section -- MOD 353: OAI.AlgebraicGeometry.Seshadri.Geometry.EtaleRegularPair
section
noncomputable section
section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.BertiniIntegral MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma basicOpen_neg {X : Scheme} {U : X.Opens} (r : Γ(X, U)) :
    X.basicOpen (-r) = X.basicOpen r := by
  apply SetLike.ext
  intro x
  rw [Scheme.mem_basicOpen'', Scheme.mem_basicOpen'']
  simp only [map_neg, IsUnit.neg_iff]
lemma etale_coordinates_regular_pair {K A ι : Type} [Field K] [CommRing A]
    (k : K →+* A) (v : ι → A) (hv : (MvPolynomial.eval₂Hom k v).Etale)
    (i j : ι) (hij : i ≠ j) :
    IsSMulRegular A (v i) ∧ ∀ a : A, v i ∣ v j * a → v i ∣ a := by
  let : Algebra (MvPolynomial ι K) A := (MvPolynomial.eval₂Hom k v).toAlgebra
  let : Algebra.Etale (MvPolynomial ι K) A := hv
  let : Module.Flat (MvPolynomial ι K) A := inferInstance
  have hab : ∀ p : MvPolynomial ι K,
      MvPolynomial.X i ∣ MvPolynomial.X j * p → MvPolynomial.X i ∣ p := by
    intro p hp
    exact (MvPolynomial.X_dvd_mul_iff.mp hp).resolve_left (by simpa using hij)
  have h := flat_regular_pair (S := A) (MvPolynomial.X i) (MvPolynomial.X j)
    (show IsSMulRegular (MvPolynomial ι K) (MvPolynomial.X i) from
      MvPolynomial.isRegular_X.left) hab
  simpa only [RingHom.algebraMap_toAlgebra, MvPolynomial.eval₂Hom_X'] using h
lemma sectionsMorphism_coordinate_preimage {K σ : Type} [Field K] [Fintype σ]
    {X : Scheme} {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : X.affineOpens) (i j : Option σ)
    (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X i)
        (poly_X_mem i) (by decide) = U.2.fromSpec ≫ sectionsMorphism k s hs) :
    U.2.fromSpec ⁻¹ᵁ SectionOpens.isoOpen (s j) =
      PrimeSpectrum.basicOpen (φ (chartCoordinate i j)) := by
  classical
  have h := hyperplane_affine_preimage (sectionsMorphism k s hs) U i φ hφ (Pi.single j 1)
  rw [linearEquation_single, MvPolynomial.C_1, one_mul, sectionsMorphism_preimage] at h
  convert h using 1
  simp [Pi.single_apply]
lemma chart_coordinate_basicOpen_le {K σ : Type} [Field K] [Fintype σ]
    {X : Scheme} {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : X.affineOpens) (i j : Option σ)
    (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X i)
        (poly_X_mem i) (by decide) = U.2.fromSpec ≫ sectionsMorphism k s hs) :
    X.basicOpen (φ (chartCoordinate i j)) ≤ SectionOpens.isoOpen (s j) := by
  intro x hx
  have hxU := (X.basicOpen_le (φ (chartCoordinate i j))) hx
  obtain ⟨p, rfl⟩ := (U.2.range_fromSpec ▸ hxU : x ∈ Set.range U.2.fromSpec)
  have hp : p ∈ PrimeSpectrum.basicOpen (φ (chartCoordinate i j)) := by
    rwa [← U.2.fromSpec_preimage_basicOpen]
  rwa [← sectionsMorphism_coordinate_preimage k s hs U i j φ hφ] at hp
theorem exists_centered_regular_pair {K σ : Type} [Field K] [Fintype σ]
    {X : Scheme} [IsIntegral X] {M : X.Modules}
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (hbase : sectionsMorphism k s hs ≫ projectiveToSpec = g)
    (p : X) (hp : p ∈ SectionOpens.isoOpen (s none)) :
    ∃ U : X.affineOpens, p ∈ U.1 ∧ U.1 ≤ SectionOpens.isoOpen (s none) ∧
      ∃ x y : Γ(X, U.1), x ≠ 0 ∧
        (∀ a : Γ(X, U.1), x ∣ y * a → x ∣ a) ∧
        X.basicOpen x ≤ centeredOpen s ∧ X.basicOpen y ≤ centeredOpen s := by
  classical
  obtain ⟨C, hpC, hCU, hcoord⟩ := exists_etale_projective_chart g
    (sectionsMorphism k s hs) hbase none (SectionOpens.isoOpen (s none)) p hp
      (by rwa [← sectionsMorphism_preimage k s hs none] at hp)
  let : Nonempty C.U.1 := C.nonempty
  let : Finite C.κ := C.finite
  let : Fintype C.κ := Fintype.ofFinite _
  have hcard : Fintype.card C.κ = 2 := by rw [← Nat.card_eq_fintype_card]; exact C.card
  let : Nontrivial C.κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne C.κ
  have hr := etale_coordinates_regular_pair (openScalars g C.U.1)
    (fun a => -C.φ (chartCoordinate C.coord (C.a a).1)) C.etale i j hij
  refine ⟨C.U, hpC, hCU, _, _, ?_, hr.2, ?_, ?_⟩
  · intro hz
    apply one_ne_zero (α := Γ(X, C.U.1))
    apply hr.1
    simp only [hz, smul_eq_mul, zero_mul]
  · rw [basicOpen_neg]
    have hc := (chart_coordinate_basicOpen_le k s hs C.U C.coord (C.a i).1 C.φ C.factor)
    apply hc.trans
    have hne : (C.a i).1 ≠ none := by simpa only [hcoord] using (C.a i).2
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
    rw [ha]
    exact le_iSup (fun a => SectionOpens.isoOpen (s (some a))) a
  · rw [basicOpen_neg]
    have hc := (chart_coordinate_basicOpen_le k s hs C.U C.coord (C.a j).1 C.φ C.factor)
    apply hc.trans
    have hne : (C.a j).1 ≠ none := by simpa only [hcoord] using (C.a j).2
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
    rw [ha]
    exact le_iSup (fun a => SectionOpens.isoOpen (s (some a))) a
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
end
section -- MOD 354: OAI.AlgebraicGeometry.Seshadri.Projective.AmpleBertini
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.BertiniIntegral
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_embedding_option (S : Surface) (L : LineBundle S.scheme)
    (hL : LineBundle.IsAmple S.scheme L) :
    ∃ e : ℕ, 0 < e ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf e),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs) := by
  classical
  obtain ⟨e, he, N, s, hs, hc⟩ := S.ample_embedding_fin L hL
  let f : Option (Fin N) ≃ Fin (N+1) := (finSuccEquiv N).symm
  have ht : (⨆ i, SectionOpens.isoOpen (s (f i))) = ⊤ :=
    (f.iSup_comp (g := fun j => SectionOpens.isoOpen (s j))).trans hs
  exact ⟨e, he, N, s ∘ f, ht, sectionsMorphism_reindex_closed _ s hs f ht⟩
theorem Surface.ample_smooth_integral_hyperplane (S : Surface) (L : LineBundle S.scheme)
    (hL : LineBundle.IsAmple S.scheme L) :
    ∃ e : ℕ, 0 < e ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf e),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
        let h := sectionsMorphism
          (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs
        IsClosedImmersion h ∧ ∀ q : MvPolynomial (Option (Fin N)) ℂ, q ≠ 0 →
          ∃ t : Option (Fin N) → ℂ, MvPolynomial.aeval t q ≠ 0 ∧
            IsIntegral (projectiveHyperplane h t).subscheme ∧
            Smooth ((projectiveHyperplane h t).subschemeι ≫ S.structureMap) := by
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨e, he, N, s, hs, hc⟩ := S.ample_embedding_option L hL
  refine ⟨e, he, N, s, hs, hc, ?_⟩
  intro q hq
  apply MaximalSeshadri.ProjectiveBertini.exists_smooth_integral_projective_hyperplane
    S.scheme S.structureMap _ ?_ q hq
  change _ ≫ projectiveBase = _
  exact (sectionsMorphism_over _ s hs).trans (toSpec_scalarMap S.structureMap)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 355: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.PointIdealGenerators
section
noncomputable section
section
namespace MaximalSeshadri.PointCoordinates
noncomputable section
open MvPolynomial
theorem ker_eq_span_centered {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (a : ι → R) (ha : Function.Surjective (MvPolynomial.aeval (R := K) a))
    (p : R →ₐ[K] K) :
    RingHom.ker p.toRingHom = Ideal.span (Set.range fun i => a i - algebraMap K R (p (a i))) := by
  let J : Ideal R := Ideal.span (Set.range fun i => a i - algebraMap K R (p (a i)))
  have hJ : J ≤ RingHom.ker p.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp
  have he : (Ideal.Quotient.mk J).comp (MvPolynomial.aeval (R := K) a).toRingHom =
      ((algebraMap K (R ⧸ J)).comp p.toRingHom).comp
        (MvPolynomial.aeval (R := K) a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X]
      have hh : a i - algebraMap K R (p (a i)) ∈ J :=
        Ideal.subset_span (Set.mem_range_self i)
      have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hh
      rw [map_sub, sub_eq_zero] at hz
      exact hz
  apply le_antisymm ?_ hJ
  intro r hr
  obtain ⟨f, rfl⟩ := ha r
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hh := RingHom.congr_fun he f
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (show p ((MvPolynomial.aeval a) f) = 0 from hr), map_zero] using hh
end
end MaximalSeshadri.PointCoordinates
end
end
end
end
section -- MOD 356: OAI.AlgebraicGeometry.Seshadri.Configurations.AffineCenter
section
noncomputable section
section
namespace MaximalSeshadri.PointCoordinates
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
variable {K : Type} [Field K] {X : Scheme} [IsAffine X]
def affinePointMorphism (p : Γ(X, ⊤) →+* K) : Spec (CommRingCat.of K) ⟶ X :=
  Spec.map (CommRingCat.ofHom p) ≫ X.isoSpec.inv
def affineCenter (p : Γ(X, ⊤) →+* K) : X :=
  X.isoSpec.inv ⟨RingHom.ker p, RingHom.ker_isPrime p⟩
lemma affineCenter_eq_rational (p : Γ(X, ⊤) →+* K) :
    affineCenter p = affinePointMorphism p (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) := rfl
lemma isoSpec_affineCenter (p : Γ(X, ⊤) →+* K) :
    X.isoSpec.hom (affineCenter p) = ⟨RingHom.ker p, RingHom.ker_isPrime p⟩ := by
  change (X.isoSpec.inv ≫ X.isoSpec.hom) _ = _
  rw [Iso.inv_hom_id]
  rfl
theorem affine_center_cutout [Algebra K Γ(X, ⊤)] {ι : Type}
    (a : ι → Γ(X, ⊤)) (ha : Function.Surjective (MvPolynomial.aeval (R := K) a))
    (p : Γ(X, ⊤) →ₐ[K] K) (x : X) :
    (x ∉ (⨆ i, X.basicOpen (a i - algebraMap K Γ(X, ⊤) (p (a i))) : X.Opens)) ↔
      x = affineCenter p.toRingHom := by
  have hker := ker_eq_span_centered a ha p
  have hm : (RingHom.ker p.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective p (fun c => ⟨algebraMap K Γ(X, ⊤) c, p.commutes c⟩)
  constructor
  · intro hx
    have hle : RingHom.ker p.toRingHom ≤ (X.isoSpec.hom x).asIdeal := by
      rw [hker]
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hh : x ∉ X.basicOpen (a i - algebraMap K Γ(X, ⊤) (p (a i))) :=
        fun hi => hx (Opens.mem_iSup.mpr ⟨i, hi⟩)
      rw [← X.map_PrimeSpectrum_basicOpen_of_affine] at hh
      exact not_not.mp hh
    have hp : X.isoSpec.hom x = (⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime p⟩ : PrimeSpectrum Γ(X, ⊤)) :=
      PrimeSpectrum.ext (hm.eq_of_le (X.isoSpec.hom x).isPrime.ne_top hle).symm
    have he := congrArg (fun z => X.isoSpec.inv z) hp
    change (X.isoSpec.hom ≫ X.isoSpec.inv) x = affineCenter p.toRingHom at he
    rwa [Iso.hom_inv_id] at he
  · rintro rfl hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    rw [← X.map_PrimeSpectrum_basicOpen_of_affine] at hi
    change a i - algebraMap K Γ(X, ⊤) (p (a i)) ∉
      (X.isoSpec.hom (affineCenter p.toRingHom)).asIdeal at hi
    rw [isoSpec_affineCenter] at hi
    exact hi (by simp)
end
end MaximalSeshadri.PointCoordinates
end
end
end
end
section -- MOD 357: OAI.AlgebraicGeometry.Seshadri.Configurations.GlobalCenter
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.PointCoordinates
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme}
theorem centeredOpen_complement_singleton {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (p : Γ((SectionOpens.isoOpen (s none)).toScheme, ⊤) →+* K)
    (hp : p.comp ((SectionOpens.isoOpen (s none)).ι.appTop.hom.comp k) = RingHom.id K) :
    let U := SectionOpens.isoOpen (s none)
    let a := fun i => coefficient (sectionFrame (s none)) (restrictSection U.ι (s i))
    let t := shiftedSections k s (fun i => -p (a (some i)))
    ∃ y : X, ∀ x : X, x ∉ centeredOpen t ↔ x = y := by
  let U := SectionOpens.isoOpen (s none)
  let a := fun i => coefficient (sectionFrame (s none)) (restrictSection U.ι (s i))
  let kU := U.ι.appTop.hom.comp k
  let t := shiftedSections k s (fun i => -p (a (some i)))
  obtain ⟨hUa, hgen⟩ := sectionsMorphism_chart_generators k s hs none
  let : IsAffine U.toScheme := hUa
  let : Algebra K Γ(U.toScheme, ⊤) := kU.toAlgebra
  let p' : Γ(U.toScheme, ⊤) →ₐ[K] K :=
    { p with commutes' := fun c => RingHom.congr_fun hp c }
  have ha : Function.Surjective (MvPolynomial.aeval (R := K) a) := hgen
  have hnorm : a none = 1 := sectionFrame_normalized _
  have ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤ := shiftedSections_cover k s hs _
  have heq : U.ι ⁻¹ᵁ centeredOpen t =
      ⨆ i, U.toScheme.basicOpen (a i - algebraMap K Γ(U.toScheme, ⊤) (p' (a i))) := by
    rw [iSup_option]
    simp only [hnorm, map_one, sub_self, Scheme.basicOpen_zero, bot_sup_eq]
    unfold centeredOpen
    rw [Scheme.Hom.preimage_iSup]
    congr 1
    funext i
    rw [preimage_isoOpen _ U.ι (sectionFrame (s none)), coefficient_shiftedSections]
    simp only [shiftedVariable, map_add, eval₂Hom_X', map_mul, eval₂Hom_C]
    change U.toScheme.basicOpen (a (some i) + kU (-p (a (some i))) * a none) = _
    simp only [hnorm, mul_one, map_neg, sub_eq_add_neg]
    rfl
  let y : X := U.ι (affineCenter p)
  refine ⟨y, fun x => ?_⟩
  constructor
  · intro hx
    have hxU : x ∈ U := by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (ht.ge (Set.mem_univ x))
      cases j with
      | none => simpa only [t, shiftedSections_none] using hj
      | some i => exact False.elim (hx (Opens.mem_iSup.mpr ⟨i, hj⟩))
    have hx' : (⟨x, hxU⟩ : U) ∉ U.ι ⁻¹ᵁ centeredOpen t := hx
    rw [heq] at hx'
    have hh := (affine_center_cutout a ha p' (⟨x, hxU⟩ : U)).mp hx'
    exact congrArg U.ι hh
  · rintro rfl hx
    have hh : affineCenter p ∈ U.ι ⁻¹ᵁ centeredOpen t := hx
    rw [heq] at hh
    exact ((affine_center_cutout a ha p' (affineCenter p)).mpr rfl) hh
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 358: OAI.AlgebraicGeometry.Seshadri.Projective.CenteredEmbedding
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme}
omit [Fintype σ] in
lemma embedding_reindex_nonempty [IsIntegral X] {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] :
    ∃ t : Option σ → (O X ⟶ M), ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
      IsClosedImmersion (sectionsMorphism k t ht) ∧
      (SectionOpens.isoOpen (t none) : Set X).Nonempty := by
  classical
  let x : X := Classical.ofNonempty
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hs.ge (Set.mem_univ x))
  let e : Option σ ≃ Option σ := Equiv.swap none i
  let ht := sections_cover_reindex s hs e
  refine ⟨s ∘ e, ht, sectionsMorphism_reindex_closed k s hs e ht, x, ?_⟩
  change x ∈ SectionOpens.isoOpen (s (e none))
  simpa only [e, Equiv.swap_apply_left] using hi
lemma exists_centered_embedding [IsIntegral X] [IsAlgClosed K] {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] :
    ∃ t : Option σ → (O X ⟶ M), ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
      IsClosedImmersion (sectionsMorphism k t ht) ∧
      ∃ y : X, ∀ x : X, x ∉ centeredOpen t ↔ x = y := by
  obtain ⟨s, hs, hcl, h₀⟩ := embedding_reindex_nonempty k s hs
  have := hcl
  let U := SectionOpens.isoOpen (s none)
  let kU := U.ι.appTop.hom.comp k
  let a := fun i => coefficient (sectionFrame (s none)) (restrictSection U.ι (s i))
  obtain ⟨hUa, hgen⟩ := sectionsMorphism_chart_generators k s hs none
  have : IsAffine U.toScheme := hUa
  let : Nonempty U := ⟨⟨h₀.choose, h₀.choose_spec⟩⟩
  let : Algebra K Γ(U.toScheme, ⊤) := kU.toAlgebra
  have ha : Function.Surjective (MvPolynomial.aeval (R := K) a) := hgen
  have : Algebra.FiniteType K Γ(U.toScheme, ⊤) := Algebra.FiniteType.of_surjective
    (MvPolynomial.aeval (R := K) a) ha
  obtain ⟨p⟩ := exists_point_finite_type (K := K) (R := Γ(U.toScheme, ⊤))
  let t := shiftedSections k s (fun i => -p (a (some i)))
  let ht := shiftedSections_cover k s hs (fun i => -p (a (some i)))
  have hp : p.toRingHom.comp kU = RingHom.id K := p.comp_algebraMap
  obtain ⟨y, hy⟩ := centeredOpen_complement_singleton k s hs p.toRingHom hp
  exact ⟨t, ht, shiftedSections_closed k s hs h₀ _, y, hy⟩
omit [Fintype σ] in
lemma centeredOpen_nonempty_of_singleton [IsIntegral X] [IsAlgClosed K] [Uncountable K]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    {M : X.Modules} (s : Option σ → (O X ⟶ M)) (y : X)
    (hy : ∀ x : X, x ∉ centeredOpen s ↔ x = y) :
    (centeredOpen s : Set X).Nonempty := by
  by_contra h
  apply smooth_scheme_uncountable_rational_points g 2 (by decide)
  apply (Set.countable_singleton y).mono
  rintro x ⟨p, rfl⟩
  exact (hy _).mp (fun hx => h ⟨_, hx⟩)
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 359: OAI.AlgebraicGeometry.Seshadri.Projective.SurfaceQuartic
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_quartic_smooth_integral_away (S : Surface)
    (L : LineBundle S.scheme) (hL : LineBundle.IsAmple S.scheme L) :
    ∃ d : ℕ, 0 < d ∧ ∃ N n : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf d),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ e : Option (Fin n) ≃ QuarticIndex (Fin N), ∃ y : S.scheme,
        (∀ x : S.scheme, x ∉ centeredOpen s ↔ x = y) ∧
        IsClosedImmersion (sectionsMorphism
          (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs) ∧
        ∀ P : MvPolynomial (Option (Fin n)) ℂ, P ≠ 0 →
          ∃ v : Option (Fin n) → ℂ, MvPolynomial.aeval v P ≠ 0 ∧
            let k := S.structureMap.appTop.hom.comp
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
            let V := centeredOpen s
            let J := (doublePointQuarticIdeal k s hs (v ∘ e.symm)).comap V.ι
            IsIntegral J.subscheme ∧ Smooth (J.subschemeι ≫ V.ι ≫ S.structureMap) := by
  classical
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨d, hd, N, s, hs, hc⟩ := S.ample_embedding_option L hL
  let := hc
  obtain ⟨s, hs, hc, y, hy⟩ := exists_centered_embedding
    (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs
  let := hc
  have hV := centeredOpen_nonempty_of_singleton S.structureMap s y hy
  let : Nonempty (centeredOpen s) := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  let : IsIntegral (centeredOpen s).toScheme := inferInstance
  let : CompactSpace (centeredOpen s) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (centeredOpen s : Set S.scheme))
  let : SmoothOfRelativeDimension 2 ((centeredOpen s).ι ≫ S.structureMap) := by
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
  have hN : Nonempty (Fin N) := by
    obtain ⟨x, hx⟩ := hV
    obtain ⟨i, _⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let := hN
  let Q := QuarticIndex (Fin N)
  have hQ : 0 < Fintype.card Q := Fintype.card_pos
  let n := Fintype.card Q - 1
  have hn : n + 1 = Fintype.card Q := Nat.sub_add_cancel hQ
  let e : Option (Fin n) ≃ Q := (finSuccEquiv n).symm.trans
    ((finCongr hn).trans (Fintype.equivFin Q).symm)
  refine ⟨d, hd, N, n, s, hs, e, y, hy, hc, ?_⟩
  intro P hP
  exact exists_global_quartic_smooth_integral_away S.structureMap s hs e P hP
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 360: OAI.AlgebraicGeometry.Seshadri.Projective.GlobalIntegralQuartic
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.Hartogs
open MaximalSeshadri.ProjectiveBertini
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma center_mem_distinguished {σ : Type} {X : Scheme} {M : X.Modules}
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (p : X) (hp : p ∉ centeredOpen s) : p ∈ SectionOpens.isoOpen (s none) := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hs.ge (Set.mem_univ p))
  cases i with
  | none => exact hi
  | some i => exact (hp ((le_iSup (fun j => SectionOpens.isoOpen (s (some j))) i) hi)).elim
theorem doublePointQuartic_integral {K σ : Type} [Field K] [Fintype σ]
    {X : Scheme} [IsIntegral X] {M : X.Modules}
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (hbase : sectionsMorphism k s hs ≫ projectiveToSpec = g)
    (p : X) (hp : ∀ x : X, x ∉ centeredOpen s ↔ x = p)
    (v : QuarticIndex σ → K)
    [IsIntegral ((doublePointQuarticIdeal k s hs v).comap (centeredOpen s).ι).subscheme] :
    IsIntegral (doublePointQuarticIdeal k s hs v).subscheme := by
  have hp₀ := center_mem_distinguished s hs p ((hp p).mpr rfl)
  obtain ⟨U, hpU, hU₀, x, y, hx, hxy, hVx, hVy⟩ :=
    exists_centered_regular_pair g k s hs hbase p hp₀
  let : Nonempty U.1 := ⟨⟨p, hpU⟩⟩
  have hcover : centeredOpen s ⊔ U.1 = ⊤ := by
    apply top_unique
    intro z _
    by_cases h : z ∈ centeredOpen s
    · exact Or.inl h
    · exact Or.inr ((hp z).mp h ▸ hpU)
  have hUa : U.1 ≤ SectionOpens.isoOpen (augmentedQuartics s none) :=
    hU₀.trans (sectionOpen_le_powerSection (s none) 4)
  exact integral_ideal_of_regular_chart (doublePointQuarticIdeal k s hs v)
    (centeredOpen s) U hcover _
    (sectionIdeal_on k (augmentedQuartics s) (augmentedQuartics_cover s hs)
      (fun j => j.elim 0 v) U none hUa) x y hx hxy hVx hVy
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_quartic_integral (S : Surface)
    (L : LineBundle S.scheme) (hL : LineBundle.IsAmple S.scheme L) :
    ∃ d : ℕ, 0 < d ∧ ∃ N n : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf d),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ e : Option (Fin n) ≃ QuarticIndex (Fin N), ∃ y : S.scheme,
        (∀ x : S.scheme, x ∉ centeredOpen s ↔ x = y) ∧
        IsClosedImmersion (sectionsMorphism
          (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs) ∧
        ∀ P : MvPolynomial (Option (Fin n)) ℂ, P ≠ 0 →
          ∃ v : Option (Fin n) → ℂ, MvPolynomial.aeval v P ≠ 0 ∧
            let k := S.structureMap.appTop.hom.comp
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
            let V := centeredOpen s
            let J := doublePointQuarticIdeal k s hs (v ∘ e.symm)
            IsIntegral J.subscheme ∧
              Smooth ((J.comap V.ι).subschemeι ≫ V.ι ≫ S.structureMap) := by
  obtain ⟨d, hd, N, n, s, hs, e, y, hy, hc, hall⟩ :=
    S.ample_quartic_smooth_integral_away L hL
  let := hc
  refine ⟨d, hd, N, n, s, hs, e, y, hy, hc, ?_⟩
  intro P hP
  obtain ⟨v, hv, hi, hsm⟩ := hall P hP
  let := hi
  refine ⟨v, hv, ?_, hsm⟩
  apply doublePointQuartic_integral S.structureMap _ s hs _ y hy
  change _ ≫ projectiveBase = _
  exact (sectionsMorphism_over _ s hs).trans (toSpec_scalarMap S.structureMap)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 361: OAI.AlgebraicGeometry.Seshadri.Jets.CenteredJetChart
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] {X : Scheme} {M : X.Modules}
def affineSectionRatios (s : Option σ → (O X ⟶ M))
    (U : X.affineOpens) (hU : U.1 ≤ SectionOpens.isoOpen (s none))
    (j : Option σ) : Γ(X, U.1) :=
  U.1.topIso.hom (coefficient (sectionFrameOn (s none) U.1 hU)
    (restrictSection U.1.ι (s j)))
lemma affineSectionRatios_none (s : Option σ → (O X ⟶ M))
    (U : X.affineOpens) (hU : U.1 ≤ SectionOpens.isoOpen (s none)) :
    affineSectionRatios s U hU none = 1 := by
  simp only [affineSectionRatios, sectionFrameOn_normalized, map_one]
lemma sectionsMorphism_affine_ratios (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : X.affineOpens) (hU : U.1 ≤ SectionOpens.isoOpen (s none))
    (φ : PolyChart (R := K) (none : Option σ) →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X none) (poly_X_mem none) (by decide) =
        U.2.fromSpec ≫ sectionsMorphism k s hs) :
    (∀ j, φ (chartCoordinate none j) = affineSectionRatios s U hU j) ∧
      ∀ c, φ (chartConstants none c) =
        U.1.topIso.hom (U.1.ι.appTop (k c)) := by
  let a := affineSectionRatios s U hU
  let kU : K →+* Γ(X, U.1) := U.1.topIso.hom.hom.comp (U.1.ι.appTop.hom.comp k)
  have hai : a none = 1 := affineSectionRatios_none s U hU
  have hφ' : φ = evalAway (MvPolynomial.eval₂Hom kU a) (MvPolynomial.X none)
      (by simpa only [MvPolynomial.eval₂Hom_X', hai] using
        (isUnit_one : IsUnit (1 : Γ(X, U.1)))) := by
    apply_fun CommRingCat.ofHom
    · apply Spec.map_injective
      rw [← cancel_mono (Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X none)
        (poly_X_mem none) (by decide))]
      rw [hφ, ← U.2.isoSpec_inv_ι, Category.assoc, sectionsMorphism_on k s hs none U.1 hU,
        affine_coordinates_factor]
      rfl
    · exact fun _ _ hh => congrArg CommRingCat.Hom.hom hh
  constructor
  · intro j
    rw [hφ']
    exact evalAway_coordinate kU a none hai j
  · intro c
    rw [hφ']
    exact RingHom.congr_fun (evalAway_constants kU a none hai) c
lemma etale_reindex {A ι ι' : Type} [CommRing A] (k : K →+* A)
    (v : ι → A) (e : ι' ≃ ι) (hv : (MvPolynomial.eval₂Hom k v).Etale) :
    (MvPolynomial.eval₂Hom k (v ∘ e)).Etale := by
  have h := RingHom.Etale.respectsIso.2 (MvPolynomial.eval₂Hom k v)
    (MvPolynomial.renameEquiv K e).toRingEquiv hv
  convert h using 1
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp
lemma cast_chart_factor (h : X ⟶ Proj (PolyGrade K (Option σ))) (U : X.affineOpens)
    {i j : Option σ} (hij : i = j) (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        U.2.fromSpec ≫ h) :
    Spec.map (CommRingCat.ofHom (hij ▸ φ)) ≫
      Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X j) (poly_X_mem j) (by decide) =
        U.2.fromSpec ≫ h := by
  cases hij
  exact hφ
lemma cast_chart_coordinate (U : X.affineOpens)
    {i j : Option σ} (hij : i = j) (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (l : Option σ) : φ (chartCoordinate i l) = (hij ▸ φ) (chartCoordinate j l) := by
  cases hij
  rfl
theorem exists_centered_etale_ratios [Fintype σ] [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (hbase : sectionsMorphism k s hs ≫ projectiveToSpec = g)
    (p : X) (hp : p ∉ centeredOpen s) :
    ∃ U : X.affineOpens, p ∈ U.1 ∧
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
        ∃ i : Fin 2 → σ,
          (MvPolynomial.eval₂Hom (openScalars g U.1)
            (fun j => -affineSectionRatios s U hU (some (i j)))).Etale ∧
          (∀ j : σ, X.basicOpen (affineSectionRatios s U hU (some j)) ≤ centeredOpen s) ∧
          ∀ c : K, U.1.topIso.hom (U.1.ι.appTop (k c)) = openScalars g U.1 c := by
  classical
  have hp₀ := center_mem_distinguished s hs p hp
  obtain ⟨C, hpC, hCU, hcoord⟩ := exists_etale_projective_chart g
    (sectionsMorphism k s hs) hbase none (SectionOpens.isoOpen (s none)) p hp₀
      (by rwa [← sectionsMorphism_preimage k s hs none] at hp₀)
  have : Finite C.κ := C.finite
  let : Fintype C.κ := Fintype.ofFinite _
  have hcard : Fintype.card C.κ = 2 := by rw [← Nat.card_eq_fintype_card]; exact C.card
  let e : Fin 2 ≃ C.κ := (Fintype.equivFinOfCardEq hcard).symm
  have hi (j : Fin 2) : ∃ i : σ, (C.a (e j)).1 = some i :=
    Option.ne_none_iff_exists'.mp (by simpa only [hcoord] using (C.a (e j)).2)
  let i : Fin 2 → σ := fun j => (hi j).choose
  have his (j : Fin 2) : (C.a (e j)).1 = some (i j) := (hi j).choose_spec
  let φ : PolyChart (R := K) (none : Option σ) →+* Γ(X, C.U.1) := hcoord ▸ C.φ
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X none) (poly_X_mem none) (by decide) =
        C.U.2.fromSpec ≫ sectionsMorphism k s hs := by
    exact cast_chart_factor (sectionsMorphism k s hs) C.U hcoord C.φ C.factor
  have heq := sectionsMorphism_affine_ratios k s hs C.U hCU φ hφ
  refine ⟨C.U, hpC, hCU, i, ?_, ?_, ?_⟩
  · have h := etale_reindex (openScalars g C.U.1)
      (fun j => -C.φ (chartCoordinate C.coord (C.a j).1)) e C.etale
    convert h using 1
    congr 1
    funext j
    have hc : C.φ (chartCoordinate C.coord (C.a (e j)).1) =
        φ (chartCoordinate none (some (i j))) := by
      rw [his]
      exact cast_chart_coordinate C.U hcoord C.φ _
    rw [Function.comp_apply, hc, heq.1]
  · intro j
    rw [← heq.1]
    exact (chart_coordinate_basicOpen_le k s hs C.U none (some j) φ hφ).trans
      (le_iSup (fun j => SectionOpens.isoOpen (s (some j))) j)
  · intro c
    rw [← heq.2]
    let : Algebra K Γ(X, C.U.1) := (openScalars g C.U.1).toAlgebra
    exact projective_affine_constants (sectionsMorphism k s hs) g hbase
      C.U (spec_openScalars g C.U) none φ hφ c
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 362: OAI.AlgebraicGeometry.Seshadri.Configurations.CenterPrime
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini
variable {K σ : Type} [Field K] {X : Scheme} {M : X.Modules}
lemma affineSectionRatios_basicOpen (s : Option σ → (O X ⟶ M))
    (U : X.affineOpens) (hU : U.1 ≤ SectionOpens.isoOpen (s none)) (j : Option σ) :
    X.basicOpen (affineSectionRatios s U hU j) = U.1 ⊓ SectionOpens.isoOpen (s j) := by
  rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv]
  have hh : U.1.topIso.inv (affineSectionRatios s U hU j) =
      coefficient (sectionFrameOn (s none) U.1 hU) (restrictSection U.1.ι (s j)) := by
    exact ConcreteCategory.congr_hom U.1.topIso.hom_inv_id _
  rw [hh, ← preimage_isoOpen]
  ext x
  change (∃ q : U.1.toScheme, q.1 ∈ SectionOpens.isoOpen (s j) ∧ q.1 = x) ↔ _
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.property, hq⟩
  · rintro ⟨hx, hj⟩
    exact ⟨⟨x,hx⟩, hj, rfl⟩
theorem centered_evaluation_kernel (g : X ⟶ Spec (CommRingCat.of K))
    (s : Option σ → (O X ⟶ M)) (p : X)
    (hp : ∀ x : X, x ∉ centeredOpen s ↔ x = p)
    (U : X.affineOpens) (hpU : p ∈ U.1)
    (hU : U.1 ≤ SectionOpens.isoOpen (s none))
    (ρ : let _ : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra;
      Γ(X, U.1) →ₐ[K] K)
    (hρ : ∀ j : σ, ρ (affineSectionRatios s U hU (some j)) = 0) :
    RingHom.ker ρ = (U.2.isoSpec.hom ⟨p,hpU⟩).asIdeal := by
  let q : PrimeSpectrum Γ(X, U.1) := ⟨RingHom.ker ρ, RingHom.ker_isPrime ρ⟩
  have hq : U.2.fromSpec q ∉ centeredOpen s := by
    intro h
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h
    have hmem : U.2.fromSpec q ∈ X.basicOpen (affineSectionRatios s U hU (some j)) := by
      rw [affineSectionRatios_basicOpen]
      exact ⟨by rw [← U.2.isoSpec_inv_ι]; exact (U.2.isoSpec.inv q).property, hj⟩
    have hn : q ∈ PrimeSpectrum.basicOpen (affineSectionRatios s U hU (some j)) := by
      rwa [← U.2.fromSpec_preimage_basicOpen]
    exact hn (hρ j)
  have hqp : U.2.fromSpec q = p := (hp _).mp hq
  have heq : q = U.2.isoSpec.hom ⟨p,hpU⟩ := by
    have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    apply (U.2.fromSpec.isOpenEmbedding.injective)
    rw [hqp]
    change p = (U.2.isoSpec.hom ≫ U.2.fromSpec) ⟨p,hpU⟩
    rw [U.2.isoSpec_hom_fromSpec]
    rfl
  exact congrArg PrimeSpectrum.asIdeal heq
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 363: OAI.AlgebraicGeometry.Seshadri.Jets.AnalyticFullRank
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped Topology
open AlgebraicJets FormalCoordinates MvPolynomial
variable {S : Type*} [CommRing S] [Algebra ℂ S]
lemma analyticTaylor_coeff_zero (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) :
    MvPowerSeries.coeff (Finsupp.single 0 1) (analyticTaylor q hq s) =
      deriv (fun z => q (0,z) s) 0 := by
  have he : (Finsupp.cons 1 (Finsupp.cons 0 0) : Fin 2 →₀ ℕ) =
      Finsupp.single 0 1 := by
    ext i
    fin_cases i
    · simp
    · change (Finsupp.cons 1 (Finsupp.cons 0 0)) (Fin.succ (0 : Fin 1)) = _
      rw [Finsupp.cons_succ]
      simp
  have h := binaryEquiv_coeff (analyticTaylor q hq s) 0 1
  rw [he] at h
  rw [←h]
  have hb : binaryEquiv ℂ (analyticTaylor q hq s) = analyticFormal (analyticPullback q hq s) := by
    exact (binaryEquiv ℂ).apply_symm_apply _
  rw [hb]
  have hc : PowerSeries.coeff 0 (PowerSeries.coeff 1 (analyticFormal (analyticPullback q hq s))) =
      analyticCoefficients (analyticPullback q hq s) (0,1) := by
    change PowerSeries.coeff _ (PowerSeries.coeff _ (biSeries (analyticCoefficients _))) = _
    simp [biSeries]
  rw [hc]
  have hd := analyticCoefficients_eq_derivative (analyticPullback q hq s) 0 1
  simpa [iteratedDeriv_succ, iteratedDeriv_zero, analyticPullback] using hd
lemma analyticTaylor_coeff_one (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) :
    MvPowerSeries.coeff (Finsupp.single 1 1) (analyticTaylor q hq s) =
      deriv (fun x => q (x,0) s) 0 := by
  have he : (Finsupp.cons 0 (Finsupp.cons 1 0) : Fin 2 →₀ ℕ) =
      Finsupp.single 1 1 := by
    ext i
    fin_cases i
    · simp
    · change (Finsupp.cons 0 (Finsupp.cons 1 0)) (Fin.succ (0 : Fin 1)) = _
      rw [Finsupp.cons_succ]
      simp
  have h := binaryEquiv_coeff (analyticTaylor q hq s) 1 0
  rw [he] at h
  rw [←h]
  have hb : binaryEquiv ℂ (analyticTaylor q hq s) = analyticFormal (analyticPullback q hq s) := by
    exact (binaryEquiv ℂ).apply_symm_apply _
  rw [hb]
  have hc : PowerSeries.coeff 1 (PowerSeries.coeff 0 (analyticFormal (analyticPullback q hq s))) =
      analyticCoefficients (analyticPullback q hq s) (1,0) := by
    change PowerSeries.coeff _ (PowerSeries.coeff _ (biSeries (analyticCoefficients _))) = _
    simp [biSeries]
  rw [hc]
  have hd := analyticCoefficients_eq_derivative (analyticPullback q hq s) 1 0
  simpa [iteratedDeriv_succ, iteratedDeriv_zero, analyticPullback] using hd
lemma analyticTaylor_fullRank
    [Algebra (MvPolynomial (Fin 2) ℂ) S]
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    (he : HasFDerivAt (fun z =>
      (q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 1)),
       q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 0)))) (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) :
    ∃ b : Fin 2 → Fin 2 → ℂ, ∀ i j,
      ∑ l, b i l * MvPowerSeries.coeff (Finsupp.single j 1)
        (analyticTaylor q hq (algebraMap (MvPolynomial (Fin 2) ℂ) S (X l))) =
      if i = j then 1 else 0 := by
  have hv : HasDerivAt (fun z : ℂ => ((0 : ℂ),z)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id (0 : ℂ))
  have hh : HasDerivAt (fun z : ℂ => (z,(0 : ℂ))) (1,0) 0 :=
    (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  have h00 := (he.snd.comp_hasDerivAt (f := fun z : ℂ => ((0 : ℂ),z)) 0 hv).deriv
  have h01 := (he.snd.comp_hasDerivAt (f := fun z : ℂ => (z,(0 : ℂ))) 0 hh).deriv
  have h10 := (he.fst.comp_hasDerivAt (f := fun z : ℂ => ((0 : ℂ),z)) 0 hv).deriv
  have h11 := (he.fst.comp_hasDerivAt (f := fun z : ℂ => (z,(0 : ℂ))) 0 hh).deriv
  change deriv (fun z => q (0,z) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 0))) 0 = (e (0,1)).2 at h00
  change deriv (fun z => q (z,0) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 0))) 0 = (e (1,0)).2 at h01
  change deriv (fun z => q (0,z) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 1))) 0 = (e (0,1)).1 at h10
  change deriv (fun z => q (z,0) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 1))) 0 = (e (1,0)).1 at h11
  have hfin : (1 : Fin 2) ≠ 0 := by decide
  have hi (z : ℂ × ℂ) : z.1 • e.symm (1,0) + z.2 • e.symm (0,1) = e.symm z := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  refine ⟨fun i l => if i = 0 then
    (if l = 0 then (e.symm (0,1)).2 else (e.symm (1,0)).2)
    else (if l = 0 then (e.symm (0,1)).1 else (e.symm (1,0)).1), ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.sum_univ_two, Fin.mk_zero, Fin.isValue, hfin, ↓reduceIte]
    rw [analyticTaylor_coeff_zero, analyticTaylor_coeff_zero]
    rw [h00,h10]
    simpa [Prod.snd_add, Prod.snd_smul, mul_comm, add_comm] using congrArg Prod.snd (hi (e (0,1)))
  · simp only [Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, Fin.isValue, hfin, Ne.symm hfin, ↓reduceIte]
    rw [analyticTaylor_coeff_one, analyticTaylor_coeff_one]
    rw [h01,h11]
    simpa [Prod.snd_add, Prod.snd_smul, mul_comm, add_comm] using congrArg Prod.snd (hi (e (1,0)))
  · simp only [Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, Fin.isValue, hfin, ↓reduceIte]
    rw [analyticTaylor_coeff_zero, analyticTaylor_coeff_zero]
    rw [h00,h10]
    simpa [Prod.fst_add, Prod.fst_smul, mul_comm, add_comm] using congrArg Prod.fst (hi (e (0,1)))
  · simp only [Fin.sum_univ_two, Fin.mk_one, Fin.isValue, hfin, ↓reduceIte]
    rw [analyticTaylor_coeff_one, analyticTaylor_coeff_one]
    rw [h01,h11]
    simpa [Prod.fst_add, Prod.fst_smul, mul_comm, add_comm] using congrArg Prod.fst (hi (e (1,0)))
theorem analyticTaylor_exactJets
    [Algebra (MvPolynomial (Fin 2) ℂ) S]
    [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S]
    [Algebra.EssFiniteType (MvPolynomial (Fin 2) ℂ) S]
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    (he : HasFDerivAt (fun z =>
      (q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 1)),
       q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (X 0))))
       (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) (n : ℕ) :
    RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
      (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
        (RingHom.ker (q 0))^n ∧
    Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
      (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) := by
  obtain ⟨b,hb⟩ := analyticTaylor_fullRank q hq e he
  exact ⟨fullRankTaylor_localJet_kernel (q 0) (analyticTaylor q hq)
    (analyticTaylor_constantCoeff q hq) b hb n,
    fullRankTaylor_surjective_localJet (q 0) (analyticTaylor q hq)
    (analyticTaylor_constantCoeff q hq) b hb n⟩
lemma exactJets_injective [IsNoetherianRing S] [IsDomain S]
    (ρ : S →ₐ[ℂ] ℂ) (τ : S →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ)
    (hk : ∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp τ.toRingHom) =
        (RingHom.ker ρ)^n) : Function.Injective τ := by
  apply (injective_iff_map_eq_zero τ).mpr
  intro s hs
  have hm : s ∈ ⨅ n : ℕ, (RingHom.ker ρ)^n := by
    rw [Ideal.mem_iInf]
    intro n
    rw [← hk n]
    change Ideal.Quotient.mk _ (τ s) = 0
    rw [hs, map_zero]
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain (I := RingHom.ker ρ)
    (RingHom.ker_ne_top _)] at hm
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
section -- MOD 364: OAI.AlgebraicGeometry.Seshadri.Jets.AnalyticNode
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticNode
noncomputable section
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem analytic_square_root {f : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hfp : f p ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧ ∀ z, (g z)^2 = f z := by
  have hsquare (w : ℂ) : w.sqrt^2 = w := by
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have hs : AnalyticAt ℂ Complex.sqrt 1 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane] with z hz
    exact Complex.differentiableAt_sqrt hz
  let g : E → ℂ := fun z => Complex.sqrt (f z / f p) * Complex.sqrt (f p)
  have heq (z : E) : (g z)^2 = f z := by
    simp only [g, mul_pow, hsquare]
    exact div_mul_cancel₀ _ hfp
  refine ⟨g, ?_, ?_, heq⟩
  · have hquot : AnalyticAt ℂ (fun z => f z / f p) p := hf.div_const
    have han : AnalyticAt ℂ Complex.sqrt (f p / f p) := by simpa [hfp] using hs
    have hcomp : AnalyticAt ℂ (fun z => Complex.sqrt (f z / f p)) p :=
      AnalyticAt.comp (g := Complex.sqrt) (f := fun z => f z / f p) han hquot
    exact hcomp.mul analyticAt_const
  · intro hz
    apply hfp
    rw [← heq p, hz, zero_pow (by decide)]
lemma exists_nonzero_shear (a b c : ℂ) (h : b^2 - 4*a*c ≠ 0) :
    ∃ t : ℂ, a + t*b + t^2*c ≠ 0 := by
  by_cases ha : a ≠ 0
  · exact ⟨0, by simpa using ha⟩
  have ha : a = 0 := not_ne_iff.mp ha
  have hb : b ≠ 0 := by
    intro hb
    simp [ha, hb] at h
  by_cases hbc : b+c ≠ 0
  · exact ⟨1, by simpa [ha] using hbc⟩
  refine ⟨-1, ?_⟩
  have hbc : b+c = 0 := not_ne_iff.mp hbc
  intro heq
  simp only [ha, zero_add, neg_mul, one_mul, neg_one_sq, one_mul] at heq
  apply hb
  linear_combination (hbc - heq) / 2
def nodeLinear (a b d : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ((2*a) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (b+d) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((2*a) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (b-d) • ContinuousLinearMap.snd ℂ ℂ ℂ)
lemma nodeLinear_apply (a b d : ℂ) (z : ℂ × ℂ) :
    nodeLinear a b d z = (2*a*z.1 + (b+d)*z.2, 2*a*z.1 + (b-d)*z.2) := rfl
lemma nodeLinear_bijective (a b d : ℂ) (ha : a ≠ 0) (hd : d ≠ 0) :
    Function.Bijective (nodeLinear a b d) := by
  have hi : Function.Injective (nodeLinear a b d) := by
    change Function.Injective (nodeLinear a b d).toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    change 2*a*z.1+(b+d)*z.2 = 0 at h₁
    change 2*a*z.1+(b-d)*z.2 = 0 at h₂
    have hzz : 2*d*z.2 = 0 := by linear_combination h₁-h₂
    have hz₂ : z.2 = 0 := (mul_eq_zero.mp hzz).resolve_left (mul_ne_zero (by norm_num) hd)
    rw [hz₂, mul_zero, add_zero] at h₁
    have hz₁ : z.1 = 0 := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (by norm_num) ha)
    exact Prod.ext hz₁ hz₂
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (nodeLinear a b d).toLinearMap)).mp hi⟩
theorem analytic_node_inverse
    (a b c : (ℂ × ℂ) → ℂ)
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hc : AnalyticAt ℂ c 0)
    (ha₀ : a 0 ≠ 0) (hdisc : (b 0)^2 - 4*a 0*c 0 ≠ 0) :
    ∃ (ψ : (ℂ × ℂ) → (ℂ × ℂ)) (u : (ℂ × ℂ) → ℂ),
      ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, a (ψ z)*(ψ z).1^2 + b (ψ z)*(ψ z).1*(ψ z).2 +
        c (ψ z)*(ψ z).2^2 = u z*z.1*z.2) ∧
      (∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt ψ (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
      ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn ψ V := by
  let Δ : (ℂ × ℂ) → ℂ := fun z => (b z)^2-4*a z*c z
  have hΔ : AnalyticAt ℂ Δ 0 := (hb.pow 2).sub ((analyticAt_const.mul ha).mul hc)
  obtain ⟨d, hd, hd₀, hd₂⟩ := analytic_square_root hΔ hdisc
  let H : (ℂ × ℂ) → (ℂ × ℂ) := fun z =>
    (2*a z*z.1+(b z+d z)*z.2, 2*a z*z.1+(b z-d z)*z.2)
  have hH₀ : H 0 = 0 := by simp [H]
  have hH : AnalyticAt ℂ H 0 := by
    exact (((analyticAt_const.mul ha).mul analyticAt_fst).add
      ((hb.add hd).mul analyticAt_snd)).prod
      (((analyticAt_const.mul ha).mul analyticAt_fst).add
        ((hb.sub hd).mul analyticAt_snd))
  have hder : HasFDerivAt H (nodeLinear (a 0) (b 0) (d 0)) 0 := by
    have hfst := ((hasFDerivAt_const (2 : ℂ) (0 : ℂ × ℂ)).mul
      ha.differentiableAt.hasFDerivAt).mul
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have hplus := (hb.differentiableAt.hasFDerivAt.add
      hd.differentiableAt.hasFDerivAt).mul (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    have hminus := (hb.differentiableAt.hasFDerivAt.sub
      hd.differentiableAt.hasFDerivAt).mul (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    apply ((hfst.add hplus).prodMk (hfst.add hminus)).congr_fderiv
    ext <;> simp [nodeLinear]
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective (nodeLinear (a 0) (b 0) (d 0)).toLinearMap
      (nodeLinear_bijective _ _ _ ha₀ hd₀)).toContinuousLinearEquiv
  have hder' : HasFDerivAt H (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0 := hder
  have hcont : ContDiffAt ℂ ω H 0 := hH.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let T := hcont.toOpenPartialHomeomorph H hder' hn
  let ψ := hcont.localInverse hder' hn
  have hψ₀ : ψ 0 = 0 := by
    simpa only [hH₀] using hcont.localInverse_apply_image hder' hn
  have hψ : AnalyticAt ℂ ψ 0 := by
    simpa only [hH₀] using (hcont.to_localInverse hder' hn).analyticAt
  have htarget : (0 : ℂ × ℂ) ∈ T.target := by
    simpa only [hH₀] using hcont.image_mem_toOpenPartialHomeomorph_target hder' hn
  have hright : ∀ᶠ z in 𝓝 0, H (ψ z) = z := by
    filter_upwards [T.open_target.mem_nhds htarget] with z hz
    exact T.right_inv hz
  let u : (ℂ × ℂ) → ℂ := fun z => (4*a (ψ z))⁻¹
  have haψ : AnalyticAt ℂ (fun z => a (ψ z)) 0 :=
    ha.comp_of_eq hψ hψ₀
  have hua : AnalyticAt ℂ u 0 := (analyticAt_const.mul haψ).inv (by simp [hψ₀, ha₀])
  refine ⟨ψ,u,hψ₀,hψ,hua,by simp [u,hψ₀,ha₀], ?_,
    ⟨e.symm, ?_⟩, T.target,T.open_target,htarget,T.symm.injOn⟩
  swap
  · have hderψ : HasFDerivAt H (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (ψ 0) := by
      simpa only [hψ₀] using hder'
    have hc := hderψ.comp (0 : ℂ × ℂ) hψ.differentiableAt.hasFDerivAt
    have hi : HasFDerivAt (fun z => H (ψ z)) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 :=
      (hasFDerivAt_id (0 : ℂ × ℂ)).congr_of_eventuallyEq hright
    have heq := hc.unique hi
    apply hψ.differentiableAt.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    apply e.injective
    simpa using DFunLike.congr_fun heq v
  have haneq : ∀ᶠ z in 𝓝 0, a (ψ z) ≠ 0 := haψ.continuousAt.eventually_ne
    (by simpa [hψ₀] using ha₀)
  filter_upwards [hright, haneq] with z hz haz
  have hprod : (H (ψ z)).1*(H (ψ z)).2 = 4*a (ψ z)*
      (a (ψ z)*(ψ z).1^2 + b (ψ z)*(ψ z).1*(ψ z).2 + c (ψ z)*(ψ z).2^2) := by
    have heq := hd₂ (ψ z)
    dsimp only [Δ] at heq
    dsimp only [H]
    linear_combination -(ψ z).2^2 * heq
  rw [hz] at hprod
  dsimp only [u]
  field_simp [haz]
  linear_combination -hprod
def shearLinear (t : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (t • ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ)
lemma shearLinear_apply (t : ℂ) (z : ℂ × ℂ) :
    shearLinear t z = (z.1, t*z.1+z.2) := rfl
lemma shearLinear_bijective (t : ℂ) : Function.Bijective (shearLinear t) := by
  constructor
  · intro z w h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change z.1 = w.1 at h₁
    change t*z.1+z.2 = t*w.1+w.2 at h₂
    exact Prod.ext h₁ (by rw [h₁] at h₂; exact add_left_cancel h₂)
  · intro z
    exact ⟨(z.1, z.2-t*z.1), by simp [shearLinear_apply]⟩
theorem analytic_node_normal_form
    (a b c : (ℂ × ℂ) → ℂ)
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hc : AnalyticAt ℂ c 0)
    (hdisc : (b 0)^2 - 4*a 0*c 0 ≠ 0) :
    ∃ (ψ : (ℂ × ℂ) → (ℂ × ℂ)) (u : (ℂ × ℂ) → ℂ),
      ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, a (ψ z)*(ψ z).1^2 + b (ψ z)*(ψ z).1*(ψ z).2 +
        c (ψ z)*(ψ z).2^2 = u z*z.1*z.2) ∧
      (∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt ψ (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
      ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn ψ V := by
  obtain ⟨t, ht⟩ := exists_nonzero_shear (a 0) (b 0) (c 0) hdisc
  let S : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective (shearLinear t).toLinearMap
      (shearLinear_bijective t)).toContinuousLinearEquiv
  have hS (z : ℂ × ℂ) : S z = (z.1,t*z.1+z.2) := rfl
  let A : (ℂ × ℂ) → ℂ := fun z => a (S z)+t*b (S z)+t^2*c (S z)
  let B : (ℂ × ℂ) → ℂ := fun z => b (S z)+2*t*c (S z)
  let C : (ℂ × ℂ) → ℂ := fun z => c (S z)
  have hSA : AnalyticAt ℂ A 0 := by
    exact ((ha.comp_of_eq (S.analyticAt 0) (map_zero S)).add
      (analyticAt_const.mul (hb.comp_of_eq (S.analyticAt 0) (map_zero S)))).add
      (analyticAt_const.mul (hc.comp_of_eq (S.analyticAt 0) (map_zero S)))
  have hSB : AnalyticAt ℂ B 0 := by
    exact (hb.comp_of_eq (S.analyticAt 0) (map_zero S)).add
      (analyticAt_const.mul (hc.comp_of_eq (S.analyticAt 0) (map_zero S)))
  have hSC : AnalyticAt ℂ C 0 := hc.comp_of_eq (S.analyticAt 0) (map_zero S)
  have hA₀ : A 0 ≠ 0 := by simpa [A] using ht
  have hABC : (B 0)^2-4*A 0*C 0 ≠ 0 := by
    have heq : (B 0)^2-4*A 0*C 0 = (b 0)^2-4*a 0*c 0 := by simp [A,B,C]; ring
    rwa [heq]
  obtain ⟨ψ,u,hψ₀,hψ,hu,hu₀,heq,⟨e,he⟩,V,hV,hV₀,hinj⟩ :=
    analytic_node_inverse A B C hSA hSB hSC hA₀ hABC
  refine ⟨S ∘ ψ,u,by simp [hψ₀],(S.analyticAt (ψ 0)).comp hψ,hu,hu₀,?_,
    ⟨e.trans S, ?_⟩,V,hV,hV₀,?_⟩
  · filter_upwards [heq] with z hz
    convert hz using 1
    simp only [Function.comp_apply,A,B,C,hS]
    ring
  · exact S.hasFDerivAt.comp 0 he
  · intro z hz w hw h
    exact hinj hz hw (S.injective h)
end
end MaximalSeshadri.AnalyticNode
end
end
end
end
section -- MOD 365: OAI.AlgebraicGeometry.Seshadri.Jets.QuadraticJets
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial MaximalSeshadri.AlgebraicJets MaximalSeshadri.Projective
variable {K A σ : Type} [Field K] [CommRing A] [Algebra K A] [Fintype σ]
def quarticValue (a : Option σ → A) (j : QuarticIndex σ) : A :=
  a (some j.1) * a (some j.2.1) * a j.2.2.1 * a j.2.2.2
def quarticCombination (a : Option σ → A) (v : QuarticIndex σ → K) : A :=
  ∑ j, v j • quarticValue a j
def exponent20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
def exponent11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
def exponent02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
lemma degree20 : exponent20.degree < 3 := by simp [exponent20]
lemma degree11 : exponent11.degree < 3 := by simp [exponent11]
lemma degree02 : exponent02.degree < 3 := by simp [exponent02]
def jet20 : JetAlgebra (Fin 2) K 3 →ₗ[K] K :=
  (LinearMap.proj ⟨exponent20, degree20⟩).comp (polynomialJetEquiv 3).toLinearMap
def jet11 : JetAlgebra (Fin 2) K 3 →ₗ[K] K :=
  (LinearMap.proj ⟨exponent11, degree11⟩).comp (polynomialJetEquiv 3).toLinearMap
def jet02 : JetAlgebra (Fin 2) K 3 →ₗ[K] K :=
  (LinearMap.proj ⟨exponent02, degree02⟩).comp (polynomialJetEquiv 3).toLinearMap
def discriminant (f : JetAlgebra (Fin 2) K 3) : K :=
  jet11 f ^ 2 - 4 * jet20 f * jet02 f
def coefficientForm (a : Option σ → A) (τ : A →ₐ[K] JetAlgebra (Fin 2) K 3)
    (l : JetAlgebra (Fin 2) K 3 →ₗ[K] K) : MvPolynomial (QuarticIndex σ) K :=
  ∑ j, C (l (τ (quarticValue a j))) * X j
def discriminantPolynomial (a : Option σ → A) (τ : A →ₐ[K] JetAlgebra (Fin 2) K 3) :
    MvPolynomial (QuarticIndex σ) K :=
  coefficientForm a τ jet11 ^ 2 - 4 * coefficientForm a τ jet20 * coefficientForm a τ jet02
lemma coefficientForm_eval (a : Option σ → A) (τ : A →ₐ[K] JetAlgebra (Fin 2) K 3)
    (l : JetAlgebra (Fin 2) K 3 →ₗ[K] K) (v : QuarticIndex σ → K) :
    aeval v (coefficientForm a τ l) = l (τ (quarticCombination a v)) := by
  simp [coefficientForm, quarticCombination, map_sum, mul_comm, smul_eq_mul]
lemma discriminantPolynomial_eval (a : Option σ → A) (τ : A →ₐ[K] JetAlgebra (Fin 2) K 3)
    (v : QuarticIndex σ → K) :
    aeval v (discriminantPolynomial a τ) = discriminant (τ (quarticCombination a v)) := by
  simp only [discriminantPolynomial, map_sub, map_pow, map_mul, map_ofNat,
    coefficientForm_eval, discriminant]
lemma quarticCombination_add (a : Option σ → A) (v w : QuarticIndex σ → K) :
    quarticCombination a (v + w) = quarticCombination a v + quarticCombination a w := by
  simp [quarticCombination, add_smul, Finset.sum_add_distrib]
lemma quarticCombination_single [DecidableEq σ] (a : Option σ → A) (j : QuarticIndex σ) (c : K) :
    quarticCombination a (Pi.single j c) = c • quarticValue a j := by
  classical
  simp [quarticCombination, Pi.single_apply, ite_smul]
lemma discriminant_squares :
    discriminant (K := K) (Ideal.Quotient.mk _ ((X 0 : MvPolynomial (Fin 2) K)^2 + X 1^2)) = -4 := by
  have h01 : (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have h11a : exponent11 ≠ exponent20 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp [exponent11, exponent20] at this
  have h11b : exponent11 ≠ exponent02 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp [exponent11, exponent02] at this
  change (((X 0 : MvPolynomial (Fin 2) K)^2 + X 1^2).coeff exponent11)^2 -
    4 * ((X 0 : MvPolynomial (Fin 2) K)^2 + X 1^2).coeff exponent20 *
      ((X 0 : MvPolynomial (Fin 2) K)^2 + X 1^2).coeff exponent02 = -4
  change exponent11 ≠ Finsupp.single 0 2 at h11a
  change exponent11 ≠ Finsupp.single 1 2 at h11b
  simp [MvPolynomial.coeff_add, coeff_X_pow, exponent20, exponent02,
    h01, h01.symm, Ne.symm h11a, Ne.symm h11b]
lemma discriminantPolynomial_ne_zero [CharZero K]
    (a : Option σ → A) (h0 : a none = 1) (τ : A →ₐ[K] JetAlgebra (Fin 2) K 3)
    (i j : σ)
    (hi : τ (a (some i)) = -Ideal.Quotient.mk _ (X 0))
    (hj : τ (a (some j)) = -Ideal.Quotient.mk _ (X 1)) :
    discriminantPolynomial a τ ≠ 0 := by
  classical
  let v : QuarticIndex σ → K := Pi.single (i,i,none,none) 1 + Pi.single (j,j,none,none) 1
  have hv : τ (quarticCombination a v) =
      Ideal.Quotient.mk _ ((X 0 : MvPolynomial (Fin 2) K)^2 + X 1^2) := by
    simp only [v, quarticCombination_add, quarticCombination_single, one_smul,
      quarticValue, h0, mul_one, map_add, map_mul, hi, hj]
    simp only [map_pow]
    ring
  intro hz
  have hh := discriminantPolynomial_eval a τ v
  rw [hz, map_zero, hv, discriminant_squares] at hh
  norm_num at hh
lemma quarticCombination_mem_square (a : Option σ → A) (ρ : A →ₐ[K] K)
    (ha : ∀ i : σ, ρ (a (some i)) = 0) (v : QuarticIndex σ → K) :
    quarticCombination a v ∈ (RingHom.ker ρ)^2 := by
  apply Ideal.sum_mem
  intro j hj
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_right
  rw [pow_two]
  exact Ideal.mul_mem_mul (ha j.1) (ha j.2.1)
omit [Fintype σ] in
theorem exists_quadratic_jet_of_etale (a : Option σ → A) (ρ : A →ₐ[K] K)
    (ha : ∀ i : σ, ρ (a (some i)) = 0) (i : Fin 2 → σ)
    (het : (eval₂Hom (algebraMap K A) (fun j => -a (some (i j)))).Etale) :
    ∃ τ : A →ₐ[K] JetAlgebra (Fin 2) K 3,
      RingHom.ker τ = (RingHom.ker ρ)^3 ∧
      (∀ f : A, jetAugment 3 (by decide) (τ f) = ρ f) ∧
      ∀ j : Fin 2, τ (a (some (i j))) = -Ideal.Quotient.mk _ (X j) := by
  let : Algebra (MvPolynomial (Fin 2) K) A :=
    (eval₂Hom (algebraMap K A) (fun j => -a (some (i j)))).toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin 2) K) A :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      exact (eval₂Hom_C (algebraMap K A) _ c).symm)
  let : Algebra.Etale (MvPolynomial (Fin 2) K) A := het
  obtain ⟨τ, hτ, hc⟩ := exists_regular_taylor (σ := Fin 2) (F := K) (S := A) 3 (by decide)
  refine ⟨specializeTaylor 3 τ ρ,
    regularTaylor_detects_ideal_power 3 (by decide) τ hτ hc ρ,
    specializeTaylor_augment 3 (by decide) τ hτ ρ, ?_⟩
  intro j
  have hh := DFunLike.congr_fun (specializeTaylor_coordinate 3 τ hc ρ) (X j)
  change specializeTaylor 3 τ ρ ((algebraMap (MvPolynomial (Fin 2) K) A) (X j)) =
    Ideal.Quotient.mk _ (aeval (fun b => X b + C
      (ρ ((algebraMap (MvPolynomial (Fin 2) K) A) (X b)))) (X j)) at hh
  simp only [aeval_X, RingHom.algebraMap_toAlgebra, eval₂Hom_X', map_neg, ha,
    neg_zero, C_0, add_zero] at hh
  simpa only [map_neg, neg_neg] using congrArg Neg.neg hh
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 366: OAI.AlgebraicGeometry.Seshadri.Nodal.QuadraticDiscriminant
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial MaximalSeshadri.AlgebraicJets
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
lemma taylor_mul_square (ρ : A →ₐ[K] K) (τ : A →ₐ[K] JetAlgebra (Fin 2) K 3)
    (hτ : (RingHom.ker ρ)^3 ≤ RingHom.ker τ) (d f : A)
    (hf : f ∈ (RingHom.ker ρ)^2) : τ (d*f) = ρ d • τ f := by
  have hd : d - algebraMap K A (ρ d) ∈ RingHom.ker ρ := by
    simp only [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  have hm : (d - algebraMap K A (ρ d))*f ∈ (RingHom.ker ρ)^3 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
    exact Ideal.mul_mem_mul hd hf
  have hz := hτ hm
  change τ ((d-algebraMap K A (ρ d))*f) = 0 at hz
  calc
    τ (d*f) = τ ((ρ d) • f) := by
      rw [Algebra.smul_def (ρ d) f]
      simpa only [sub_mul, map_sub, sub_eq_zero] using hz
    _ = _ := map_smul τ (ρ d) f
lemma discriminant_smul (c : K) (f : JetAlgebra (Fin 2) K 3) :
    discriminant (c • f) = c^2 * discriminant f := by
  simp only [discriminant, map_smul, smul_eq_mul]
  ring
lemma discriminant_quadratic (a b c : K) :
    discriminant (Ideal.Quotient.mk _
      (C a * (X 0 : MvPolynomial (Fin 2) K)^2 + C b * X 0 * X 1 + C c * (X 1 : MvPolynomial (Fin 2) K)^2)) =
      b^2 - 4*a*c := by
  have h20ne02 : exponent20 ≠ exponent02 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp [exponent20, exponent02] at this
  have h11ne20 : exponent11 ≠ exponent20 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp [exponent11, exponent20] at this
  have h11ne02 : exponent11 ≠ exponent02 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp [exponent11, exponent02] at this
  have hXX : (X 0 : MvPolynomial (Fin 2) K) * X 1 = monomial exponent11 1 := by
    rw [X, X, monomial_mul]
    simp [exponent11]
  let p : MvPolynomial (Fin 2) K := C a * X 0^2 + C b * X 0 * X 1 + C c * X 1^2
  change (p.coeff exponent11)^2 - 4*p.coeff exponent20*p.coeff exponent02 = _
  dsimp only [p]
  simp only [mul_assoc (C b), hXX, MvPolynomial.coeff_add,
    coeff_C_mul, coeff_X_pow, coeff_monomial]
  simp only [show Finsupp.single (0 : Fin 2) 2 = exponent20 from rfl,
    show Finsupp.single (1 : Fin 2) 2 = exponent02 from rfl]
  simp [h20ne02, h20ne02.symm, h11ne20, h11ne20.symm, h11ne02, h11ne02.symm]
theorem quadratic_coefficients_nondegenerate
    (ρ : A →ₐ[K] K) (τ : A →ₐ[K] JetAlgebra (Fin 2) K 3)
    (hτ : (RingHom.ker ρ)^3 ≤ RingHom.ker τ)
    (x y f d a b c : A) (hx : ρ x = 0) (hy : ρ y = 0)
    (hxf : τ x = Ideal.Quotient.mk _ (X 0))
    (hyf : τ y = Ideal.Quotient.mk _ (X 1))
    (hf : f ∈ (RingHom.ker ρ)^2) (hd : ρ d ≠ 0)
    (hdf : d*f = a*x^2 + b*x*y + c*y^2)
    (hdisc : discriminant (τ f) ≠ 0) :
    (ρ b)^2 - 4*ρ a*ρ c ≠ 0 := by
  have hxx : x^2 ∈ (RingHom.ker ρ)^2 := by
    rw [pow_two, pow_two]
    exact Ideal.mul_mem_mul hx hx
  have hxy : x*y ∈ (RingHom.ker ρ)^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hx hy
  have hyy : y^2 ∈ (RingHom.ker ρ)^2 := by
    rw [pow_two, pow_two]
    exact Ideal.mul_mem_mul hy hy
  have heq := congrArg τ hdf
  rw [taylor_mul_square ρ τ hτ d f hf, map_add, map_add,
    taylor_mul_square ρ τ hτ a (x^2) hxx, mul_assoc b x y,
    taylor_mul_square ρ τ hτ b (x*y) hxy, taylor_mul_square ρ τ hτ c (y^2) hyy,
    map_pow, map_pow, map_mul, hxf, hyf] at heq
  have heq' : ρ d • τ f = Ideal.Quotient.mk _
      (C (ρ a)*(X 0 : MvPolynomial (Fin 2) K)^2 + C (ρ b)*X 0*X 1 + C (ρ c)*X 1^2) := by
    have hq (k : K) (p : MvPolynomial (Fin 2) K) :
        k • Ideal.Quotient.mk ((idealOfVars (Fin 2) K)^3) p =
        Ideal.Quotient.mk _ (C k * p) := by
      change k • (Ideal.Quotient.mkₐ K ((idealOfVars (Fin 2) K)^3)) p =
        (Ideal.Quotient.mkₐ K ((idealOfVars (Fin 2) K)^3)) (C k * p)
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (map_smul (Ideal.Quotient.mkₐ K ((idealOfVars (Fin 2) K)^3)) k p).symm
    rw [heq]
    simp only [← map_pow, ← map_mul, hq, ← map_add, mul_assoc]
  have hdsc := congrArg discriminant heq'
  rw [discriminant_smul, discriminant_quadratic] at hdsc
  rw [← hdsc]
  exact mul_ne_zero (pow_ne_zero _ hd) hdisc
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 367: OAI.AlgebraicGeometry.Seshadri.Nodal.EtaleNode
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial MaximalSeshadri.AlgebraicJets MaximalSeshadri.AnalyticNode
open scoped Topology ContDiff
variable {A : Type} [CommRing A] [Algebra ℂ A]
  [Algebra (MvPolynomial (Fin 2) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) A]
  [Algebra.Etale (MvPolynomial (Fin 2) ℂ) A]
theorem etale_ordinary_node_realization
    (ρ : A →ₐ[ℂ] ℂ)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) = 0)
    (τ : A →ₐ[ℂ] JetAlgebra (Fin 2) ℂ 3)
    (hτ : (RingHom.ker ρ)^3 ≤ RingHom.ker τ)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) =
      Ideal.Quotient.mk _ (X i))
    (f : A) (hf : f ∈ (RingHom.ker ρ)^2) (hdisc : discriminant (τ f) ≠ 0) :
    ∃ q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ), q 0 = ρ ∧
      (∀ s : A, AnalyticAt ℂ (fun z => q z s) 0) ∧
      ∃ u : (ℂ × ℂ) → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
        (∀ᶠ z in 𝓝 0, q z f = u z*z.1*z.2) ∧
        (∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt
          (fun z => (q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1)),
            q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0))))
          (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
        ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn q V := by
  let x := algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0)
  let y := algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1)
  obtain ⟨d,a,b,c,hd,hdf⟩ := etale_quadratic_neighborhood ρ hρ f hf
  have hΔ : (ρ b)^2-4*ρ a*ρ c ≠ 0 :=
    quadratic_coefficients_nondegenerate ρ τ hτ x y f d a b c
      (hρ 0) (hρ 1) (hcoord 0) (hcoord 1) hf hd hdf hdisc
  obtain ⟨q,hq₀,hq,hqc⟩ := exists_etale_analytic_chart ρ hρ
  have hΔ' : (q 0 b)^2-4*q 0 c*q 0 a ≠ 0 := by
    rw [hq₀]
    convert hΔ using 1
    ring
  obtain ⟨ψ,u,hψ₀,hψ,hu,hu₀,heq,⟨e,he⟩,V,hV,hV₀,hinj⟩ :=
    analytic_node_normal_form (fun z => q z c) (fun z => q z b) (fun z => q z a)
      (hq c) (hq b) (hq a) hΔ'
  have hqd : AnalyticAt ℂ (fun z => q (ψ z) d) 0 := (hq d).comp_of_eq hψ hψ₀
  have hqd₀ : q (ψ 0) d ≠ 0 := by simpa [hψ₀,hq₀] using hd
  have hqdne : ∀ᶠ z in 𝓝 0, q (ψ z) d ≠ 0 := hqd.continuousAt.eventually_ne hqd₀
  have hqcψ : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q (ψ z) (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) =
        if i = 0 then (ψ z).2 else (ψ z).1 := by
    have hh : ∀ᶠ z in 𝓝 (ψ 0), ∀ i : Fin 2,
        q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) =
          if i = 0 then z.2 else z.1 := by simpa only [hψ₀] using hqc
    exact hψ.continuousAt.eventually hh
  have hpair : (fun z => (q (ψ z) y,q (ψ z) x)) =ᶠ[𝓝 0] ψ := by
    filter_upwards [hqcψ] with z hz
    exact Prod.ext (by simpa [y] using hz 1) (by simpa [x] using hz 0)
  obtain ⟨W,hW,hWo,hW₀⟩ := eventually_nhds_iff.mp hpair
  refine ⟨fun z => q (ψ z), by simp [hψ₀,hq₀], ?_,
    (fun z => u z / q (ψ z) d), hu.div hqd hqd₀,
    div_ne_zero hu₀ hqd₀, ?_, ⟨e,he.congr_of_eventuallyEq hpair⟩,
    V ∩ W,hV.inter hWo,⟨hV₀,hW₀⟩,?_⟩
  · intro s
    exact (hq s).comp_of_eq hψ hψ₀
  · filter_upwards [hqcψ,heq,hqdne] with z hz hze hdne
    have h := congrArg (q (ψ z)) hdf
    simp only [map_mul,map_add,map_pow] at h
    change q (ψ z) d * q (ψ z) f =
      q (ψ z) a*(q (ψ z) x)^2 + q (ψ z) b*q (ψ z) x*q (ψ z) y +
        q (ψ z) c*(q (ψ z) y)^2 at h
    rw [show q (ψ z) x = (ψ z).2 by simpa [x] using hz 0,
      show q (ψ z) y = (ψ z).1 by simpa [y] using hz 1] at h
    field_simp [hdne]
    linear_combination h + hze
  · intro z hz w hw heqw
    apply hinj hz.1 hw.1
    rw [← hW z hz.2, ← hW w hw.2]
    exact congrArg (fun r : A →ₐ[ℂ] ℂ => (r y,r x)) heqw
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 368: OAI.AlgebraicGeometry.Seshadri.Nodal.FramedNodalChart
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [IsAlgClosed K] [Fintype σ] {X : Scheme} {M : X.Modules}
omit [IsAlgClosed K] in
theorem exists_centered_etale_ratios_in_open [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (hbase : sectionsMorphism k s hs ≫ projectiveToSpec = g)
    (p : X) (hp : p ∉ centeredOpen s) (W : X.Opens) (hpW : p ∈ W) :
    ∃ U : X.affineOpens, p ∈ U.1 ∧ U.1 ≤ W ∧
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
        ∃ i : Fin 2 → σ,
          (MvPolynomial.eval₂Hom (openScalars g U.1)
            (fun j => -affineSectionRatios s U hU (some (i j)))).Etale ∧
          (∀ j : σ, X.basicOpen (affineSectionRatios s U hU (some j)) ≤ centeredOpen s) ∧
          ∀ c : K, U.1.topIso.hom (U.1.ι.appTop (k c)) = openScalars g U.1 c := by
  classical
  have hp₀ := center_mem_distinguished s hs p hp
  obtain ⟨C, hpC, hCUW, hcoord⟩ := exists_etale_projective_chart g
    (sectionsMorphism k s hs) hbase none (W ⊓ SectionOpens.isoOpen (s none)) p ⟨hpW,hp₀⟩
      (by rwa [← sectionsMorphism_preimage k s hs none] at hp₀)
  have hCU := hCUW.trans inf_le_right
  let : Finite C.κ := C.finite
  let : Fintype C.κ := Fintype.ofFinite _
  have hcard : Fintype.card C.κ = 2 := by rw [← Nat.card_eq_fintype_card]; exact C.card
  let e : Fin 2 ≃ C.κ := (Fintype.equivFinOfCardEq hcard).symm
  have hi (j : Fin 2) : ∃ i : σ, (C.a (e j)).1 = some i :=
    Option.ne_none_iff_exists'.mp (by simpa only [hcoord] using (C.a (e j)).2)
  let i : Fin 2 → σ := fun j => (hi j).choose
  have his (j : Fin 2) : (C.a (e j)).1 = some (i j) := (hi j).choose_spec
  let φ : PolyChart (R := K) (none : Option σ) →+* Γ(X, C.U.1) := hcoord ▸ C.φ
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K (Option σ)) (MvPolynomial.X none) (poly_X_mem none) (by decide) =
        C.U.2.fromSpec ≫ sectionsMorphism k s hs := by
    exact cast_chart_factor (sectionsMorphism k s hs) C.U hcoord C.φ C.factor
  have heq := sectionsMorphism_affine_ratios k s hs C.U hCU φ hφ
  refine ⟨C.U, hpC, hCUW.trans inf_le_left, hCU, i, ?_, ?_, ?_⟩
  · have h := etale_reindex (openScalars g C.U.1)
      (fun j => -C.φ (chartCoordinate C.coord (C.a j).1)) e C.etale
    convert h using 1
    congr 1
    funext j
    have hc : C.φ (chartCoordinate C.coord (C.a (e j)).1) =
        φ (chartCoordinate none (some (i j))) := by
      rw [his]
      exact cast_chart_coordinate C.U hcoord C.φ _
    rw [Function.comp_apply, hc, heq.1]
  · intro j
    rw [← heq.1]
    exact (chart_coordinate_basicOpen_le k s hs C.U none (some j) φ hφ).trans
      (le_iSup (fun j => SectionOpens.isoOpen (s (some j))) j)
  · intro c
    rw [← heq.2]
    let : Algebra K Γ(X, C.U.1) := (openScalars g C.U.1).toAlgebra
    exact projective_affine_constants (sectionsMorphism k s hs) g hbase
      C.U (spec_openScalars g C.U) none φ hφ c
theorem exists_centered_rational_jet_in_open [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (hbase : sectionsMorphism k s hs ≫ projectiveToSpec = g)
    (p : X) (hp : p ∉ centeredOpen s) (W : X.Opens) (hpW : p ∈ W) :
    ∃ U : X.affineOpens, p ∈ U.1 ∧ U.1 ≤ W ∧
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
        let _ : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
        ∃ i : Fin 2 → σ, ∃ ρ : Γ(X, U.1) →ₐ[K] K,
          ∃ τ : Γ(X, U.1) →ₐ[K] JetAlgebra (Fin 2) K 3,
            (∀ j : σ, ρ (affineSectionRatios s U hU (some j)) = 0) ∧
            RingHom.ker τ = (RingHom.ker ρ)^3 ∧
            (∀ f, jetAugment 3 (by decide) (τ f) = ρ f) ∧
            (∀ j : Fin 2, τ (affineSectionRatios s U hU (some (i j))) =
              -Ideal.Quotient.mk _ (MvPolynomial.X j)) ∧
            (MvPolynomial.eval₂Hom (openScalars g U.1)
              (fun j => -affineSectionRatios s U hU (some (i j)))).Etale ∧
            ∀ c : K, U.1.topIso.hom (U.1.ι.appTop (k c)) = openScalars g U.1 c := by
  obtain ⟨U, hpU, hUW, hU, i, hi, hb, hk⟩ := exists_centered_etale_ratios_in_open g k s hs hbase p hp W hpW
  let : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
  let a := affineSectionRatios s U hU
  let : Algebra (MvPolynomial (Fin 2) K) Γ(X, U.1) :=
    (eval₂Hom (openScalars g U.1) (fun j => -a (some (i j)))).toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin 2) K) Γ(X, U.1) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      exact (eval₂Hom_C (openScalars g U.1) _ c).symm)
  let : Algebra.Etale (MvPolynomial (Fin 2) K) Γ(X, U.1) := hi
  let : Algebra.FiniteType K Γ(X, U.1) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K (MvPolynomial (Fin 2) K))
    (inferInstance : Algebra.FiniteType (MvPolynomial (Fin 2) K) Γ(X, U.1))
  let x : PrimeSpectrum Γ(X, U.1) := U.2.isoSpec.hom ⟨p, hpU⟩
  let : x.asIdeal.IsPrime := x.isPrime
  have hpx : U.2.fromSpec x = p := by
    change (U.2.isoSpec.hom ≫ U.2.fromSpec) ⟨p, hpU⟩ = p
    rw [U.2.isoSpec_hom_fromSpec]
    rfl
  have ham (j : σ) : a (some j) ∈ x.asIdeal := by
    by_contra h
    have hx : x ∈ PrimeSpectrum.basicOpen (a (some j)) := h
    rw [← U.2.fromSpec_preimage_basicOpen] at hx
    change U.2.fromSpec x ∈ X.basicOpen (a (some j)) at hx
    rw [hpx] at hx
    exact hp (hb j hx)
  obtain ⟨ρ₀⟩ := exists_point_finite_type (K := K) (R := Γ(X, U.1) ⧸ x.asIdeal)
  let ρ : Γ(X, U.1) →ₐ[K] K := ρ₀.comp (Ideal.Quotient.mkₐ K x.asIdeal)
  have ha (j : σ) : ρ (a (some j)) = 0 := by
    change ρ₀ (Ideal.Quotient.mk _ (a (some j))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ham j), map_zero]
  obtain ⟨τ, hτ, haug, hc⟩ := exists_quadratic_jet_of_etale a ρ ha i hi
  exact ⟨U, hpU, hUW, hU, i, ρ, τ, ha, hτ, haug, hc, hi, hk⟩
end
end MaximalSeshadri.Projective
end
end
section -- MOD 369: OAI.AlgebraicGeometry.Seshadri.Jets.CenteredRationalJet
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [IsAlgClosed K] [Fintype σ] {X : Scheme} {M : X.Modules}
theorem exists_centered_rational_jet [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (k : K →+* Γ(X, ⊤)) (s : Option σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)]
    (hbase : sectionsMorphism k s hs ≫ projectiveToSpec = g)
    (p : X) (hp : p ∉ centeredOpen s) :
    ∃ U : X.affineOpens, p ∈ U.1 ∧
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
        let _ : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
        ∃ i : Fin 2 → σ, ∃ ρ : Γ(X, U.1) →ₐ[K] K,
          ∃ τ : Γ(X, U.1) →ₐ[K] JetAlgebra (Fin 2) K 3,
            (∀ j : σ, ρ (affineSectionRatios s U hU (some j)) = 0) ∧
            RingHom.ker τ = (RingHom.ker ρ)^3 ∧
            (∀ f, jetAugment 3 (by decide) (τ f) = ρ f) ∧
            (∀ j : Fin 2, τ (affineSectionRatios s U hU (some (i j))) =
              -Ideal.Quotient.mk _ (MvPolynomial.X j)) ∧
            (MvPolynomial.eval₂Hom (openScalars g U.1)
              (fun j => -affineSectionRatios s U hU (some (i j)))).Etale ∧
            ∀ c : K, U.1.topIso.hom (U.1.ι.appTop (k c)) = openScalars g U.1 c := by
  obtain ⟨U, hpU, hU, i, hi, hb, hk⟩ := exists_centered_etale_ratios g k s hs hbase p hp
  let : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
  let a : Option σ → Γ(X, U.1) := affineSectionRatios s U hU
  let : Algebra (MvPolynomial (Fin 2) K) Γ(X, U.1) :=
    (eval₂Hom (openScalars g U.1) (fun j => -a (some (i j)))).toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin 2) K) Γ(X, U.1) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      exact (eval₂Hom_C (openScalars g U.1) _ c).symm)
  let : Algebra.Etale (MvPolynomial (Fin 2) K) Γ(X, U.1) := hi
  let : Algebra.FiniteType K Γ(X, U.1) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K (MvPolynomial (Fin 2) K))
    (inferInstance : Algebra.FiniteType (MvPolynomial (Fin 2) K) Γ(X, U.1))
  let x : PrimeSpectrum Γ(X, U.1) := U.2.isoSpec.hom ⟨p, hpU⟩
  let : x.asIdeal.IsPrime := x.isPrime
  have hpx : U.2.fromSpec x = p := by
    change (U.2.isoSpec.hom ≫ U.2.fromSpec) ⟨p, hpU⟩ = p
    rw [U.2.isoSpec_hom_fromSpec]
    rfl
  have ham (j : σ) : a (some j) ∈ x.asIdeal := by
    by_contra h
    have hx : x ∈ PrimeSpectrum.basicOpen (a (some j)) := h
    rw [← U.2.fromSpec_preimage_basicOpen] at hx
    change U.2.fromSpec x ∈ X.basicOpen (a (some j)) at hx
    rw [hpx] at hx
    exact hp (hb j hx)
  obtain ⟨ρ₀⟩ := exists_point_finite_type (K := K) (R := Γ(X, U.1) ⧸ x.asIdeal)
  let ρ : Γ(X, U.1) →ₐ[K] K := ρ₀.comp (Ideal.Quotient.mkₐ K x.asIdeal)
  have ha (j : σ) : ρ (a (some j)) = 0 := by
    change ρ₀ (Ideal.Quotient.mk _ (a (some j))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ham j), map_zero]
  obtain ⟨τ, hτ, haug, hc⟩ :=
    exists_quadratic_jet_of_etale (K := K) (A := Γ(X, U.1)) a ρ ha i hi
  exact ⟨U, hpU, hU, i, ρ, τ, ha, hτ, haug, hc, hi, hk⟩
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 370: OAI.AlgebraicGeometry.Seshadri.Projective.OrdinaryQuadraticQuartic
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme} {M : X.Modules}
lemma quarticCombination_coefficient
    (g : X ⟶ Spec (CommRingCat.of K)) (k : K →+* Γ(X, ⊤))
    (s : Option σ → (O X ⟶ M)) (U : X.affineOpens)
    (hU : U.1 ≤ SectionOpens.isoOpen (s none))
    (hk : ∀ c : K, U.1.topIso.hom (U.1.ι.appTop (k c)) = openScalars g U.1 c)
    (v : QuarticIndex σ → K) :
    let _ : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
    U.1.topIso.hom (coefficient
      (sectionFrameOn (powerSection (s none) 4) U.1
        (hU.trans (sectionOpen_le_powerSection (s none) 4)))
      (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s) v))) =
      quarticCombination (affineSectionRatios s U hU) v := by
  let : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
  simp only [sectionCombination, restrictSection_sum, coefficient_sum,
    map_sum, coefficient_restrict_scalar_comp, map_mul, hk]
  unfold quarticCombination
  apply Finset.sum_congr rfl
  intro j hj
  rw [doublePointQuartics, quarticSection_normalized (s none) _ _ _ _ U.1 hU]
  simp only [map_mul, affineSectionRatios, quarticValue, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_quartic_ordinary_quadratic (S : Surface)
    (L : LineBundle S.scheme) (hL : LineBundle.IsAmple S.scheme L) :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf d),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ y : S.scheme, ∃ U : S.scheme.affineOpens, y ∈ U.1 ∧
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
        let k := S.structureMap.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        let _ : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
        ∃ ρ : Γ(S.scheme, U.1) →ₐ[ℂ] ℂ,
        ∃ τ : Γ(S.scheme, U.1) →ₐ[ℂ] JetAlgebra (Fin 2) ℂ 3,
        ∃ v : QuarticIndex (Fin N) → ℂ,
          (∀ x : S.scheme, x ∉ centeredOpen s ↔ x = y) ∧
          IsIntegral (doublePointQuarticIdeal k s hs v).subscheme ∧
          Smooth (((doublePointQuarticIdeal k s hs v).comap (centeredOpen s).ι).subschemeι ≫
            (centeredOpen s).ι ≫ S.structureMap) ∧
          RingHom.ker τ = (RingHom.ker ρ)^3 ∧
          (∀ f, jetAugment 3 (by decide) (τ f) = ρ f) ∧
          let f := U.1.topIso.hom (coefficient
            (sectionFrameOn (powerSection (s none) 4) U.1
              (hU.trans (sectionOpen_le_powerSection (s none) 4)))
            (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s) v)))
          f ∈ (RingHom.ker ρ)^2 ∧ discriminant (τ f) ≠ 0 := by
  obtain ⟨d, hd, N, n, s, hs, e, y, hy, hc, hall⟩ := S.ample_quartic_integral L hL
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let := hc
  have hbase : sectionsMorphism k s hs ≫ projectiveToSpec = S.structureMap := by
    change _ ≫ projectiveBase = _
    exact (sectionsMorphism_over _ s hs).trans (toSpec_scalarMap S.structureMap)
  obtain ⟨U, hyU, hU, i, ρ, τ, hρ, hτ, haug, hi, het, hk⟩ :=
    exists_centered_rational_jet S.structureMap k s hs hbase y ((hy y).mpr rfl)
  let : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
  let a := affineSectionRatios s U hU
  let P := discriminantPolynomial a τ
  have hP : P ≠ 0 := discriminantPolynomial_ne_zero a
    (affineSectionRatios_none s U hU) τ (i 0) (i 1) (hi 0) (hi 1)
  let Q := rename e.symm P
  have hQ : Q ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.renameEquiv ℂ e.symm).injective (by simpa using h))
  obtain ⟨v, hv, hint, hsm⟩ := hall Q hQ
  refine ⟨d, hd, N, s, hs, y, U, hyU, hU, ρ, τ, v ∘ e.symm,
    hy, hint, hsm, hτ, haug, ?_⟩
  dsimp only
  rw [quarticCombination_coefficient S.structureMap k s U hU hk]
  refine ⟨quarticCombination_mem_square a ρ hρ _, ?_⟩
  rw [← discriminantPolynomial_eval]
  exact fun hz => hv (by simpa only [Q, P, aeval_rename] using hz)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 371: OAI.AlgebraicGeometry.Seshadri.Nodal.EtaleNodalDivisor
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
open MaximalSeshadri.AnalyticCoordinates
open scoped Topology
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_integral_nodal_section_framed_etale (S : Surface)
    (L : LineBundle S.scheme) (hL : LineBundle.IsAmple S.scheme L) :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf d),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ y : S.scheme, ∃ U : S.scheme.affineOpens, ∃ hyU : y ∈ U.1,
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
      ∃ _ : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ t : Fin 2 → Γ(S.scheme,U.1),
        (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale ∧
        let k := S.structureMap.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        let _ : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
        ∃ v : QuarticIndex (Fin N) → ℂ,
          (∀ x : S.scheme, x ∉ centeredOpen s ↔ x = y) ∧
          IsIntegral (doublePointQuarticIdeal k s hs v).subscheme ∧
          topologicalKrullDim (doublePointQuarticIdeal k s hs v).subscheme = 1 ∧
          InvertiblePullbackIdeal (doublePointQuarticIdeal k s hs v) (𝟙 S.scheme) ∧
          y ∈ (doublePointQuarticIdeal k s hs v).support ∧
          sectionCombination k (doublePointQuartics s) v ≠ 0 ∧
          Smooth (((doublePointQuarticIdeal k s hs v).comap (centeredOpen s).ι).subschemeι ≫
            (centeredOpen s).ι ≫ S.structureMap) ∧
          let f := U.1.topIso.hom (coefficient
            (sectionFrameOn (powerSection (s none) 4) U.1
              (hU.trans (sectionOpen_le_powerSection (s none) 4)))
            (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s) v)))
          ∃ q : (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
            ringKrullDim Γ(S.scheme,U.1) ≤ 2 ∧ (Ideal.span {f}).IsPrime ∧
            f ≠ 0 ∧ q 0 f = 0 ∧
            RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal ∧
            ∃ hq : (∀ a, AnalyticAt ℂ (fun z => q z a) 0),
            ∃ u : (ℂ × ℂ) → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
              (∀ᶠ z in 𝓝 0, q z f = u z*z.1*z.2) ∧
              (∃ i : Fin 2 → Fin N, ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
                HasFDerivAt (fun z =>
                  (q z (-affineSectionRatios s U hU (some (i 1))),
                   q z (-affineSectionRatios s U hU (some (i 0)))))
                  (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
              (∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
                (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                (analyticTaylor q hq).toRingHom) =
                  (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal^n ∧
                Function.Surjective ((Ideal.Quotient.mk
                  (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                  (analyticTaylor q hq).toRingHom)) ∧
              Function.Injective (analyticTaylor q hq) ∧
              ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn q V := by
  obtain ⟨d, hd, N, n, s, hs, e, y, hy, hc, hall⟩ := S.ample_quartic_integral L hL
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let := hc
  have hbase : sectionsMorphism k s hs ≫ projectiveToSpec = S.structureMap := by
    change _ ≫ projectiveBase = _
    exact (sectionsMorphism_over k s hs).trans (toSpec_scalarMap S.structureMap)
  obtain ⟨W,hyW,⟨eW⟩⟩ := L.locallyRankOne y
  obtain ⟨U, hyU, hUW, hU, i, ρ, τ, hρ, hτ, haug, hi, het, hk⟩ :=
    exists_centered_rational_jet_in_open S.structureMap k s hs hbase y ((hy y).mpr rfl) W hyW
  let : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
  let a := affineSectionRatios s U hU
  let P := discriminantPolynomial a τ
  have hP : P ≠ 0 := discriminantPolynomial_ne_zero a
    (affineSectionRatios_none s U hU) τ (i 0) (i 1) (hi 0) (hi 1)
  let Q := rename e.symm P
  have hQ : Q ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.renameEquiv ℂ e.symm).injective (by simpa using h))
  obtain ⟨v, hv, hint, hsm⟩ := hall Q hQ
  let f := quarticCombination a (v ∘ e.symm)
  have hf : f ∈ (RingHom.ker ρ)^2 := quarticCombination_mem_square a ρ hρ _
  have hdisc : discriminant (τ f) ≠ 0 := by
    rw [← discriminantPolynomial_eval]
    exact fun hz => hv (by simpa only [Q, P, aeval_rename] using hz)
  let : Algebra (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) :=
    (eval₂Hom (openScalars S.structureMap U.1) (fun j => -a (some (i j)))).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      exact (eval₂Hom_C (openScalars S.structureMap U.1) _ c).symm)
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) := het
  have hρx (j : Fin 2) : ρ (algebraMap (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) (X j)) = 0 := by
    change ρ ((eval₂Hom _ _) (X j)) = 0
    rw [eval₂Hom_X', map_neg, hρ, neg_zero]
  have hτx (j : Fin 2) : τ (algebraMap (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) (X j)) =
      Ideal.Quotient.mk _ (X j) := by
    change τ ((eval₂Hom _ _) (X j)) = _
    rw [eval₂Hom_X', map_neg, hi, neg_neg]
  obtain ⟨q,hq₀,hq,u,hu,hu₀,heq,⟨E,hE⟩,V,hV,hV₀,hinj⟩ :=
    etale_ordinary_node_realization ρ hρx τ hτ.ge hτx f hf hdisc
  have hjets := analyticTaylor_exactJets q hq E hE
  let : Nonempty U.1 := ⟨⟨y,hyU⟩⟩
  let : IsNoetherianRing Γ(S.scheme, U.1) := IsLocallyNoetherian.component_noetherian U
  have hinjective : Function.Injective (analyticTaylor q hq) :=
    exactJets_injective (q 0) (analyticTaylor q hq) (fun n => (hjets n).1)
  have hfn : f ≠ 0 := by
    intro he
    apply hdisc
    simp [he, discriminant]
  have hf0 : q 0 f = 0 := by
    rw [hq₀]
    exact (Ideal.pow_le_self (by decide : 2 ≠ 0) hf)
  have hsne : sectionCombination k (doublePointQuartics s) (v ∘ e.symm) ≠ 0 := by
    intro hz
    apply hfn
    dsimp only [f, a]
    rw [← quarticCombination_coefficient S.structureMap k s U hU hk,
      hz, restrictSection_zero, coefficient_zero, map_zero]
  have combination_eq := sectionCombination_extend_zero k (augmentedQuartics s) (v ∘ e.symm)
  have ideal_eq : (doublePointQuarticIdeal k s hs (v ∘ e.symm)).ideal U =
      Ideal.span {U.1.topIso.hom (coefficient
        (sectionFrameOn (powerSection (s none) 4) U.1
          (hU.trans (sectionOpen_le_powerSection (s none) 4)))
        (restrictSection U.1.ι
          (sectionCombination k (doublePointQuartics s) (v ∘ e.symm))))} :=
    (sectionIdeal_on_any_frame k (augmentedQuartics s) (augmentedQuartics_cover s hs)
      (fun index => index.elim 0 (v ∘ e.symm)) U
      (sectionFrameOn (powerSection (s none) 4) U.1
        (hU.trans (sectionOpen_le_powerSection (s none) 4)))).trans
      (congrArg (fun sectionValue : O S.scheme ⟶ ((L.pow d).pow 4).sheaf =>
        Ideal.span {U.1.topIso.hom (coefficient
          (sectionFrameOn (powerSection (s none) 4) U.1
            (hU.trans (sectionOpen_le_powerSection (s none) 4)))
          (restrictSection U.1.ι sectionValue))}) combination_eq)
  have hcart : InvertiblePullbackIdeal (doublePointQuarticIdeal k s hs (v ∘ e.symm))
      (𝟙 S.scheme) := by
    apply sectionIdeal_effective_cartier ((L.pow d).pow 4)
    intro zero_eq
    exact hsne (combination_eq.symm.trans zero_eq)
  have hsupport : y ∈ (doublePointQuarticIdeal k s hs (v ∘ e.symm)).support := by
    apply idealSheaf_mem_support_of_prime _ U y hyU
    rw [ideal_eq]
    rw [quarticCombination_coefficient S.structureMap k s U hU hk,
      ← centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ]
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hf
  let : IsIntegral (doublePointQuarticIdeal k s hs (v ∘ e.symm)).subscheme := hint
  have hprime := ideal_prime_of_integral_subscheme
    (doublePointQuarticIdeal k s hs (v ∘ e.symm)) U y hyU hsupport
  rw [ideal_eq] at hprime
  have hdim : topologicalKrullDim
      (doublePointQuarticIdeal k s hs (v ∘ e.symm)).subscheme = 1 := by
    apply le_antisymm
    · let : IsClosedImmersion (show S.scheme ⟶
          Proj (PolyGrade ℂ (Fin (S.embeddingDimension + 1))) from S.embedding) :=
        S.closedImmersion
      apply sectionIdeal_dimension_le_one S.structureMap S.embedding S.overComplex
        ((L.pow d).pow 4)
      intro zero_eq
      exact hsne (combination_eq.symm.trans zero_eq)
    · have hfp : (Ideal.span {f}).IsPrime := by
        dsimp only [f,a]
        rw [← quarticCombination_coefficient S.structureMap k s U hU hk]
        exact hprime
      let := hfp
      have hd := MaximalSeshadri.NodalLocal.nodal_principal_dimension_eq_one
        (MaximalSeshadri.EtaleDimension.etale_surface_dimension_le ℂ _)
        q hq (hjets 2).2 f hfn u hu hu₀ heq
      have H := subscheme_dimension_ge_affine_chart
        (doublePointQuarticIdeal k s hs (v ∘ e.symm)) U
      rw [ideal_eq] at H
      have he := quarticCombination_coefficient S.structureMap k s U hU hk (v ∘ e.symm)
      have dimension_eq := congrArg (fun coefficientValue : Γ(S.scheme,U.1) =>
        ringKrullDim (Γ(S.scheme,U.1) ⧸ Ideal.span {coefficientValue})) he
      exact (dimension_eq.trans hd) ▸ H
  refine ⟨d, hd, N, s, hs, y, U, hyU, hU, frameOnSmaller eW U.1 hUW, (fun j => -a (some (i j))), het, v ∘ e.symm, hy, hint, hdim, hcart, hsupport, hsne, hsm, q,
    MaximalSeshadri.EtaleDimension.etale_surface_dimension_le ℂ _, hprime, ?_, ?_, ?_,
    hq, u, hu, hu₀, ?_, ⟨i,E,?_⟩, ?_, hinjective, V,hV,hV₀,hinj⟩
  · dsimp only
    rwa [quarticCombination_coefficient S.structureMap k s U hU hk]
  · dsimp only
    rwa [quarticCombination_coefficient S.structureMap k s U hU hk]
  · rw [hq₀]
    exact centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ
  · dsimp only
    rw [quarticCombination_coefficient S.structureMap k s U hU hk]
    exact heq
  · simpa only [RingHom.algebraMap_toAlgebra, eval₂Hom_X'] using hE
  · intro n
    have hn := hjets n
    rw [hq₀, centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ] at hn
    exact hn
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 372: OAI.AlgebraicGeometry.Seshadri.Interpolation.EtaleQuadrilateral
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
theorem Surface.exists_all_section_quadrilateral_etale (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : S.scheme, ∃ U : S.scheme.affineOpens, ∃ hyU : y ∈ U.1,
      ∃ _ : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ t : Fin 2 → Γ(S.scheme,U.1),
        (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale ∧
      letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
      ∃ q : (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
        RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal ∧
        ∃ hq : ∀ b, AnalyticAt ℂ (fun z => q z b) 0,
        (∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
          (analyticTaylor q hq).toRingHom) = (RingHom.ker (q 0))^n ∧
          Function.Surjective ((Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
          (analyticTaylor q hq).toRingHom)) ∧
        Function.Injective (analyticTaylor q hq) ∧
        (∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn q V) ∧
        ∀ (a : ℕ) (_ : 0 < a) (t : O S.scheme ⟶ (L.pow a).sheaf) (_ : t ≠ 0)
          (eA : (L.pow a).sheaf.restrict U.1.ι ≅ O U.1.toScheme)
          (w : ℝ) (_ : 0 < w) (p : Exponent),
          LexInitial (bivariateCoeff (bivariateTaylor q hq (affineCoefficient U eA t))) w p →
          ((p.1:ℝ),(p.2:ℝ)) ∈ nodeQuadrilateral
            ((a:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)*w/(1+w)))
            ((a:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)/(1+w))) ((a:ℝ)/d) := by
  obtain ⟨d,hd,N,s,hs,y,U,hyU,hU,eL,t,het,v,hy,hint,hdim,hcart,hsup,hsne,hsm,q,
    hR,hprime,hfn,hf0,hq0,hq,u,hu,hu0,hnode,hder,hjets,hinj,hV⟩ :=
    S.ample_integral_nodal_section_framed_etale L hL
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
  let : IsIntegral (doublePointQuarticIdeal k s hs v).subscheme := hint
  have hjets' := hjets
  rw [← hq0] at hjets'
  refine ⟨d*4,by omega,y,U,hyU,eL,t,het,q,hq0,hq,hjets',hinj,hV,?_⟩
  have hc : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) =
      sectionCombination k (doublePointQuartics s) v := by
    rw [sectionCombination_extend_zero]
    rfl
  have hn : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) ≠ 0 := by rwa [hc]
  let eM := sectionFrameOn (powerSection (s none) 4) U.1
    (hU.trans (sectionOpen_le_powerSection (s none) 4))
  have integralSection : IsIntegral (sectionIdeal k (augmentedQuartics s) (augmentedQuartics_cover s hs)
      (fun j => j.elim 0 v)).subscheme := hint
  have H := @generated_nodal_all_section_quadrilateral S L hL ((L.pow d).pow 4) (d*4)
    (by omega) (linePowerMul L d 4) _ _ k (augmentedQuartics s) (augmentedQuartics_cover s hs)
    (fun j => j.elim 0 v) hn integralSection hdim U y hyU hsup eL eM hR q hq hjets' u hu hu0
  apply H
  · filter_upwards [hnode] with point hpoint
    exact (congrArg (fun sectionValue => q point (affineCoefficient U eM sectionValue)) hc).trans hpoint
  · exact (congrArg (fun sectionValue => q 0 (affineCoefficient U eM sectionValue)) hc).trans hf0
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 373: OAI.AlgebraicGeometry.Seshadri.Interpolation.ConvergentSeries
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
open scoped BigOperators Topology
open Filter Set
abbrev Exponent := ℕ × ℕ
noncomputable def monomialDeriv (n a : ℕ) (x : ℂ) : ℂ :=
  (n.descFactorial a : ℂ) * x ^ (n - a)
lemma monomialDeriv_eq (n a : ℕ) :
    monomialDeriv n a = iteratedDeriv a (fun x : ℂ => x ^ n) := by
  ext x
  simp only [monomialDeriv, iteratedDeriv_pow]
lemma deriv_monomialDeriv (n a : ℕ) :
    deriv (monomialDeriv n a) = monomialDeriv n (a + 1) := by
  simp only [monomialDeriv_eq, iteratedDeriv_succ]
lemma differentiable_monomialDeriv (n a : ℕ) :
    Differentiable ℂ (monomialDeriv n a) := by
  unfold monomialDeriv
  fun_prop
noncomputable def seriesPartial (c : Exponent → ℂ) (a b : ℕ) (x z : ℂ) : ℂ :=
  ∑' p : Exponent, c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z
noncomputable def seriesEval (c : Exponent → ℂ) (x z : ℂ) : ℂ :=
  ∑' p : Exponent, c p * x ^ p.1 * z ^ p.2
lemma seriesPartial_zero (c : Exponent → ℂ) : seriesPartial c 0 0 = seriesEval c := by
  ext x z
  simp [seriesPartial, seriesEval, monomialDeriv]
noncomputable def derivativeMajorant (c : Exponent → ℂ) (R : ℝ) (a b : ℕ)
    (p : Exponent) : ℝ :=
  ‖c p‖ * ((p.1.descFactorial a : ℝ) * R ^ (p.1 - a)) *
    ((p.2.descFactorial b : ℝ) * R ^ (p.2 - b))
def DerivativeSummable (c : Exponent → ℂ) (R : ℝ) : Prop :=
  ∀ a b : ℕ, Summable (derivativeMajorant c R a b)
lemma norm_monomialDeriv_le (n a : ℕ) (x : ℂ) (R : ℝ) (hx : ‖x‖ ≤ R) :
    ‖monomialDeriv n a x‖ ≤ (n.descFactorial a : ℝ) * R ^ (n - a) := by
  simp only [monomialDeriv, norm_mul, norm_natCast, norm_pow]
  gcongr
lemma norm_seriesTerm_le (c : Exponent → ℂ) (R : ℝ) (a b : ℕ) (p : Exponent)
    (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z‖ ≤
      derivativeMajorant c R a b p := by
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_monomialDeriv_le _ _ _ _ hx)
    (norm_nonneg _)) (norm_monomialDeriv_le _ _ _ _ hz) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      ((norm_nonneg x).trans hx) _)))
lemma summable_seriesPartial (c : Exponent → ℂ) (R : ℝ) (hs : DerivativeSummable c R)
    (a b : ℕ) (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun p : Exponent => c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z) :=
  (hs a b).of_norm_bounded (fun p => norm_seriesTerm_le c R a b p x z hx hz)
lemma deriv_seriesPartial_left (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ ≤ R) :
    deriv (fun w => seriesPartial c a b w z) x = seriesPartial c (a + 1) b x z := by
  have hsum := Complex.hasSum_deriv_of_summable_norm (hs a b)
    (U := Metric.ball (0 : ℂ) R)
    (F := fun p : Exponent => fun w : ℂ => c p * monomialDeriv p.1 a w *
      monomialDeriv p.2 b z)
    (fun p => ((differentiable_monomialDeriv p.1 a).const_mul (c p)).mul_const
      (monomialDeriv p.2 b z) |>.differentiableOn)
    Metric.isOpen_ball
    (fun p w hw => norm_seriesTerm_le c R a b p w z
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hw).le) hz)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have he (p : Exponent) :
      deriv (fun w : ℂ => c p * monomialDeriv p.1 a w * monomialDeriv p.2 b z) x =
        c p * monomialDeriv p.1 (a + 1) x * monomialDeriv p.2 b z := by
    rw [deriv_mul_const_field, deriv_const_mul_field, deriv_monomialDeriv]
  simpa only [seriesPartial, he] using hsum.tsum_eq.symm
lemma deriv_seriesPartial_right (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ < R) :
    deriv (fun w => seriesPartial c a b x w) z = seriesPartial c a (b + 1) x z := by
  have hsum := Complex.hasSum_deriv_of_summable_norm (hs a b)
    (U := Metric.ball (0 : ℂ) R)
    (F := fun p : Exponent => fun w : ℂ => c p * monomialDeriv p.1 a x *
      monomialDeriv p.2 b w)
    (fun p => ((differentiable_monomialDeriv p.2 b).const_mul
      (c p * monomialDeriv p.1 a x)).differentiableOn)
    Metric.isOpen_ball
    (fun p w hw => norm_seriesTerm_le c R a b p x w hx
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hw).le))
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have he (p : Exponent) :
      deriv (fun w : ℂ => c p * monomialDeriv p.1 a x * monomialDeriv p.2 b w) z =
        c p * monomialDeriv p.1 a x * monomialDeriv p.2 (b + 1) z := by
    rw [deriv_const_mul_field, deriv_monomialDeriv]
  simpa only [seriesPartial, he] using hsum.tsum_eq.symm
lemma iteratedDeriv_series_left (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv a (fun w => seriesEval c w z) x = seriesPartial c a 0 x z := by
  induction a generalizing x with
  | zero => simp [← seriesPartial_zero]
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv a (fun w => seriesEval c w z) =ᶠ[𝓝 x]
        (fun w => seriesPartial c a 0 w z) := by
      filter_upwards [((continuous_norm.tendsto x).eventually (gt_mem_nhds hx))] with w hw
      exact ih w hw
    rw [he.deriv_eq]
    exact deriv_seriesPartial_left c R hs a 0 x z hx hz.le
lemma iteratedDeriv_series_right (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv b (fun w => seriesPartial c a 0 x w) z = seriesPartial c a b x z := by
  induction b generalizing z with
  | zero => rfl
  | succ b ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv b (fun w => seriesPartial c a 0 x w) =ᶠ[𝓝 z]
        (fun w => seriesPartial c a b x w) := by
      filter_upwards [((continuous_norm.tendsto z).eventually (gt_mem_nhds hz))] with w hw
      exact ih w hw
    rw [he.deriv_eq]
    exact deriv_seriesPartial_right c R hs a b x z hx.le hz
theorem mixedDeriv_seriesEval (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv b (fun v => iteratedDeriv a (fun u => seriesEval c u v) x) z =
      seriesPartial c a b x z := by
  have he : (fun v => iteratedDeriv a (fun u => seriesEval c u v) x) =ᶠ[𝓝 z]
      (fun v => seriesPartial c a 0 x v) := by
    filter_upwards [((continuous_norm.tendsto z).eventually (gt_mem_nhds hz))] with v hv
    exact iteratedDeriv_series_left c R hs a x v hx hv
  rw [he.iteratedDeriv_eq b]
  exact iteratedDeriv_series_right c R hs a b x z hx hz
def AbsolutelyConvergentAt (c : Exponent → ℂ) (R : ℝ) : Prop :=
  Summable (fun p : Exponent => ‖c p‖ * R ^ (p.1 + p.2))
def ConvergentSeries (c : Exponent → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ AbsolutelyConvergentAt c R
lemma descFactorial_radius_le (n a : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    (n.descFactorial a : ℝ) * ρ ^ (n - a) ≤
      (n : ℝ) ^ a * (ρ ^ n / ρ ^ a) := by
  by_cases h : a ≤ n
  · have he : ρ ^ (n - a) = ρ ^ n / ρ ^ a := by
      apply (eq_div_iff (pow_ne_zero _ hρ.ne')).2
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n a)
      (pow_nonneg hρ.le _)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
    positivity
theorem derivativeSummable_of_absolute (c : Exponent → ℂ) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hsmall : ρ < R)
    (hc : AbsolutelyConvergentAt c R) : DerivativeSummable c ρ := by
  let C : ℝ := ∑' p : Exponent, ‖c p‖ * R ^ (p.1 + p.2)
  have hC : 0 ≤ C := tsum_nonneg (fun p => by positivity)
  have hb (p : Exponent) : ‖c p‖ ≤ C / R ^ (p.1 + p.2) := by
    apply (le_div_iff₀ (pow_pos hR _)).2
    exact hc.le_tsum p (fun p _ => by positivity)
  have ht0 : 0 ≤ ρ / R := div_nonneg hρ.le hR.le
  have ht : ‖ρ / R‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ht0]
    exact (div_lt_one hR).2 hsmall
  intro a b
  have hsum := ((summable_pow_mul_geometric_of_norm_lt_one a ht).mul_of_nonneg
    (summable_pow_mul_geometric_of_norm_lt_one b ht)
    (fun n => by positivity) (fun n => by positivity)).mul_left (C / (ρ ^ a * ρ ^ b))
  refine Summable.of_nonneg_of_le (fun p => by unfold derivativeMajorant; positivity)
    (fun p => ?_) hsum
  unfold derivativeMajorant
  calc
    _ ≤ (C / R ^ (p.1 + p.2)) *
        ((p.1 : ℝ) ^ a * (ρ ^ p.1 / ρ ^ a)) *
        ((p.2 : ℝ) ^ b * (ρ ^ p.2 / ρ ^ b)) := by
      apply mul_le_mul _ (descFactorial_radius_le p.2 b ρ hρ) (by positivity) (by positivity)
      exact mul_le_mul (hb p) (descFactorial_radius_le p.1 a ρ hρ)
        (by positivity) (by positivity)
    _ = C / (ρ ^ a * ρ ^ b) *
        ((p.1 : ℝ) ^ a * (ρ / R) ^ p.1 * ((p.2 : ℝ) ^ b * (ρ / R) ^ p.2)) := by
      rw [pow_add, div_pow, div_pow]
      ring
lemma derivativeSummable_of_norm_le (c d : Exponent → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hd : DerivativeSummable d R) (hcd : ∀ p, ‖c p‖ ≤ ‖d p‖) : DerivativeSummable c R := by
  intro a b
  refine Summable.of_nonneg_of_le (fun p => by unfold derivativeMajorant; positivity)
    (fun p => ?_) (hd a b)
  unfold derivativeMajorant
  gcongr
  exact hcd p
theorem mixedDeriv_limit_of_coefficients {α : Type*} (l : Filter α)
    (c : α → Exponent → ℂ) (c₀ d : Exponent → ℂ) (R : ℝ) (hR : 0 < R)
    (hd : DerivativeSummable d R)
    (hlim : ∀ p, Tendsto (fun v => c v p) l (𝓝 (c₀ p)))
    (hb : ∀ᶠ v in l, ∀ p, ‖c v p‖ ≤ ‖d p‖)
    (a b : ℕ) (x z : ℂ) (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    Tendsto (fun v => iteratedDeriv b (fun y => iteratedDeriv a
      (fun w => seriesEval (c v) w y) x) z) l (𝓝 (seriesPartial c₀ a b x z)) := by
  have hsum := tendsto_tsum_of_dominated_convergence (hd a b)
    (fun p => ((hlim p).mul_const (monomialDeriv p.1 a x)).mul_const
      (monomialDeriv p.2 b z))
    (hb.mono (fun v hv p => (norm_seriesTerm_le (c v) R a b p x z hx.le hz.le).trans (by
      unfold derivativeMajorant
      gcongr
      exact hv p)))
  apply hsum.congr'
  filter_upwards [hb] with v hv
  exact (mixedDeriv_seriesEval (c v) R (derivativeSummable_of_norm_le _ _ _ hR.le hd hv)
    a b x z hx hz).symm
end MaximalSeshadri.Interpolation
end
end
section -- MOD 374: OAI.AlgebraicGeometry.Seshadri.Interpolation.WeightedRescaling
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
open scoped BigOperators Topology
open Filter Set
noncomputable def exponentWeight (t : ℝ) (p : Exponent) : ℝ := p.1 + t * p.2
def StrictInitial (c : Exponent → ℂ) (t : ℝ) (e : Exponent) : Prop :=
  c e ≠ 0 ∧ ∀ p, c p ≠ 0 → p ≠ e → exponentWeight t e < exponentWeight t p
noncomputable def rescaleCoeff (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (s : ℝ) (p : Exponent) : ℂ :=
  c p * ((s ^ (exponentWeight t p - exponentWeight t e) : ℝ) : ℂ)
lemma norm_rescaleCoeff_mono (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (he : StrictInitial c t e) (s s₀ : ℝ) (hs : 0 ≤ s) (hss : s ≤ s₀) (p : Exponent) :
    ‖rescaleCoeff c t e s p‖ ≤ ‖rescaleCoeff c t e s₀ p‖ := by
  by_cases hp : c p = 0
  · simp [rescaleCoeff, hp]
  have hw : 0 ≤ exponentWeight t p - exponentWeight t e := by
    by_cases hpe : p = e
    · simp [hpe]
    · exact (sub_pos.mpr (he.2 p hp hpe)).le
  simp only [rescaleCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hs _), abs_of_nonneg (Real.rpow_nonneg (hs.trans hss) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hss hw) (norm_nonneg _)
lemma rescaleCoeff_eq_scaled (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (s : ℝ) (hs : 0 < s) (p : Exponent) :
    rescaleCoeff c t e s p = (((s ^ exponentWeight t e)⁻¹ : ℝ) : ℂ) *
      c p * (s : ℂ) ^ p.1 * ((s ^ t : ℝ) : ℂ) ^ p.2 := by
  rw [rescaleCoeff, Real.rpow_sub hs, exponentWeight, Real.rpow_add hs,
    Real.rpow_natCast, Real.rpow_mul_natCast hs.le]
  push_cast
  ring
lemma absolute_rescaleCoeff (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (R K s : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K) (hs : 0 < s)
    (hc : AbsolutelyConvergentAt c R) (hx : s * K ≤ R) (hz : s ^ t * K ≤ R) :
    AbsolutelyConvergentAt (rescaleCoeff c t e s) K := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    (hc.mul_left (s ^ exponentWeight t e)⁻¹)
  rw [rescaleCoeff_eq_scaled c t e s hs, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_nonneg (Real.rpow_nonneg hs.le _),
    abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hs.le _))]
  calc
    _ = (s ^ exponentWeight t e)⁻¹ * ‖c p‖ * ((s * K) ^ p.1 * (s ^ t * K) ^ p.2) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ ≤ (s ^ exponentWeight t e)⁻¹ * (‖c p‖ * R ^ (p.1 + p.2)) := by
      rw [pow_add]
      calc
        _ ≤ (s ^ exponentWeight t e)⁻¹ * ‖c p‖ * (R ^ p.1 * R ^ p.2) := by
          gcongr
        _ = _ := by ring
noncomputable def initialCoeff (c : Exponent → ℂ) (e : Exponent) (p : Exponent) : ℂ :=
  if p = e then c e else 0
lemma rescaleCoeff_tendsto (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (he : StrictInitial c t e) (p : Exponent) :
    Tendsto (fun s => rescaleCoeff c t e s p) (𝓝 (0 : ℝ)) (𝓝 (initialCoeff c e p)) := by
  by_cases hp : p = e
  · subst p
    simp [rescaleCoeff, initialCoeff]
  by_cases hc : c p = 0
  · simp [rescaleCoeff, initialCoeff, hp, hc]
  have hw := sub_pos.mpr (he.2 p hc hp)
  have hr := (Real.continuous_rpow_const hw.le).tendsto (0 : ℝ)
  rw [Real.zero_rpow hw.ne'] at hr
  simpa [rescaleCoeff, initialCoeff, hp] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).const_mul (c p)
lemma seriesPartial_initialCoeff (c : Exponent → ℂ) (e : Exponent) (a b : ℕ) (x z : ℂ) :
    seriesPartial (initialCoeff c e) a b x z =
      c e * monomialDeriv e.1 a x * monomialDeriv e.2 b z := by
  unfold seriesPartial
  rw [tsum_eq_single e (fun p hp => by simp [initialCoeff, hp])]
  simp [initialCoeff]
theorem mixedDeriv_rescale_tendsto (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (ht : 0 < t) (he : StrictInitial c t e) (hc : ConvergentSeries c)
    (a b : ℕ) (x z : ℂ) :
    Tendsto (fun s => iteratedDeriv b (fun y => iteratedDeriv a
      (fun w => seriesEval (rescaleCoeff c t e s) w y) x) z)
      (𝓝[>] (0 : ℝ)) (𝓝 (c e * monomialDeriv e.1 a x * monomialDeriv e.2 b z)) := by
  obtain ⟨R, hR, hc⟩ := hc
  let K : ℝ := max ‖x‖ ‖z‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hx : ‖x‖ < K := by dsimp [K]; linarith [le_max_left ‖x‖ ‖z‖]
  have hz : ‖z‖ < K := by dsimp [K]; linarith [le_max_right ‖x‖ ‖z‖]
  have h₁ : Tendsto (fun s : ℝ => s * (2 * K)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).mul_const (2 * K)
  have h₂ : Tendsto (fun s : ℝ => s ^ t * (2 * K)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow ht.ne'] using
      ((Real.continuous_rpow_const ht.le).tendsto (0 : ℝ)).mul_const (2 * K)
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s * (2 * K) < R ∧ s ^ t * (2 * K) < R := by
    filter_upwards [self_mem_nhdsWithin,
        ((h₁.eventually (gt_mem_nhds hR)).filter_mono nhdsWithin_le_nhds),
        ((h₂.eventually (gt_mem_nhds hR)).filter_mono nhdsWithin_le_nhds)] with s hs h1 h2
    exact ⟨hs, h1, h2⟩
  obtain ⟨s₀, hs₀, hsx, hsz⟩ := hsmall.exists
  have habs := absolute_rescaleCoeff c t e R (2 * K) s₀ hR.le (by positivity)
    hs₀ hc hsx.le hsz.le
  have hdom := derivativeSummable_of_absolute (rescaleCoeff c t e s₀) (2 * K) K
    (by positivity) hK (by linarith) habs
  have hb : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p,
      ‖rescaleCoeff c t e s p‖ ≤ ‖rescaleCoeff c t e s₀ p‖ := by
    filter_upwards [self_mem_nhdsWithin,
      ((eventually_lt_nhds hs₀).filter_mono nhdsWithin_le_nhds)] with s hs hss p
    exact norm_rescaleCoeff_mono c t e he s s₀ hs.le hss.le p
  simpa only [seriesPartial_initialCoeff] using
    mixedDeriv_limit_of_coefficients (𝓝[>] (0 : ℝ)) (rescaleCoeff c t e)
      (initialCoeff c e) (rescaleCoeff c t e s₀) K hK hdom
      (fun p => (rescaleCoeff_tendsto c t e he p).mono_left nhdsWithin_le_nhds)
      hb a b x z hx hz
lemma seriesEval_rescale (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (s : ℝ) (hs : 0 < s) (x z : ℂ) :
    seriesEval (rescaleCoeff c t e s) x z =
      (((s ^ exponentWeight t e)⁻¹ : ℝ) : ℂ) *
        seriesEval c ((s : ℂ) * x) (((s ^ t : ℝ) : ℂ) * z) := by
  unfold seriesEval
  rw [← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [rescaleCoeff_eq_scaled c t e s hs, mul_pow, mul_pow]
  ring
lemma iteratedDeriv_dilation (f : ℂ → ℂ) (s : ℂ) (a : ℕ) :
    iteratedDeriv a (fun x => f (s * x)) = fun x => s ^ a * iteratedDeriv a f (s * x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp only [smul_eq_mul, iteratedDeriv_succ, pow_succ]
    ring
lemma mixedDeriv_dilation (f : ℂ → ℂ → ℂ) (A s t : ℂ) (a b : ℕ) (x z : ℂ) :
    iteratedDeriv b (fun y => iteratedDeriv a (fun w => A * f (s * w) (t * y)) x) z =
      A * s ^ a * t ^ b *
        iteratedDeriv b (fun y => iteratedDeriv a (fun w => f w y) (s * x)) (t * z) := by
  have ha (y : ℂ) : iteratedDeriv a (fun w => A * f (s * w) (t * y)) x =
      A * (s ^ a * iteratedDeriv a (fun w => f w (t * y)) (s * x)) := by
    rw [iteratedDeriv_const_mul_field]
    congr 1
    exact congrFun (iteratedDeriv_dilation (fun w => f w (t * y)) s a) x
  simp_rw [ha, iteratedDeriv_const_mul_field]
  rw [congrFun (iteratedDeriv_dilation
    (fun y => iteratedDeriv a (fun w => f w y) (s * x)) t b) z]
  ring
lemma mixedDeriv_rescale (c : Exponent → ℂ) (t : ℝ) (e : Exponent)
    (s : ℝ) (hs : 0 < s) (a b : ℕ) (x z : ℂ) :
    iteratedDeriv b (fun y => iteratedDeriv a
      (fun w => seriesEval (rescaleCoeff c t e s) w y) x) z =
      (((s ^ exponentWeight t e)⁻¹ : ℝ) : ℂ) * (s : ℂ) ^ a * ((s ^ t : ℝ) : ℂ) ^ b *
        iteratedDeriv b (fun y => iteratedDeriv a (fun w => seriesEval c w y)
          ((s : ℂ) * x)) (((s ^ t : ℝ) : ℂ) * z) := by
  simp_rw [seriesEval_rescale c t e s hs]
  exact mixedDeriv_dilation _ _ _ _ _ _ _ _
lemma finiteJetColumn_const_mul (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (A : ℂ) (f : ℂ → ℂ → ℂ) :
    finiteJetColumn r m p (fun x z => A * f x z) = A • finiteJetColumn r m p f := by
  funext j
  simp only [finiteJetColumn, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp_rw [iteratedDeriv_const_mul_field]
  · simp
lemma finiteJetColumn_monomial (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (e : Exponent) (j : JetIndex r m) :
    finiteJetColumn r m p (fun x z => x ^ e.1 * z ^ e.2) j =
      if j.2.1.val + j.2.2.val < m then
        monomialDeriv e.1 j.2.1 (p j.1).1 * monomialDeriv e.2 j.2.2 (p j.1).2 else 0 := by
  unfold finiteJetColumn
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field, monomialDeriv_eq]
lemma rescale_jet_limit {ι : Type*} [Finite ι] (c : ι → Exponent → ℂ)
    (e : ι → Exponent) (t : ℝ) (ht : 0 < t)
    (he : ∀ i, StrictInitial (c i) t (e i)) (hc : ∀ i, ConvergentSeries (c i))
    (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (h : LinearIndependent ℂ (fun i => finiteJetColumn r m p
      (fun x z => x ^ (e i).1 * z ^ (e i).2))) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, LinearIndependent ℂ (fun i =>
      finiteJetColumn r m p (seriesEval (rescaleCoeff (c i) t (e i) s))) := by
  have hlim (i : ι) (j : JetIndex r m) :
      Tendsto (fun s => finiteJetColumn r m p
        (seriesEval (rescaleCoeff (c i) t (e i) s)) j) (𝓝[>] (0 : ℝ))
        (𝓝 (finiteJetColumn r m p
          (fun x z => c i (e i) * (x ^ (e i).1 * z ^ (e i).2)) j)) := by
    rw [finiteJetColumn_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, finiteJetColumn_monomial]
    unfold finiteJetColumn
    split_ifs with hj
    · simpa only [mul_assoc] using mixedDeriv_rescale_tendsto (c i) t (e i) ht
        (he i) (hc i) j.2.1 j.2.2 (p j.1).1 (p j.1).2
    · simp
  apply finite_jet_rank_persistence _ _ _ _ _ _ hlim
  simp_rw [finiteJetColumn_const_mul]
  simpa only [Pi.smul_def', Units.smul_def, Units.val_mk0] using
    h.units_smul (fun i => Units.mk0 (c i (e i)) (he i).1)
noncomputable def dilationJetScale (r m : ℕ) (a b : ℂ) :
    (JetIndex r m → ℂ) →ₗ[ℂ] (JetIndex r m → ℂ) :=
  LinearMap.pi fun j => (a ^ j.2.1.val * b ^ j.2.2.val) • LinearMap.proj j
lemma finiteJetColumn_rescale (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (c : Exponent → ℂ) (e : Exponent) (t s : ℝ) (hs : 0 < s) :
    finiteJetColumn r m p (seriesEval (rescaleCoeff c t e s)) =
      (((s ^ exponentWeight t e)⁻¹ : ℝ) : ℂ) •
        dilationJetScale r m (s : ℂ) ((s ^ t : ℝ) : ℂ)
          (finiteJetColumn r m (fun j => ((s : ℂ) * (p j).1,
            ((s ^ t : ℝ) : ℂ) * (p j).2)) (seriesEval c)) := by
  funext j
  simp only [finiteJetColumn, Pi.smul_apply, dilationJetScale, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  split_ifs with hj
  · rw [mixedDeriv_rescale c t e s hs]
    ring
  · simp
lemma rescale_jet_rank {ι : Type*} (c : ι → Exponent → ℂ) (e : ι → Exponent)
    (t s : ℝ) (hs : 0 < s) (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (h : LinearIndependent ℂ (fun i => finiteJetColumn r m p
      (seriesEval (rescaleCoeff (c i) t (e i) s)))) :
    LinearIndependent ℂ (fun i => finiteJetColumn r m
      (fun j => ((s : ℂ) * (p j).1, ((s ^ t : ℝ) : ℂ) * (p j).2)) (seriesEval (c i))) := by
  let A : ι → ℂˣ := fun i => Units.mk0 (((s ^ exponentWeight t (e i))⁻¹ : ℝ) : ℂ)
    (by exact_mod_cast inv_ne_zero (Real.rpow_pos_of_pos hs _).ne')
  simp_rw [finiteJetColumn_rescale r m p _ _ t s hs] at h
  apply LinearIndependent.of_comp (dilationJetScale r m (s : ℂ) ((s ^ t : ℝ) : ℂ))
  exact (LinearIndependent.units_smul_iff _ A).mp h
theorem initial_monomial_jet_transfer_strict {ι : Type*} [Finite ι]
    (c : ι → Exponent → ℂ) (e : ι → Exponent) (t : ℝ) (ht : 0 < t)
    (he : ∀ i, StrictInitial (c i) t (e i)) (hc : ∀ i, ConvergentSeries (c i))
    (r m : ℕ) (p : Fin r → ℂ × ℂ) (hp : Function.Injective p)
    (h : LinearIndependent ℂ (fun i => finiteJetColumn r m p
      (fun x z => x ^ (e i).1 * z ^ (e i).2))) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Fin r → ℂ × ℂ, Function.Injective q ∧
      (∀ j, ‖(q j).1‖ < ε ∧ ‖(q j).2‖ < ε) ∧
      LinearIndependent ℂ (fun i => finiteJetColumn r m q (seriesEval (c i))) := by
  have hl := rescale_jet_limit c e t ht he hc r m p h
  have hx (j : Fin r) : Tendsto (fun s : ℝ => (s : ℂ) * (p j).1)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const (p j).1
  have hz (j : Fin r) : Tendsto (fun s : ℝ => ((s ^ t : ℝ) : ℂ) * (p j).2)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hr := (Real.continuous_rpow_const ht.le).tendsto (0 : ℝ)
    simpa [Real.zero_rpow ht.ne'] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const (p j).2
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j : Fin r,
      ‖(s : ℂ) * (p j).1‖ < ε ∧ ‖((s ^ t : ℝ) : ℂ) * (p j).2‖ < ε := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [(((hx j).norm.eventually
      (by simpa using gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds),
      (((hz j).norm.eventually (by simpa using gt_mem_nhds hε)).filter_mono
        nhdsWithin_le_nhds)] with s hs ht
    exact ⟨hs, ht⟩
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hli, hn⟩ := (hpos.and (hl.and hnear)).exists
  refine ⟨fun j => ((s : ℂ) * (p j).1, ((s ^ t : ℝ) : ℂ) * (p j).2), ?_, hn,
    rescale_jet_rank c e t s hs r m p hli⟩
  intro i j hij
  apply hp
  apply Prod.ext
  · exact mul_left_cancel₀ (by exact_mod_cast hs.ne') (congrArg Prod.fst hij)
  · exact mul_left_cancel₀ (by exact_mod_cast (Real.rpow_pos_of_pos hs t).ne')
      (congrArg Prod.snd hij)
end MaximalSeshadri.Interpolation
end
end
section -- MOD 375: OAI.AlgebraicGeometry.Seshadri.Interpolation.InitialBasis
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
open scoped BigOperators Topology
open Filter Set
lemma DerivativeSummable.zero (R : ℝ) : DerivativeSummable 0 R := by
  intro a b
  convert (summable_zero : Summable (fun _ : Exponent => (0 : ℝ))) using 1
  ext p
  simp [derivativeMajorant]
lemma DerivativeSummable.add {c d : Exponent → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : DerivativeSummable c R) (hd : DerivativeSummable d R) :
    DerivativeSummable (c + d) R := by
  intro a b
  apply Summable.of_nonneg_of_le (fun p => by unfold derivativeMajorant; positivity)
    (fun p => ?_) ((hc a b).add (hd a b))
  simp only [derivativeMajorant, Pi.add_apply]
  calc
    _ ≤ (‖c p‖ + ‖d p‖) * ((p.1.descFactorial a : ℝ) * R ^ (p.1 - a)) *
        ((p.2.descFactorial b : ℝ) * R ^ (p.2 - b)) := by
      gcongr
      exact norm_add_le _ _
    _ = _ := by ring
lemma DerivativeSummable.smul {c : Exponent → ℂ} {R : ℝ}
    (hc : DerivativeSummable c R) (v : ℂ) : DerivativeSummable (v • c) R := by
  intro a b
  have hh : derivativeMajorant (v • c) R a b = fun p => ‖v‖ * derivativeMajorant c R a b p := by
    funext p
    simp only [derivativeMajorant, Pi.smul_apply, smul_eq_mul, norm_mul]
    ring
  rw [hh]
  exact (hc a b).mul_left ‖v‖
def derivativeSeriesSubmodule (R : ℝ) (hR : 0 ≤ R) : Submodule ℂ (Exponent → ℂ) where
  carrier := {c | DerivativeSummable c R}
  zero_mem' := DerivativeSummable.zero R
  add_mem' := DerivativeSummable.add hR
  smul_mem' v _ hc := hc.smul v
theorem exists_commonDerivativeRadius (V : Submodule ℂ (Exponent → ℂ))
    [FiniteDimensional ℂ V] (hc : ∀ c ∈ V, ConvergentSeries c) :
    ∃ R : ℝ, 0 < R ∧ ∀ c ∈ V, DerivativeSummable c R := by
  classical
  let b := Module.finBasis ℂ V
  have hh (i : Fin (Module.finrank ℂ V)) : ConvergentSeries (b i : Exponent → ℂ) :=
    hc _ (b i).property
  choose ρ hρ ha using hh
  have he : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ i, R < ρ i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (gt_mem_nhds (hρ i)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  obtain ⟨R, hR, hRi⟩ := (hp.and he).exists
  have hb (i) : DerivativeSummable (b i : Exponent → ℂ) R :=
    derivativeSummable_of_absolute _ (ρ i) R (hρ i) hR (hRi i) (ha i)
  refine ⟨R, hR, ?_⟩
  intro c hcV
  let f : V := ⟨c, hcV⟩
  let D := derivativeSeriesSubmodule R hR.le
  have hm : ((∑ i, b.repr f i • b i : V) : Exponent → ℂ) ∈ D := by
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact D.sum_mem (fun i _ => D.smul_mem _ (hb i))
  change DerivativeSummable ((∑ i, b.repr f i • b i : V) : Exponent → ℂ) R at hm
  simpa only [b.sum_repr f] using hm
noncomputable def seriesPartialMap (V : Submodule ℂ (Exponent → ℂ)) (R : ℝ)
    (hs : ∀ c ∈ V, DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) : V →ₗ[ℂ] ℂ where
  toFun f := seriesPartial f a b x z
  map_add' f g := by
    simp only [seriesPartial, Submodule.coe_add, Pi.add_apply, add_mul]
    exact (summable_seriesPartial f R (hs f f.property) a b x z hx hz).tsum_add
      (summable_seriesPartial g R (hs g g.property) a b x z hx hz)
  map_smul' v f := by
    simp only [seriesPartial, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, RingHom.id_apply]
    exact tsum_mul_left
noncomputable def seriesJetMap (V : Submodule ℂ (Exponent → ℂ)) (R : ℝ)
    (hs : ∀ c ∈ V, DerivativeSummable c R) (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (hp : ∀ j, ‖(p j).1‖ < R ∧ ‖(p j).2‖ < R) : V →ₗ[ℂ] (JetIndex r m → ℂ) :=
  LinearMap.pi fun j =>
    if j.2.1.val + j.2.2.val < m then
      seriesPartialMap V R hs j.2.1 j.2.2 (p j.1).1 (p j.1).2
        (hp j.1).1.le (hp j.1).2.le
    else 0
lemma seriesJetMap_eq (V : Submodule ℂ (Exponent → ℂ)) (R : ℝ)
    (hs : ∀ c ∈ V, DerivativeSummable c R) (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (hp : ∀ j, ‖(p j).1‖ < R ∧ ‖(p j).2‖ < R) (f : V) :
    seriesJetMap V R hs r m p hp f = finiteJetColumn r m p (seriesEval f) := by
  ext j
  simp only [seriesJetMap, LinearMap.pi_apply, finiteJetColumn]
  split_ifs
  · exact (mixedDeriv_seriesEval f R (hs f f.property) j.2.1 j.2.2
      (p j.1).1 (p j.1).2 (hp j.1).1 (hp j.1).2).symm
  · rfl
def LexInitial (c : Exponent → ℂ) (t : ℝ) (e : Exponent) : Prop :=
  c e ≠ 0 ∧ ∀ p, c p ≠ 0 →
    exponentWeight t e ≤ exponentWeight t p ∧
    (exponentWeight t e = exponentWeight t p → e.2 ≤ p.2)
lemma exponentWeight_nonneg (t : ℝ) (ht : 0 ≤ t) (p : Exponent) :
    0 ≤ exponentWeight t p := by unfold exponentWeight; positivity
lemma exponentWeight_mono (t u : ℝ) (htu : t ≤ u) (p : Exponent) :
    exponentWeight t p ≤ exponentWeight u p := by
  unfold exponentWeight
  gcongr
lemma continuous_exponentWeight (p : Exponent) : Continuous (fun t => exponentWeight t p) := by
  unfold exponentWeight
  fun_prop
lemma finite_boundedWeight (t M : ℝ) (ht : 0 < t) :
    {p : Exponent | exponentWeight t p < M}.Finite := by
  refine (Set.finite_Iic (⟨⌈M⌉₊, ⌈M / t⌉₊⟩ : Exponent)).subset ?_
  intro p hp
  change p.1 ≤ ⌈M⌉₊ ∧ p.2 ≤ ⌈M / t⌉₊
  have hp' : (p.1 : ℝ) + t * p.2 < M := hp
  have h1 : (p.1 : ℝ) ≤ M := by nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
  have h2 : (p.2 : ℝ) ≤ M / t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) p.1]
  exact ⟨(Nat.cast_le (α := ℝ)).mp (h1.trans (Nat.le_ceil M)),
    (Nat.cast_le (α := ℝ)).mp (h2.trans (Nat.le_ceil (M / t)))⟩
lemma LexInitial.beta_lt_of_eq_weight {c : Exponent → ℂ} {t : ℝ} {e p : Exponent}
    (he : LexInitial c t e) (hp : c p ≠ 0) (hne : p ≠ e)
    (hw : exponentWeight t e = exponentWeight t p) : e.2 < p.2 := by
  have hle := (he.2 p hp).2 hw
  refine lt_of_le_of_ne hle ?_
  intro hβ
  apply hne
  apply Prod.ext
  · have hα : (e.1 : ℝ) = p.1 := by simpa [exponentWeight, hβ] using hw
    exact (Nat.cast_inj.mp hα).symm
  · exact hβ.symm
theorem exists_strictWeight_of_lex {ι : Type*} [Finite ι]
    (c : ι → Exponent → ℂ) (e : ι → Exponent) (t : ℝ) (ht : 0 < t)
    (he : ∀ i, LexInitial (c i) t (e i)) :
    ∃ u : ℝ, t < u ∧ ∀ i, StrictInitial (c i) u (e i) := by
  classical
  let := Fintype.ofFinite ι
  let M : ℝ := 1 + ∑ i, exponentWeight t (e i)
  have hem (i : ι) : exponentWeight t (e i) < M := by
    have hh := Finset.single_le_sum (f := fun i => exponentWeight t (e i))
      (fun i _ => exponentWeight_nonneg t ht.le (e i)) (Finset.mem_univ i)
    dsimp [M]
    linarith
  let B : Set Exponent := {p | exponentWeight t p < M}
  have hB : B.Finite := finite_boundedWeight t M ht
  let := hB.fintype
  have hlow : ∀ᶠ u : ℝ in 𝓝[>] t, ∀ i : ι, ∀ p : B,
      c i p ≠ 0 → (p : Exponent) ≠ e i → exponentWeight u (e i) < exponentWeight u p := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro p
    by_cases hp : c i p = 0
    · exact Filter.Eventually.of_forall (fun _ h => (h hp).elim)
    by_cases hpe : (p : Exponent) = e i
    · exact Filter.Eventually.of_forall (fun _ _ h => (h hpe).elim)
    by_cases hw : exponentWeight t (e i) < exponentWeight t p
    · have hh : Continuous (fun u => exponentWeight u p - exponentWeight u (e i)) :=
        (continuous_exponentWeight p).sub (continuous_exponentWeight (e i))
      filter_upwards [((hh.tendsto t).eventually (lt_mem_nhds (sub_pos.mpr hw))).filter_mono
          nhdsWithin_le_nhds] with u hu _ _
      exact sub_pos.mp hu
    · have heq := le_antisymm (he i |>.2 p hp).1 (le_of_not_gt hw)
      have hβ := (he i).beta_lt_of_eq_weight hp hpe heq
      filter_upwards [self_mem_nhdsWithin] with u hu _ _
      have hβR : ((e i).2 : ℝ) < (p : Exponent).2 := by exact_mod_cast hβ
      have hmul := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hβR)
      dsimp [exponentWeight] at heq ⊢
      nlinarith
  have hbelow : ∀ᶠ u : ℝ in 𝓝[>] t, ∀ i : ι, exponentWeight u (e i) < M := by
    apply Filter.eventually_all.mpr
    intro i
    exact (((continuous_exponentWeight (e i)).tendsto t).eventually
      (gt_mem_nhds (hem i))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] t, t < u := self_mem_nhdsWithin
  obtain ⟨u, htu, hlu, hbu⟩ := (hpos.and (hlow.and hbelow)).exists
  refine ⟨u, htu, fun i => ⟨(he i).1, ?_⟩⟩
  intro p hp hpe
  by_cases hpb : p ∈ B
  · exact hlu i ⟨p, hpb⟩ hp hpe
  · have hM : M ≤ exponentWeight t p := le_of_not_gt hpb
    exact (hbu i).trans_le (hM.trans (exponentWeight_mono t u htu.le p))
noncomputable def lexKey (t : ℝ) (p : Exponent) : ℝ ×ₗ ℕ :=
  toLex (exponentWeight t p, p.2)
lemma lexKey_le_iff (t : ℝ) (p q : Exponent) :
    lexKey t p ≤ lexKey t q ↔ exponentWeight t p ≤ exponentWeight t q ∧
      (exponentWeight t p = exponentWeight t q → p.2 ≤ q.2) :=
  Prod.Lex.toLex_le_toLex'
lemma lexKey_injective (t : ℝ) : Function.Injective (lexKey t) := by
  intro p q h
  have hy : p.2 = q.2 := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h
  have hw : exponentWeight t p = exponentWeight t q :=
    congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).1) h
  apply Prod.ext
  · have hα : (p.1 : ℝ) = q.1 := by simpa [exponentWeight, hy] using hw
    exact Nat.cast_inj.mp hα
  · exact hy
lemma LexInitial.key_le {c : Exponent → ℂ} {t : ℝ} {e : Exponent}
    (h : LexInitial c t e) {p : Exponent} (hp : c p ≠ 0) :
    lexKey t e ≤ lexKey t p := (lexKey_le_iff t e p).mpr (h.2 p hp)
lemma LexInitial.unique {c : Exponent → ℂ} {t : ℝ} {e f : Exponent}
    (he : LexInitial c t e) (hf : LexInitial c t f) : e = f :=
  lexKey_injective t (le_antisymm (he.key_le hf.1) (hf.key_le he.1))
theorem exists_lexInitial (c : Exponent → ℂ) (t : ℝ) (ht : 0 < t)
    (hc : c ≠ 0) : ∃ e, LexInitial c t e := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  let B : Set Exponent := {q | c q ≠ 0 ∧ exponentWeight t q < exponentWeight t p + 1}
  have hB : B.Finite :=
    (finite_boundedWeight t (exponentWeight t p + 1) ht).subset fun _ h => h.2
  have hpB : p ∈ B := ⟨hp, lt_add_one _⟩
  obtain ⟨e, heB, he⟩ := Set.exists_min_image B (lexKey t) hB ⟨p, hpB⟩
  refine ⟨e, heB.1, fun q hq => (lexKey_le_iff t e q).mp ?_⟩
  by_cases hqB : q ∈ B
  · exact he q hqB
  · have hqp : exponentWeight t p + 1 ≤ exponentWeight t q := by
      by_contra! h
      exact hqB ⟨hq, h⟩
    have hep := ((lexKey_le_iff t e p).mp (he p hpB)).1
    apply Prod.Lex.toLex_le_toLex.mpr
    exact Or.inl (by dsimp [lexKey]; linarith)
theorem linearIndependent_of_lexInitial {ι : Type*} (c : ι → Exponent → ℂ)
    (e : ι → Exponent) (t : ℝ) (he : ∀ i, LexInitial (c i) t (e i))
    (hinj : Function.Injective e) : LinearIndependent ℂ c := by
  classical
  rw [linearIndependent_iff']
  intro s a hsum i hi
  by_contra hai
  let A := s.filter (fun j => a j ≠ 0)
  have hAi : i ∈ A := Finset.mem_filter.mpr ⟨hi, hai⟩
  obtain ⟨j, hjA, hj⟩ := A.exists_min_image (fun j => lexKey t (e j)) ⟨i, hAi⟩
  have hjS := (Finset.mem_filter.mp hjA).1
  have haj := (Finset.mem_filter.mp hjA).2
  have hzero (l : ι) (hl : l ∈ s) (hlj : l ≠ j) : a l * c l (e j) = 0 := by
    by_cases hal : a l = 0
    · simp [hal]
    have hlA : l ∈ A := Finset.mem_filter.mpr ⟨hl, hal⟩
    have hcl : c l (e j) = 0 := by
      by_contra hcl
      have hkey := le_antisymm (hj l hlA) ((he l).key_le hcl)
      have hej : e j = e l := lexKey_injective t hkey
      exact hlj (hinj hej).symm
    simp [hcl]
  have hs : (∑ l ∈ s, a l * c l (e j)) = a j * c j (e j) := by
    exact Finset.sum_eq_single j hzero (fun h => (h hjS).elim)
  have hh := congrFun hsum (e j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  rw [hs] at hh
  exact (mul_ne_zero haj (he j).1) hh
end MaximalSeshadri.Interpolation
end
end
section -- MOD 376: OAI.AlgebraicGeometry.Seshadri.Interpolation.Moments
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
theorem zero_of_moments {α K : Type*} [DecidableEq α] [Field K]
    (s : Finset α) (x c : α → K) (hx : Set.InjOn x s)
    (hm : ∀ n < s.card, ∑ a ∈ s, c a * (x a) ^ n = 0) :
    ∀ a ∈ s, c a = 0 := by
  classical
  let E : Fin s.card ≃ s := (s.equivFin).symm
  have hE : Function.Injective (fun i : Fin s.card => x (E i)) := by
    intro i j hij
    apply E.injective
    apply Subtype.ext
    exact hx (E i).property (E j).property hij
  have hsum (n : Fin s.card) :
      ∑ j : Fin s.card, c (E j) * x (E j) ^ (n : ℕ) = 0 := by
    rw [show (∑ j : Fin s.card, c (E j) * x (E j) ^ (n : ℕ)) =
        ∑ j : s, c j * x j ^ (n : ℕ) from
      E.sum_comp (fun j : s => c j * x j ^ (n : ℕ))]
    rw [show (∑ j : s, c j * x j ^ (n : ℕ)) =
        ∑ j ∈ s, c j * x j ^ (n : ℕ) from
      Finset.sum_coe_sort s (fun j => c j * x j ^ (n : ℕ))]
    exact hm n n.isLt
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hE hsum
  intro a ha
  have h := congrFun hzero (E.symm ⟨a, ha⟩)
  simpa using h
def rows (s : Finset (ℤ × ℤ)) : Finset ℤ := s.image Prod.snd
def row (s : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ :=
  (s.filter (fun p => p.2 = y)).image Prod.fst
@[simp] theorem mem_row (s : Finset (ℤ × ℤ)) (x y : ℤ) :
    x ∈ row s y ↔ (x, y) ∈ s := by
  simp only [row, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩
theorem row_nonempty {s : Finset (ℤ × ℤ)} {y : ℤ} (hy : y ∈ rows s) :
    (row s y).Nonempty := by
  obtain ⟨⟨x, z⟩, h, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨x, (mem_row s x z).mpr h⟩
def rowMoment (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (a : ℕ) (y : ℤ) : ℂ :=
  ∑ x ∈ row s y, c (x, y) * (x : ℂ) ^ a
def EulerJetZero (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (m : ℕ) : Prop :=
  ∀ a b : ℕ, a + b < m →
    ∑ y ∈ rows s, rowMoment s c a y * (y : ℂ) ^ b = 0
theorem row_zero_of_euler_jet (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (m : ℕ) (y : ℤ) (hy : y ∈ rows s)
    (hsize : (row s y).card + (rows s).card ≤ m + 1)
    (hjet : EulerJetZero s c m) : ∀ x ∈ row s y, c (x, y) = 0 := by
  apply zero_of_moments (row s y) (fun x : ℤ => (x : ℂ)) (fun x => c (x, y))
  · exact (Int.cast_injective).injOn
  intro a ha
  apply zero_of_moments (rows s) (fun y : ℤ => (y : ℂ)) (rowMoment s c a)
    (Int.cast_injective.injOn) _ y hy
  intro b hb
  exact hjet a b (by omega)
theorem card_sub_one_le_span (s : Finset ℤ) (hs : s.Nonempty) :
    (s.card : ℝ) - 1 ≤ (s.max' hs : ℝ) - (s.min' hs : ℝ) := by
  have hle : s.min' hs ≤ s.max' hs := s.min'_le _ (s.max'_mem hs)
  have hsub : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
  have hc := Finset.card_le_card hsub
  have hi : (s.card : ℤ) ≤ s.max' hs + 1 - s.min' hs := by
    rw [← Int.card_Icc_of_le _ _ (by omega)]
    exact_mod_cast hc
  have hr : (s.card : ℝ) ≤ (s.max' hs : ℝ) + 1 - (s.min' hs : ℝ) := by
    exact_mod_cast hi
  linarith
def planeForm (a b c : ℝ) (p : ℝ × ℝ) : ℝ := a * p.1 + b * p.2 + c
theorem planeForm_nonneg_on_hull (a b c : ℝ) (s : Set (ℝ × ℝ))
    (h : ∀ p ∈ s, 0 ≤ planeForm a b c p) :
    ∀ p ∈ convexHull ℝ s, 0 ≤ planeForm a b c p := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ planeForm a b c p} := by
    intro p hp q hq u v hu hv huv
    change 0 ≤ a * (u * p.1 + v * q.1) + b * (u * p.2 + v * q.2) + c
    have hmul := add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hq)
    dsimp [planeForm] at hmul
    calc
      0 ≤ u * (a * p.1 + b * p.2 + c) + v * (a * q.1 + b * q.2 + c) := hmul
      _ = a * (u * p.1 + v * q.1) + b * (u * p.2 + v * q.2) + c := by
        nlinarith [congrArg (fun z : ℝ => z * c) huv]
  exact convexHull_min h hconv
def transverse (x₀ y₀ shear sign : ℝ) (p : ℝ × ℝ) : ℝ :=
  sign * (p.1 - x₀ - shear * (p.2 - y₀))
def balancedStrip (ρ h x₀ y₀ shear sign : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ transverse x₀ y₀ shear sign p ∧
    h * transverse x₀ y₀ shear sign p ≤ ρ * (p.2 - y₀) ∧
    (ρ - h) * transverse x₀ y₀ shear sign p ≤ ρ * (y₀ + ρ - p.2)}
theorem balanced_row_constraints (ρ h x₀ y₀ shear sign : ℝ)
    (hh : 0 ≤ h) (hhρ : h ≤ ρ) (hsign : sign ^ 2 = 1)
    (xs : Finset ℤ) (hxs : xs.Nonempty) (y : ℤ)
    (hs : ∀ x ∈ xs, ((x : ℝ), (y : ℝ)) ∈ balancedStrip ρ h x₀ y₀ shear sign) :
    h * ((xs.card : ℝ) - 1) ≤ ρ * ((y : ℝ) - y₀) ∧
    (ρ - h) * ((xs.card : ℝ) - 1) ≤ ρ * (y₀ + ρ - (y : ℝ)) := by
  let lo := xs.min' hxs
  let hi := xs.max' hxs
  have hlo := hs lo (xs.min'_mem hxs)
  have hhi := hs hi (xs.max'_mem hxs)
  have hw := card_sub_one_le_span xs hxs
  change (xs.card : ℝ) - 1 ≤ (hi : ℝ) - (lo : ℝ) at hw
  have hwidth : ∃ x ∈ xs, (hi : ℝ) - (lo : ℝ) ≤
      transverse x₀ y₀ shear sign ((x : ℝ), (y : ℝ)) := by
    have hc : sign = 1 ∨ sign = -1 := sq_eq_one_iff.mp hsign
    rcases hc with rfl | rfl
    · refine ⟨hi, xs.max'_mem hxs, ?_⟩
      have h := hlo.1
      dsimp [transverse] at h ⊢
      linarith
    · refine ⟨lo, xs.min'_mem hxs, ?_⟩
      have h := hhi.1
      dsimp [transverse] at h ⊢
      linarith
  obtain ⟨x, hx, hxx⟩ := hwidth
  have hp := hs x hx
  constructor
  · exact (mul_le_mul_of_nonneg_left (hw.trans hxx) hh).trans hp.2.1
  · exact (mul_le_mul_of_nonneg_left (hw.trans hxx) (sub_nonneg.mpr hhρ)).trans hp.2.2
theorem balanced_diagram_card (ρ h x₀ y₀ shear sign : ℝ)
    (hρ : 0 < ρ) (hh : 0 ≤ h) (hhρ : h ≤ ρ) (hsign : sign ^ 2 = 1)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (hsupp : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ balancedStrip ρ h x₀ y₀ shear sign) :
    ∃ y ∈ rows s, ((row s y).card : ℝ) + ((rows s).card : ℝ) ≤ ρ + 2 := by
  have hrows : (rows s).Nonempty := hs.image _
  obtain ⟨y, hy, hmin⟩ := (rows s).exists_min_image (fun y => (row s y).card) hrows
  refine ⟨y, hy, ?_⟩
  let k : ℝ := (row s y).card
  have hb (z : ℤ) (hz : z ∈ rows s) :
      h * (k - 1) ≤ ρ * ((z : ℝ) - y₀) ∧
      (ρ - h) * (k - 1) ≤ ρ * (y₀ + ρ - (z : ℝ)) := by
    have hk : k ≤ ((row s z).card : ℝ) := by
      dsimp [k]
      exact_mod_cast hmin z hz
    have hc := balanced_row_constraints ρ h x₀ y₀ shear sign hh hhρ hsign
      (row s z) (row_nonempty hz) z (fun x hx => hsupp (x, z) ((mem_row s x z).mp hx))
    constructor
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hk _) hh).trans hc.1
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hk _) (sub_nonneg.mpr hhρ)).trans hc.2
  have hlo := (hb ((rows s).min' hrows) ((rows s).min'_mem hrows)).1
  have hhi := (hb ((rows s).max' hrows) ((rows s).max'_mem hrows)).2
  have hspan := card_sub_one_le_span (rows s) hrows
  have hprod := mul_le_mul_of_nonneg_left hspan hρ.le
  change k + ((rows s).card : ℝ) ≤ ρ + 2
  nlinarith
theorem balanced_triangle_euler_test (ρ h x₀ y₀ shear sign : ℝ)
    (hρ : 0 < ρ) (hh : 0 ≤ h) (hhρ : h ≤ ρ) (hsign : sign ^ 2 = 1)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (hsupp : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ balancedStrip ρ h x₀ y₀ shear sign)
    (c : ℤ × ℤ → ℂ) (hc : ∀ p ∈ s, c p ≠ 0)
    (m : ℕ) (hm : ρ < (m : ℝ)) : ¬ EulerJetZero s c m := by
  intro hj
  obtain ⟨y, hy, hsize⟩ := balanced_diagram_card ρ h x₀ y₀ shear sign hρ hh hhρ hsign s hs hsupp
  have hint : (row s y).card + (rows s).card ≤ m + 1 := by
    have hh : (((row s y).card + (rows s).card : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hn : (row s y).card + (rows s).card < m + 2 := by exact_mod_cast hh
    omega
  obtain ⟨x, hx⟩ := row_nonempty hy
  exact hc (x, y) ((mem_row s x y).mp hx) (row_zero_of_euler_jet s c m y hy hint hj x hx)
theorem transverse_affine (x₀ y₀ shear sign : ℝ) (p q : ℝ × ℝ)
    (a b : ℝ) (hab : a + b = 1) :
    transverse x₀ y₀ shear sign (a • p + b • q) =
      a * transverse x₀ y₀ shear sign p + b * transverse x₀ y₀ shear sign q := by
  dsimp [transverse]
  linear_combination sign * (x₀ - shear * y₀) * hab
theorem convex_balancedStrip (ρ h x₀ y₀ shear sign : ℝ) :
    Convex ℝ (balancedStrip ρ h x₀ y₀ shear sign) := by
  intro p hp q hq a b ha hb hab
  have ht := transverse_affine x₀ y₀ shear sign p q a b hab
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
  · calc
      h * transverse x₀ y₀ shear sign (a • p + b • q) =
          a * (h * transverse x₀ y₀ shear sign p) +
          b * (h * transverse x₀ y₀ shear sign q) := by rw [ht]; ring
      _ ≤ a * (ρ * (p.2 - y₀)) + b * (ρ * (q.2 - y₀)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha)
          (mul_le_mul_of_nonneg_left hq.2.1 hb)
      _ = ρ * ((a • p + b • q).2 - y₀) := by
        dsimp
        linear_combination -(ρ * y₀) * hab
  · calc
      (ρ - h) * transverse x₀ y₀ shear sign (a • p + b • q) =
          a * ((ρ - h) * transverse x₀ y₀ shear sign p) +
          b * ((ρ - h) * transverse x₀ y₀ shear sign q) := by rw [ht]; ring
      _ ≤ a * (ρ * (y₀ + ρ - p.2)) + b * (ρ * (y₀ + ρ - q.2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha)
          (mul_le_mul_of_nonneg_left hq.2.2 hb)
      _ = ρ * (y₀ + ρ - (a • p + b • q).2) := by
        dsimp
        linear_combination ρ * (y₀ + ρ) * hab
end MaximalSeshadri.Interpolation
end
end
section -- MOD 377: OAI.AlgebraicGeometry.Seshadri.Interpolation.TriangleJets
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
def triangleDoubleArea (p₀ p₁ p₂ : ℝ × ℝ) : ℝ :=
  |(p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₂.1 - p₀.1) * (p₁.2 - p₀.2)|
theorem triangle_subset_balanced (p₀ p₁ p₂ : ℝ × ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (_h01 : p₀.2 ≤ p₁.2) (_h12 : p₁.2 ≤ p₂.2)
    (hrange : p₂.2 - p₀.2 = ρ)
    (harea : triangleDoubleArea p₀ p₁ p₂ = ρ ^ 2) :
    ∃ shear sign : ℝ, sign ^ 2 = 1 ∧
      convexHull ℝ {p₀, p₁, p₂} ⊆
        balancedStrip ρ (p₁.2 - p₀.2) p₀.1 p₀.2 shear sign := by
  let shear := (p₂.1 - p₀.1) / ρ
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hs : shear * ρ = p₂.1 - p₀.1 := div_mul_cancel₀ _ hρne
  obtain ⟨sign, hsign, hm⟩ : ∃ sign : ℝ, sign ^ 2 = 1 ∧
      sign * (p₁.1 - p₀.1 - shear * (p₁.2 - p₀.2)) = ρ := by
    change |(p₁.1 - p₀.1) * (p₂.2 - p₀.2) -
      (p₂.1 - p₀.1) * (p₁.2 - p₀.2)| = ρ ^ 2 at harea
    rw [hrange] at harea
    rcases (abs_eq (sq_nonneg ρ)).mp harea with h | h
    · refine ⟨1, by norm_num, ?_⟩
      apply (mul_left_inj' hρne).mp
      dsimp [shear]
      field_simp
      nlinarith [h]
    · refine ⟨-1, by norm_num, ?_⟩
      apply (mul_left_inj' hρne).mp
      dsimp [shear]
      field_simp
      nlinarith [h]
  refine ⟨shear, sign, hsign, ?_⟩
  apply convexHull_min _ (convex_balancedStrip _ _ _ _ _ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp <;> subst p
  · have ht : transverse p₀.1 p₀.2 shear sign p₀ = 0 := by simp [transverse]
    change 0 ≤ transverse p₀.1 p₀.2 shear sign p₀ ∧ _
    rw [ht]
    simp only [mul_zero, sub_self, mul_zero, le_refl, true_and]
    have : p₀.2 + ρ - p₀.2 = ρ := by ring
    rw [this]
    positivity
  · change 0 ≤ sign * (p₁.1 - p₀.1 - shear * (p₁.2 - p₀.2)) ∧ _
    change 0 ≤ transverse p₀.1 p₀.2 shear sign p₁ ∧
      (p₁.2 - p₀.2) * transverse p₀.1 p₀.2 shear sign p₁ ≤ _ ∧ _
    have ht : transverse p₀.1 p₀.2 shear sign p₁ = ρ := hm
    rw [ht]
    refine ⟨hρ.le, ?_, ?_⟩ <;> nlinarith
  · have ht : transverse p₀.1 p₀.2 shear sign p₂ = 0 := by
      dsimp [transverse]
      rw [hrange, hs]
      ring
    change 0 ≤ transverse p₀.1 p₀.2 shear sign p₂ ∧ _
    rw [ht]
    refine ⟨le_refl _, ?_, ?_⟩
    · rw [hrange]
      nlinarith
    · have : p₀.2 + ρ - p₂.2 = 0 := by linarith
      rw [this]
      simp
theorem triangle_euler_test (p₀ p₁ p₂ : ℝ × ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (h01 : p₀.2 ≤ p₁.2) (h12 : p₁.2 ≤ p₂.2)
    (hrange : p₂.2 - p₀.2 = ρ)
    (harea : triangleDoubleArea p₀ p₁ p₂ = ρ ^ 2)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (hsupp : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ convexHull ℝ {p₀, p₁, p₂})
    (c : ℤ × ℤ → ℂ) (hc : ∀ p ∈ s, c p ≠ 0)
    (m : ℕ) (hm : ρ < (m : ℝ)) : ¬ EulerJetZero s c m := by
  obtain ⟨shear, sign, hsign, hsub⟩ :=
    triangle_subset_balanced p₀ p₁ p₂ ρ hρ h01 h12 hrange harea
  exact balanced_triangle_euler_test ρ (p₁.2 - p₀.2) p₀.1 p₀.2 shear sign
    hρ (sub_nonneg.mpr h01) (by linarith) hsign s hs
    (fun p hp => hsub (hsupp p hp)) c hc m hm
noncomputable def fallingSequence : Polynomial.Sequence ℂ where
  elems' := descPochhammer ℂ
  degree_eq' n := by
    rw [Polynomial.degree_eq_natDegree (monic_descPochhammer ℂ n).ne_zero,
      descPochhammer_natDegree]
theorem linearMap_zero_power_of_falling (L : Polynomial ℂ →ₗ[ℂ] ℂ) (n : ℕ)
    (h : ∀ i ≤ n, L (descPochhammer ℂ i) = 0) : L (Polynomial.X ^ n) = 0 := by
  have hspan : Submodule.span ℂ (fallingSequence '' Set.Iic n) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro p ⟨i, hi, rfl⟩
    exact h i hi
  have hunit (i : ℕ) (_ : i ≤ n) : IsUnit (fallingSequence i).leadingCoeff := by
    change IsUnit (descPochhammer ℂ i).leadingCoeff
    rw [(monic_descPochhammer ℂ i).leadingCoeff]
    exact isUnit_one
  rw [fallingSequence.span_degreeLE hunit] at hspan
  apply hspan
  simp only [Polynomial.mem_degreeLE, Polynomial.degree_X_pow, le_refl]
noncomputable def polynomialMoment (xs : Finset ℤ) (d : ℤ → ℂ) :
    Polynomial ℂ →ₗ[ℂ] ℂ :=
  ∑ x ∈ xs, d x • Polynomial.leval (x : ℂ)
@[simp] theorem polynomialMoment_apply (xs : Finset ℤ) (d : ℤ → ℂ) (p : Polynomial ℂ) :
    polynomialMoment xs d p = ∑ x ∈ xs, d x * p.eval (x : ℂ) := by
  simp [polynomialMoment]
def FallingJetZero (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (m : ℕ) : Prop :=
  ∀ a b : ℕ, a + b < m →
    ∑ y ∈ rows s, (∑ x ∈ row s y,
      c (x, y) * (descPochhammer ℂ a).eval (x : ℂ)) *
        (descPochhammer ℂ b).eval (y : ℂ) = 0
theorem fallingJetZero_eulerJetZero (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (m : ℕ) (hj : FallingJetZero s c m) : EulerJetZero s c m := by
  intro a b hab
  let L : Polynomial ℂ →ₗ[ℂ] ℂ :=
    ∑ y ∈ rows s, (y : ℂ) ^ b • polynomialMoment (row s y) (fun x => c (x, y))
  have hL (i : ℕ) (hi : i ≤ a) : L (descPochhammer ℂ i) = 0 := by
    let d : ℤ → ℂ := fun y => ∑ x ∈ row s y,
      c (x, y) * (descPochhammer ℂ i).eval (x : ℂ)
    have hM (j : ℕ) (hj' : j ≤ b) :
        polynomialMoment (rows s) d (descPochhammer ℂ j) = 0 := by
      simpa only [polynomialMoment_apply] using hj i j (by omega)
    have hpow := linearMap_zero_power_of_falling (polynomialMoment (rows s) d) b hM
    simpa [L, d, mul_comm] using hpow
  have hpow := linearMap_zero_power_of_falling L a hL
  simpa [L, rowMoment, mul_comm] using hpow
theorem triangle_falling_test (p₀ p₁ p₂ : ℝ × ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (h01 : p₀.2 ≤ p₁.2) (h12 : p₁.2 ≤ p₂.2)
    (hrange : p₂.2 - p₀.2 = ρ)
    (harea : triangleDoubleArea p₀ p₁ p₂ = ρ ^ 2)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (hsupp : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ convexHull ℝ {p₀, p₁, p₂})
    (c : ℤ × ℤ → ℂ) (hc : ∀ p ∈ s, c p ≠ 0)
    (m : ℕ) (hm : ρ < (m : ℝ)) : ¬ FallingJetZero s c m := by
  intro hj
  exact triangle_euler_test p₀ p₁ p₂ ρ hρ h01 h12 hrange harea s hs hsupp c hc m hm
    (fallingJetZero_eulerJetZero s c m hj)
noncomputable def laurentEval (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (u z : ℂ) : ℂ :=
  ∑ y ∈ rows s, (∑ x ∈ row s y, c (x, y) * u ^ x) * z ^ y
theorem contDiffAt_zpow_one (q : ℤ) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (fun u : ℂ => u ^ q) 1 :=
  (analyticAt_id.zpow (by norm_num : (1 : ℂ) ≠ 0)).contDiffAt
theorem laurentRow_deriv_one (xs : Finset ℤ) (d : ℤ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun u : ℂ => ∑ x ∈ xs, d x * u ^ x) 1 =
      ∑ x ∈ xs, d x * (descPochhammer ℂ n).eval (x : ℂ) := by
  rw [iteratedDeriv_fun_sum (fun x _ =>
    contDiffAt_const.mul (contDiffAt_zpow_one x n))]
  apply Finset.sum_congr rfl
  intro x _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_zpow,
    one_zpow, mul_one, descPochhammer_eval_eq_prod_range]
theorem laurentEval_mixed_deriv_one (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (a b : ℕ) :
    iteratedDeriv b (fun z : ℂ => iteratedDeriv a (fun u : ℂ => laurentEval s c u z) 1) 1 =
      ∑ y ∈ rows s, (∑ x ∈ row s y,
        c (x, y) * (descPochhammer ℂ a).eval (x : ℂ)) *
          (descPochhammer ℂ b).eval (y : ℂ) := by
  have hrow (y : ℤ) :
      ContDiffAt ℂ (a : WithTop ℕ∞) (fun u : ℂ =>
        ∑ x ∈ row s y, c (x, y) * u ^ x) 1 :=
    ContDiffAt.sum (fun x _ => contDiffAt_const.mul (contDiffAt_zpow_one x a))
  have hi (z : ℂ) :
      iteratedDeriv a (fun u : ℂ => laurentEval s c u z) 1 =
        ∑ y ∈ rows s, (∑ x ∈ row s y,
          c (x, y) * (descPochhammer ℂ a).eval (x : ℂ)) * z ^ y := by
    unfold laurentEval
    rw [iteratedDeriv_fun_sum (fun y _ => (hrow y).mul contDiffAt_const)]
    apply Finset.sum_congr rfl
    intro y _
    rw [iteratedDeriv_mul_const_field, laurentRow_deriv_one]
  simp_rw [hi]
  exact laurentRow_deriv_one _ _ b
def MixedJetZero (f : ℂ → ℂ → ℂ) (u z : ℂ) (m : ℕ) : Prop :=
  ∀ a b : ℕ, a + b < m →
    iteratedDeriv b (fun v : ℂ => iteratedDeriv a (fun w : ℂ => f w v) u) z = 0
theorem mixedJetZero_iff_fallingJetZero (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (m : ℕ) :
    MixedJetZero (laurentEval s c) 1 1 m ↔ FallingJetZero s c m := by
  simp only [MixedJetZero, FallingJetZero, laurentEval_mixed_deriv_one]
theorem triangle_mixed_jet_test (p₀ p₁ p₂ : ℝ × ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (h01 : p₀.2 ≤ p₁.2) (h12 : p₁.2 ≤ p₂.2)
    (hrange : p₂.2 - p₀.2 = ρ)
    (harea : triangleDoubleArea p₀ p₁ p₂ = ρ ^ 2)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (hsupp : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ convexHull ℝ {p₀, p₁, p₂})
    (c : ℤ × ℤ → ℂ) (hc : ∀ p ∈ s, c p ≠ 0)
    (m : ℕ) (hm : ρ < (m : ℝ)) : ¬ MixedJetZero (laurentEval s c) 1 1 m := by
  rw [mixedJetZero_iff_fallingJetZero]
  exact triangle_falling_test p₀ p₁ p₂ ρ hρ h01 h12 hrange harea s hs hsupp c hc m hm
end MaximalSeshadri.Interpolation
end
end
section -- MOD 378: OAI.AlgebraicGeometry.Seshadri.Interpolation.LaurentMoments
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
theorem sum_rows {M : Type*} [AddCommMonoid M]
    (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → M) :
    ∑ y ∈ rows s, ∑ x ∈ row s y, f (x, y) = ∑ p ∈ s, f p := by
  classical
  trans ∑ y ∈ rows s, ∑ p ∈ s with p.2 = y, f p
  · apply Finset.sum_congr rfl
    intro y _
    unfold row
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact congrArg f (Prod.ext rfl h.symm)
    · intro p hp q hq h
      apply Prod.ext h
      exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  · exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.snd hp) f
theorem laurentEval_eq_sum (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (u z : ℂ) :
    laurentEval s c u z = ∑ p ∈ s, c p * u ^ p.1 * z ^ p.2 := by
  unfold laurentEval
  simp_rw [Finset.sum_mul]
  exact sum_rows s (fun p => c p * u ^ p.1 * z ^ p.2)
def MomentJetZero {α : Type*} (s : Finset α) (c x y : α → ℂ) (m : ℕ) : Prop :=
  ∀ a b : ℕ, a + b < m → ∑ p ∈ s, c p * x p ^ a * y p ^ b = 0
theorem eulerJetZero_iff_momentJetZero (s : Finset (ℤ × ℤ))
    (c : ℤ × ℤ → ℂ) (m : ℕ) :
    EulerJetZero s c m ↔ MomentJetZero s c (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m := by
  have he (a b : ℕ) :
      (∑ y ∈ rows s, rowMoment s c a y * (y : ℂ) ^ b) =
        ∑ p ∈ s, c p * (p.1 : ℂ) ^ a * (p.2 : ℂ) ^ b := by
    simp_rw [rowMoment, Finset.sum_mul]
    exact sum_rows s (fun p => c p * (p.1 : ℂ) ^ a * (p.2 : ℂ) ^ b)
  unfold EulerJetZero MomentJetZero
  simp_rw [he]
theorem contDiffAt_zpow_ne_zero (q : ℤ) (w : ℂ) (hw : w ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (fun u : ℂ => u ^ q) w :=
  (analyticAt_id.zpow hw).contDiffAt
theorem laurentEval_mixed_deriv (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) (a b : ℕ) :
    iteratedDeriv b (fun v : ℂ => iteratedDeriv a (fun w : ℂ => laurentEval s c w v) u) z =
      ∑ p ∈ s, c p * (descPochhammer ℂ a).eval (p.1 : ℂ) * u ^ (p.1 - (a : ℤ)) *
        (descPochhammer ℂ b).eval (p.2 : ℂ) * z ^ (p.2 - (b : ℤ)) := by
  have hi (v : ℂ) :
      iteratedDeriv a (fun w : ℂ => laurentEval s c w v) u =
        ∑ p ∈ s, c p * (descPochhammer ℂ a).eval (p.1 : ℂ) *
          u ^ (p.1 - (a : ℤ)) * v ^ p.2 := by
    simp_rw [laurentEval_eq_sum]
    rw [iteratedDeriv_fun_sum (fun p _ =>
      (contDiffAt_const.mul (contDiffAt_zpow_ne_zero p.1 u hu a)).mul contDiffAt_const)]
    apply Finset.sum_congr rfl
    intro p _
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_eq_iterate, iter_deriv_zpow, descPochhammer_eval_eq_prod_range]
    ring
  simp_rw [hi]
  rw [iteratedDeriv_fun_sum (fun p _ =>
    contDiffAt_const.mul (contDiffAt_zpow_ne_zero p.2 z hz b))]
  apply Finset.sum_congr rfl
  intro p _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  simp_rw [descPochhammer_eval_eq_prod_range]
  ring
theorem mixedJetZero_moments (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) (m : ℕ)
    (hjet : MixedJetZero (laurentEval s c) u z m) :
    MomentJetZero s (fun p => c p * u ^ p.1 * z ^ p.2)
      (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m := by
  apply (eulerJetZero_iff_momentJetZero _ _ _).mp
  apply fallingJetZero_eulerJetZero
  intro a b hab
  have h := hjet a b hab
  rw [laurentEval_mixed_deriv s c u z hu hz] at h
  have heq : (∑ p ∈ s, c p * (descPochhammer ℂ a).eval (p.1 : ℂ) *
      u ^ (p.1 - (a : ℤ)) * (descPochhammer ℂ b).eval (p.2 : ℂ) *
        z ^ (p.2 - (b : ℤ))) * (u ^ a * z ^ b) =
      ∑ p ∈ s, (c p * u ^ p.1 * z ^ p.2) *
        (descPochhammer ℂ a).eval (p.1 : ℂ) * (descPochhammer ℂ b).eval (p.2 : ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [zpow_sub₀ hu, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    field_simp
  simp_rw [Finset.sum_mul]
  rw [sum_rows s (fun p => (c p * u ^ p.1 * z ^ p.2) *
    (descPochhammer ℂ a).eval (p.1 : ℂ) * (descPochhammer ℂ b).eval (p.2 : ℂ))]
  rw [← heq, h, zero_mul]
theorem MomentJetZero.polynomial {α : Type*} (s : Finset α) (c x y : α → ℂ) (m : ℕ)
    (hjet : MomentJetZero s c x y m) (P : MvPolynomial Bool ℂ) (hP : P.totalDegree < m) :
    ∑ p ∈ s, c p * MvPolynomial.eval (Bool.rec (y p) (x p)) P = 0 := by
  classical
  simp_rw [MvPolynomial.eval_eq', Fintype.prod_bool]
  change (∑ p ∈ s, c p * ∑ d ∈ P.support, P.coeff d * (x p ^ d true * y p ^ d false)) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d hd
  have hdeg : d true + d false < m := by
    have h := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at h
    exact h.trans_lt hP
  calc
    (∑ p ∈ s, c p * (P.coeff d * (x p ^ d true * y p ^ d false))) =
        P.coeff d * ∑ p ∈ s, c p * x p ^ d true * y p ^ d false := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = 0 := by rw [hjet _ _ hdeg, mul_zero]
noncomputable def affinePolynomial (a b c : ℂ) : MvPolynomial Bool ℂ :=
  MvPolynomial.C a * MvPolynomial.X true +
    MvPolynomial.C b * MvPolynomial.X false + MvPolynomial.C c
theorem affinePolynomial_degree (a b c : ℂ) : (affinePolynomial a b c).totalDegree ≤ 1 := by
  unfold affinePolynomial
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C a) (MvPolynomial.X true)
    · simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C b) (MvPolynomial.X false)
  · simp
theorem MomentJetZero.affine {α : Type*} (s : Finset α) (c x y : α → ℂ) (m : ℕ)
    (hjet : MomentJetZero s c x y m) (A B C D E F : ℂ) :
    MomentJetZero s c (fun p => A * x p + B * y p + C)
      (fun p => D * x p + E * y p + F) m := by
  intro a b hab
  have ha : ((affinePolynomial A B C) ^ a).totalDegree ≤ a :=
    (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith only [affinePolynomial_degree A B C])
  have hb : ((affinePolynomial D E F) ^ b).totalDegree ≤ b :=
    (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith only [affinePolynomial_degree D E F])
  have hdeg : ((affinePolynomial A B C) ^ a * (affinePolynomial D E F) ^ b).totalDegree < m :=
    (MvPolynomial.totalDegree_mul _ _).trans_lt ((add_le_add ha hb).trans_lt hab)
  have h := hjet.polynomial s c x y m _ hdeg
  simpa [affinePolynomial, mul_assoc] using h
theorem primitiveRoot_fourier_sum (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) (n : ℤ) :
    ∑ l ∈ Finset.range r, ζ ^ ((l : ℤ) * n) = if (r : ℤ) ∣ n then (r : ℂ) else 0 := by
  have hp (l : ℕ) : ζ ^ ((l : ℤ) * n) = (ζ ^ n) ^ l := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  simp_rw [hp]
  by_cases hn : (r : ℤ) ∣ n
  · rw [if_pos hn, (hζ.zpow_eq_one_iff_dvd n).mpr hn]
    simp
  · rw [if_neg hn, geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd n).mp hn)]
    have heq : (ζ ^ n) ^ r = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm n (r : ℤ), zpow_mul,
        zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [heq]
    simp
theorem root_project_moments {α : Type*} (s : Finset α) (c x y : α → ℂ)
    (height : α → ℤ) (r m : ℕ) (hr : 0 < r) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (hjet : ∀ l < r, MomentJetZero s (fun p => c p * ζ ^ ((l : ℤ) * height p)) x y m)
    (e : ℤ) : MomentJetZero (s.filter (fun p => (r : ℤ) ∣ height p - e)) c x y m := by
  classical
  have hζ0 : ζ ≠ 0 := (hζ.isUnit hr.ne').ne_zero
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  intro a b hab
  have hz : (∑ l ∈ Finset.range r, ζ ^ (-((l : ℤ) * e)) *
      ∑ p ∈ s, (c p * ζ ^ ((l : ℤ) * height p)) * x p ^ a * y p ^ b) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [hjet l (Finset.mem_range.mp hl) a b hab, mul_zero]
  have heq : (∑ l ∈ Finset.range r, ζ ^ (-((l : ℤ) * e)) *
      ∑ p ∈ s, (c p * ζ ^ ((l : ℤ) * height p)) * x p ^ a * y p ^ b) =
      (r : ℂ) * ∑ p ∈ s.filter (fun p => (r : ℤ) ∣ height p - e), c p * x p ^ a * y p ^ b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hs (p : α) : (∑ l ∈ Finset.range r,
        ζ ^ (-((l : ℤ) * e)) * ((c p * ζ ^ ((l : ℤ) * height p)) * x p ^ a * y p ^ b)) =
        (c p * x p ^ a * y p ^ b) *
          (if (r : ℤ) ∣ height p - e then (r : ℂ) else 0) := by
      rw [← primitiveRoot_fourier_sum r ζ hζ (height p - e), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hp : ζ ^ (-((l : ℤ) * e)) * ζ ^ ((l : ℤ) * height p) =
          ζ ^ ((l : ℤ) * (height p - e)) := by
        rw [← zpow_add₀ hζ0]
        congr 1
        ring
      calc
        _ = (c p * x p ^ a * y p ^ b) *
            (ζ ^ (-((l : ℤ) * e)) * ζ ^ ((l : ℤ) * height p)) := by ring
        _ = _ := by rw [hp]
    simp_rw [hs]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp [mul_comm]
  rw [heq] at hz
  exact (mul_eq_zero.mp hz).resolve_left hrC
theorem MomentJetZero.image {α β : Type*} [Nonempty α] [DecidableEq β]
    (s : Finset α) (c : α → ℂ) (f : α → β) (hf : Set.InjOn f s)
    (x y : β → ℂ) (m : ℕ) (hjet : MomentJetZero s c (x ∘ f) (y ∘ f) m) :
    MomentJetZero (s.image f) (c ∘ Function.invFunOn f s) x y m := by
  classical
  intro a b hab
  rw [Finset.sum_image (fun p hp q hq he => hf hp hq he)]
  convert hjet a b hab using 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Function.comp_apply, hf.leftInvOn_invFunOn hp]
end MaximalSeshadri.Interpolation
end
end
section -- MOD 379: OAI.AlgebraicGeometry.Seshadri.Interpolation.RowCompression
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
abbrev RowIndex {Q : Type*} (n : Q → ℕ) := (q : Q) × Fin (n q + 1)
theorem compression_column_mem_span {Q : Type*} [Fintype Q]
    (q : Q → ℤ) (B n : Q → ℕ) (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (s : ℂ) (hs : s ≠ 0) (i : RowIndex n) :
    finiteJetColumn r m points (fun u z => u ^ q i.1 *
      ((1 + s * z) ^ B i.1 * z ^ (i.2 : ℕ))) ∈
      Submodule.span ℂ (Set.range fun j : RowIndex n => finiteJetColumn r m points
        (fun u z => u ^ q j.1 * (1 + s * z) ^ (B j.1 + (j.2 : ℕ)))) := by
  let L := (polynomialJetMap r m points (q i.1)).comp (compressionRowMap s (B i.1))
  have hp := polynomial_image_mem_span L
    ((Polynomial.C s⁻¹ * (Polynomial.X - 1)) ^ (i.2 : ℕ)) (n i.1)
    ((compression_inverse_degree s i.2).trans (by omega))
  have hv : L ((Polynomial.C s⁻¹ * (Polynomial.X - 1)) ^ (i.2 : ℕ)) =
      finiteJetColumn r m points (fun u z => u ^ q i.1 *
        ((1 + s * z) ^ B i.1 * z ^ (i.2 : ℕ))) := by
    dsimp only [L, LinearMap.comp_apply]
    rw [compressionRowMap_inverse s hs, polynomialJetMap_eq]
    congr 1
    funext u z
    simp
  rw [hv] at hp
  apply (Submodule.span_mono ?_) hp
  rintro _ ⟨j, rfl⟩
  refine ⟨⟨i.1, j⟩, ?_⟩
  dsimp only [L, LinearMap.comp_apply]
  rw [compressionRowMap_pow, polynomialJetMap_eq]
  congr 1
  funext u z
  simp
theorem compression_rank_to_powers {Q : Type*} [Fintype Q]
    (q : Q → ℤ) (B n : Q → ℕ) (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (s : ℂ) (hs : s ≠ 0)
    (h : LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m points
      (fun u z => u ^ q i.1 * ((1 + s * z) ^ B i.1 * z ^ (i.2 : ℕ))))) :
    LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m points
      (fun u z => u ^ q i.1 * (1 + s * z) ^ (B i.1 + (i.2 : ℕ)))) := by
  apply linearIndependent_of_span_le _ _ h
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact compression_column_mem_span q B n r m points s hs i
theorem iteratedDeriv_affine_pow (s : ℂ) (b N : ℕ) :
    iteratedDeriv b (fun z : ℂ => (1 + s * z) ^ N) =
      fun z => s ^ b * iteratedDeriv b (fun z : ℂ => z ^ N) (1 + s * z) := by
  have hd : ContDiff ℂ (b : ℕ∞ω) (fun z : ℂ => (1 + z) ^ N) := by fun_prop
  rw [show (fun z : ℂ => (1 + s * z) ^ N) =
    (fun z : ℂ => (fun y : ℂ => (1 + y) ^ N) (s * z)) by rfl,
    iteratedDeriv_comp_const_mul hd s]
  funext z
  congr 1
  exact congrFun (iteratedDeriv_comp_const_add b (fun z : ℂ => z ^ N) 1) (s * z)
noncomputable def verticalJetScale (r m : ℕ) (s : ℂ) :
    (JetIndex r m → ℂ) →ₗ[ℂ] (JetIndex r m → ℂ) :=
  LinearMap.pi fun j => (s ^ (j.2.2 : ℕ)) • LinearMap.proj j
theorem verticalJetScale_column (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (s : ℂ) (q : ℤ) (N : ℕ) :
    verticalJetScale r m s
      (finiteJetColumn r m (fun i => ((points i).1, 1 + s * (points i).2))
        (fun u z => u ^ q * z ^ N)) =
      finiteJetColumn r m points (fun u z => u ^ q * (1 + s * z) ^ N) := by
  funext j
  simp only [verticalJetScale, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, finiteJetColumn]
  split_ifs
  · simp only [mixed_deriv_separated, iteratedDeriv_affine_pow]
    ring
  · exact mul_zero _
theorem compression_powers_to_original {Q : Type*} [Fintype Q]
    (q : Q → ℤ) (B n : Q → ℕ) (r m : ℕ) (points : Fin r → ℂ × ℂ) (s : ℂ)
    (h : LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m points
      (fun u z => u ^ q i.1 * (1 + s * z) ^ (B i.1 + (i.2 : ℕ))))) :
    LinearIndependent ℂ (fun i : RowIndex n =>
      finiteJetColumn r m (fun i => ((points i).1, 1 + s * (points i).2))
        (fun u z => u ^ q i.1 * z ^ (B i.1 + (i.2 : ℕ)))) := by
  apply LinearIndependent.of_comp (verticalJetScale r m s)
  simpa only [Function.comp_def, verticalJetScale_column] using h
theorem affine_vertical_tuple_injective {r : ℕ} (points : Fin r → ℂ × ℂ)
    (hi : Function.Injective points) (s : ℂ) (hs : s ≠ 0) :
    Function.Injective (fun i => ((points i).1, 1 + s * (points i).2)) := by
  intro i j hij
  apply hi
  apply Prod.ext
  · simpa only using congrArg (fun p : ℂ × ℂ => p.1) hij
  · have h := congrArg Prod.snd hij
    exact (mul_left_cancel₀ hs) (add_left_cancel h)
theorem compression_exists_tuple {Q : Type*} [Fintype Q]
    (q : Q → ℤ) (B n : Q → ℕ) (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (hi : Function.Injective points) (hnz : ∀ i, (points i).1 ≠ 0)
    (h₀ : LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m points
      (fun u z => u ^ q i.1 * z ^ (i.2 : ℕ)))) :
    ∃ p : Fin r → ℂ × ℂ, Function.Injective p ∧
      (∀ i, (p i).1 ≠ 0 ∧ (p i).2 ≠ 0) ∧
      LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m p
        (fun u z => u ^ q i.1 * z ^ (B i.1 + (i.2 : ℕ)))) := by
  have hrank := compression_finite_rank (fun i : RowIndex n => q i.1)
    (fun i => B i.1) (fun i => (i.2 : ℕ)) r m points h₀
  have hn : ∀ᶠ s : ℂ in 𝓝 0, ∀ i, 1 + s * (points i).2 ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    have ht : Tendsto (fun s : ℂ => 1 + s * (points i).2) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝 0) (𝓝 1)).add
        ((tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 0) (𝓝 0)).mul_const (points i).2)
    exact ht.eventually_ne one_ne_zero
  have he : ∀ᶠ s : ℂ in 𝓝[≠] 0, s ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨s, hs, hrank, hn⟩ := (he.and
    ((hrank.and hn).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨(fun i => ((points i).1, 1 + s * (points i).2)),
    affine_vertical_tuple_injective points hi s hs, ?_, ?_⟩
  · intro i
    exact ⟨hnz i, hn i⟩
  · exact compression_powers_to_original q B n r m points s
      (compression_rank_to_powers q B n r m points s hs hrank)
end MaximalSeshadri.Interpolation
end
end
section -- MOD 380: OAI.AlgebraicGeometry.Seshadri.Interpolation.LaurentJets
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
theorem MomentJetZero.polynomials {ι : Type*} (s : Finset ι) (c x y : ι → ℂ)
    (m : ℕ) (h : MomentJetZero s c x y m) (P Q : Polynomial ℂ)
    (hdeg : P.natDegree + Q.natDegree < m) :
    ∑ i ∈ s, c i * P.eval (x i) * Q.eval (y i) = 0 := by
  classical
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  have hab : a + b < m := (Nat.add_le_add
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp ha))
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hb))).trans_lt hdeg
  calc
    (∑ i ∈ s, c i * (P.coeff a * x i ^ a) * (Q.coeff b * y i ^ b)) =
        (P.coeff a * Q.coeff b) * ∑ i ∈ s, c i * x i ^ a * y i ^ b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [h a b hab, mul_zero]
theorem momentJetZero_of_falling {ι : Type*} (s : Finset ι) (c x y : ι → ℂ)
    (m : ℕ) (h : ∀ a b : ℕ, a + b < m →
      ∑ i ∈ s, c i * (descPochhammer ℂ a).eval (x i) *
        (descPochhammer ℂ b).eval (y i) = 0) : MomentJetZero s c x y m := by
  intro a b hab
  let L : Polynomial ℂ →ₗ[ℂ] ℂ := ∑ i ∈ s, (c i * y i ^ b) • Polynomial.leval (x i)
  have hl (j : ℕ) (hj : j ≤ a) : L (descPochhammer ℂ j) = 0 := by
    let M : Polynomial ℂ →ₗ[ℂ] ℂ := ∑ i ∈ s,
      (c i * (descPochhammer ℂ j).eval (x i)) • Polynomial.leval (y i)
    have hm (l : ℕ) (hl : l ≤ b) : M (descPochhammer ℂ l) = 0 := by
      simpa [M] using h j l (by omega)
    have he := linearMap_zero_power_of_falling M b hm
    simpa [L, M, mul_assoc, mul_left_comm, mul_comm] using he
  have he := linearMap_zero_power_of_falling L a hl
  simpa [L, mul_assoc, mul_left_comm, mul_comm] using he
noncomputable def indexedLaurent {ι : Type*} (s : Finset ι) (e : ι → ℤ × ℤ)
    (c : ι → ℂ) (u z : ℂ) : ℂ := ∑ i ∈ s, c i * u ^ (e i).1 * z ^ (e i).2
theorem indexedLaurent_mixed_deriv {ι : Type*} (s : Finset ι) (e : ι → ℤ × ℤ)
    (c : ι → ℂ) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) (a b : ℕ) :
    iteratedDeriv b (fun v => iteratedDeriv a (fun w => indexedLaurent s e c w v) u) z =
      ∑ i ∈ s, c i * (descPochhammer ℂ a).eval ((e i).1 : ℂ) *
        u ^ ((e i).1 - (a : ℤ)) * (descPochhammer ℂ b).eval ((e i).2 : ℂ) *
          z ^ ((e i).2 - (b : ℤ)) := by
  have hi (v : ℂ) : iteratedDeriv a (fun w => indexedLaurent s e c w v) u =
      ∑ i ∈ s, c i * (descPochhammer ℂ a).eval ((e i).1 : ℂ) *
        u ^ ((e i).1 - (a : ℤ)) * v ^ (e i).2 := by
    unfold indexedLaurent
    rw [iteratedDeriv_fun_sum (fun i _ =>
      (contDiffAt_const.mul (contDiffAt_zpow_ne_zero (e i).1 u hu a)).mul contDiffAt_const)]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_eq_iterate, iter_deriv_zpow, descPochhammer_eval_eq_prod_range]
    ring
  simp_rw [hi]
  rw [iteratedDeriv_fun_sum (fun i _ =>
    contDiffAt_const.mul (contDiffAt_zpow_ne_zero (e i).2 z hz b))]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  simp_rw [descPochhammer_eval_eq_prod_range]
  ring
theorem indexedLaurent_deriv_scaled {ι : Type*} (s : Finset ι) (e : ι → ℤ × ℤ)
    (c : ι → ℂ) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) (a b : ℕ) :
    (iteratedDeriv b (fun v => iteratedDeriv a (fun w => indexedLaurent s e c w v) u) z) *
      (u ^ a * z ^ b) =
      ∑ i ∈ s, (c i * u ^ (e i).1 * z ^ (e i).2) *
        (descPochhammer ℂ a).eval ((e i).1 : ℂ) *
        (descPochhammer ℂ b).eval ((e i).2 : ℂ) := by
  rw [indexedLaurent_mixed_deriv s e c u z hu hz, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [zpow_sub₀ hu, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
  field_simp
theorem indexedLaurent_jet_iff_moments {ι : Type*} (s : Finset ι) (e : ι → ℤ × ℤ)
    (c : ι → ℂ) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    MixedJetZero (indexedLaurent s e c) u z m ↔
      MomentJetZero s (fun i => c i * u ^ (e i).1 * z ^ (e i).2)
        (fun i => ((e i).1 : ℂ)) (fun i => ((e i).2 : ℂ)) m := by
  constructor
  · intro hj
    apply momentJetZero_of_falling
    intro a b hab
    rw [← indexedLaurent_deriv_scaled s e c u z hu hz, hj a b hab, zero_mul]
  · intro hm a b hab
    have hh := hm.polynomials s _ _ _ m (descPochhammer ℂ a) (descPochhammer ℂ b)
      (by simpa only [descPochhammer_natDegree] using hab)
    rw [← indexedLaurent_deriv_scaled s e c u z hu hz] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (pow_ne_zero a hu) (pow_ne_zero b hz))
theorem finiteJetColumn_indexedLaurent {ι : Type*} (s : Finset ι)
    (e : ι → ℤ × ℤ) (c : ι → ℂ) (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (hnz : ∀ i, (points i).1 ≠ 0 ∧ (points i).2 ≠ 0) :
    finiteJetColumn r m points (indexedLaurent s e c) =
      ∑ i ∈ s, c i • finiteJetColumn r m points
        (fun u z => u ^ (e i).1 * z ^ (e i).2) := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finiteJetColumn]
  split_ifs with hab
  · rw [indexedLaurent_mixed_deriv s e c _ _ (hnz j.1).1 (hnz j.1).2]
    apply Finset.sum_congr rfl
    intro i _
    rw [mixed_deriv_separated (fun u : ℂ => u ^ (e i).1)
      (fun z : ℂ => z ^ (e i).2)]
    simp only [iteratedDeriv_eq_iterate, iter_deriv_zpow,
      descPochhammer_eval_eq_prod_range]
    ring
  · simp
theorem finiteJetColumn_eq_zero_iff (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (f : ℂ → ℂ → ℂ) :
    finiteJetColumn r m points f = 0 ↔ ∀ i, MixedJetZero f (points i).1 (points i).2 m := by
  constructor
  · intro h i a b hab
    have ha : a < m := by omega
    have hb : b < m := by omega
    have he := congrFun h (i, ⟨a, ha⟩, ⟨b, hb⟩)
    simpa only [finiteJetColumn, hab, ite_true, Pi.zero_apply] using he
  · intro h
    funext j
    simp only [finiteJetColumn, Pi.zero_apply]
    split_ifs with hab
    · exact h j.1 j.2.1 j.2.2 hab
    · rfl
theorem shear_monomial (u v : ℂ) (hu : u ≠ 0) (a b : ℤ) :
    u ^ (a + b) * (v / u) ^ b = u ^ a * v ^ b := by
  rw [zpow_add₀ hu, div_zpow]
  field_simp
theorem shearLaurent_jet {ι : Type*} (s : Finset ι) (e : ι → ℤ × ℤ) (c : ι → ℂ)
    (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (m : ℕ)
    (h : MixedJetZero (indexedLaurent s (fun i => ((e i).1 + (e i).2, (e i).2)) c)
      u (v / u) m) : MixedJetZero (indexedLaurent s e c) u v m := by
  have hm := (indexedLaurent_jet_iff_moments s _ c u (v / u) hu
    (div_ne_zero hv hu) m).mp h
  have hc (i : ι) : c i * u ^ ((e i).1 + (e i).2) * (v / u) ^ (e i).2 =
      c i * u ^ (e i).1 * v ^ (e i).2 := by
    rw [mul_assoc, shear_monomial u v hu, ← mul_assoc]
  simp only [hc, Int.cast_add] at hm
  have hf := MomentJetZero.affine s _ _ _ m hm 1 (-1) 0 0 1 0
  apply (indexedLaurent_jet_iff_moments s e c u v hu hv m).mpr
  simpa only [one_mul, neg_one_mul, add_zero, zero_mul, zero_add, add_neg_cancel_right] using hf
theorem shear_tuple_injective {r : ℕ} (points : Fin r → ℂ × ℂ)
    (hi : Function.Injective points) (hnz : ∀ i, (points i).1 ≠ 0) :
    Function.Injective (fun i => ((points i).1, (points i).2 / (points i).1)) := by
  intro i j hij
  have h1 : (points i).1 = (points j).1 := by
    simpa only using congrArg (fun p : ℂ × ℂ => p.1) hij
  have h2 : (points i).2 / (points i).1 = (points j).2 / (points j).1 :=
    congrArg (fun p : ℂ × ℂ => p.2) hij
  rw [h1] at h2
  exact hi (Prod.ext h1 ((div_left_inj' (hnz j)).mp h2))
theorem shear_jet_rank {ι : Type*} (e : ι → ℤ × ℤ) (r m : ℕ)
    (points : Fin r → ℂ × ℂ) (hnz : ∀ i, (points i).1 ≠ 0 ∧ (points i).2 ≠ 0)
    (h : LinearIndependent ℂ (fun i => finiteJetColumn r m points
      (fun u z => u ^ (e i).1 * z ^ (e i).2))) :
    LinearIndependent ℂ (fun i => finiteJetColumn r m
      (fun l => ((points l).1, (points l).2 / (points l).1))
        (fun x z => x ^ ((e i).1 + (e i).2) * z ^ (e i).2)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  have hpn : ∀ l, (points l).1 ≠ 0 ∧ (points l).2 / (points l).1 ≠ 0 :=
    fun l => ⟨(hnz l).1, div_ne_zero (hnz l).2 (hnz l).1⟩
  have hz : finiteJetColumn r m
      (fun l => ((points l).1, (points l).2 / (points l).1))
      (indexedLaurent s (fun i => ((e i).1 + (e i).2, (e i).2)) c) = 0 := by
    rw [finiteJetColumn_indexedLaurent s _ c r m _ hpn]
    exact hc
  have hz' : finiteJetColumn r m points (indexedLaurent s e c) = 0 := by
    apply (finiteJetColumn_eq_zero_iff r m points _).mpr
    intro l
    exact shearLaurent_jet s e c _ _ (hnz l).1 (hnz l).2 m
      ((finiteJetColumn_eq_zero_iff r m _ _).mp hz l)
  rw [finiteJetColumn_indexedLaurent s e c r m points hnz] at hz'
  exact linearIndependent_iff'.mp h s c hz' i hi
theorem diagonal_row_compression {Q : Type*} [Fintype Q]
    (q : Q → ℤ) (B n : Q → ℕ) (r m : ℕ) (points : Fin r → ℂ × ℂ)
    (hi : Function.Injective points) (hnz : ∀ i, (points i).1 ≠ 0)
    (h₀ : LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m points
      (fun u z => u ^ q i.1 * z ^ (i.2 : ℕ)))) :
    ∃ p : Fin r → ℂ × ℂ, Function.Injective p ∧
      (∀ i, (p i).1 ≠ 0 ∧ (p i).2 ≠ 0) ∧
      LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m p
        (fun x z => x ^ (q i.1 + ((B i.1 + (i.2 : ℕ) : ℕ) : ℤ)) *
          z ^ (B i.1 + (i.2 : ℕ)))) := by
  obtain ⟨p, hpi, hpn, hp⟩ := compression_exists_tuple q B n r m points hi hnz h₀
  let e : RowIndex n → ℤ × ℤ := fun i => (q i.1, (B i.1 + (i.2 : ℕ) : ℕ))
  have hp' : LinearIndependent ℂ (fun i => finiteJetColumn r m p
      (fun u z => u ^ (e i).1 * z ^ (e i).2)) := by
    simpa only [e, zpow_natCast] using hp
  refine ⟨(fun l => ((p l).1, (p l).2 / (p l).1)),
    shear_tuple_injective p hpi (fun i => (hpn i).1), ?_, ?_⟩
  · intro i
    exact ⟨(hpn i).1, div_ne_zero (hpn i).2 (hpn i).1⟩
  · simpa only [e, zpow_natCast] using shear_jet_rank e r m p hpn hp'
theorem indexedLaurent_nonzeroSupport {ι : Type*} (s : Finset ι)
    (e : ι → ℤ × ℤ) (c : ι → ℂ) :
    indexedLaurent (s.filter (fun i => c i ≠ 0)) e c = indexedLaurent s e c := by
  classical
  funext u z
  simp only [indexedLaurent, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h <;> simp_all
theorem indexedLaurent_image {ι : Type*} [Nonempty ι] (s : Finset ι)
    (e : ι → ℤ × ℤ) (c : ι → ℂ) (he : Set.InjOn e s) :
    indexedLaurent s e c = laurentEval (s.image e) (c ∘ Function.invFunOn e s) := by
  classical
  funext u z
  rw [laurentEval_eq_sum, Finset.sum_image (fun i hi j hj hij => he hi hj hij)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply, he.leftInvOn_invFunOn hi]
theorem monomial_jet_rank_of_test (Ω : Set (ℝ × ℝ)) (r m : ℕ)
    (points : Fin r → ℂ × ℂ) (hnz : ∀ l, (points l).1 ≠ 0 ∧ (points l).2 ≠ 0)
    (htest : ∀ (s : Finset (ℤ × ℤ)), s.Nonempty →
      (∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ Ω) →
      ∀ c : ℤ × ℤ → ℂ, (∀ p ∈ s, c p ≠ 0) →
        ∃ l : Fin r, ¬ MixedJetZero (laurentEval s c) (points l).1 (points l).2 m)
    {ι : Type*} (e : ι → ℤ × ℤ) (he : Function.Injective e)
    (hΩ : ∀ i, (((e i).1 : ℝ), ((e i).2 : ℝ)) ∈ Ω) :
    LinearIndependent ℂ (fun i => finiteJetColumn r m points
      (fun u z => u ^ (e i).1 * z ^ (e i).2)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  by_contra hci
  let s' := s.filter (fun i => c i ≠ 0)
  have hi' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hci⟩
  have hs' : s'.Nonempty := ⟨i, hi'⟩
  let : Nonempty ι := ⟨i⟩
  have he' : Set.InjOn e s' := he.injOn
  have hz : finiteJetColumn r m points (indexedLaurent s e c) = 0 := by
    rw [finiteJetColumn_indexedLaurent s e c r m points hnz]
    exact hc
  rw [← indexedLaurent_nonzeroSupport s e c] at hz
  change finiteJetColumn r m points (indexedLaurent s' e c) = 0 at hz
  rw [indexedLaurent_image s' e c he'] at hz
  obtain ⟨l, hl⟩ := htest (s'.image e) (hs'.image e)
    (by intro p hp; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact hΩ j)
    (c ∘ Function.invFunOn e s') (by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      simpa only [Function.comp_apply, he'.leftInvOn_invFunOn hj] using
        (Finset.mem_filter.mp hj).2)
  exact hl ((finiteJetColumn_eq_zero_iff r m points _).mp hz l)
end MaximalSeshadri.Interpolation
end
end
section -- MOD 381: OAI.AlgebraicGeometry.Seshadri.Interpolation.QuadrilateralRows
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
def nodeQuadrilateral (a b c : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), (a, 0), (c, c), (0, b)}
def rowTriangle (a b c : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(-b, 0), (a, 0), (0, c)}
theorem mem_rowTriangle_of_inequalities (a b c q h : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 ≤ h)
    (hl : c * q + a * h ≤ a * c) (hr : -c * q + b * h ≤ b * c) :
    (q, h) ∈ rowTriangle a b c := by
  let D := c * (a + b)
  have hD : 0 < D := mul_pos hc (add_pos ha hb)
  let w : Fin 3 → ℝ := ![(a * c - a * h - c * q) / D,
    (b * c - b * h + c * q) / D, h / c]
  let z : Fin 3 → ℝ × ℝ := ![(-b, 0), (a, 0), (0, c)]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg (by linarith) hD.le
    · exact div_nonneg (by linarith) hD.le
    · exact div_nonneg hh hc.le
  have hsum : ∑ i : Fin 3, w i = 1 := by
    simp only [Fin.sum_univ_three]
    dsimp [w, D]
    field_simp
    ring
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ rowTriangle a b c := by
    intro i _
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [z]
  have hm := (convex_convexHull ℝ _).sum_mem hw hsum hz
  have heq : ∑ i : Fin 3, w i • z i = (q, h) := by
    simp only [Fin.sum_univ_three]
    apply Prod.ext <;> dsimp [w, z, D]
    · field_simp
      ring
    · field_simp
      ring
  rwa [heq] at hm
theorem nodeQuadrilateral_constraints (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a * b ≤ c * (a + b))
    (x y : ℝ) (h : (x, y) ∈ nodeQuadrilateral a b c) :
    0 ≤ x ∧ 0 ≤ y ∧ c * x + (a - c) * y ≤ a * c ∧
      (b - c) * x + c * y ≤ b * c := by
  have hx := planeForm_nonneg_on_hull 1 0 0
    {(0, 0), (a, 0), (c, c), (0, b)} (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [planeForm, ha.le, hc.le]) (x, y) h
  have hy := planeForm_nonneg_on_hull 0 1 0
    {(0, 0), (a, 0), (c, c), (0, b)} (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [planeForm, hb.le, hc.le]) (x, y) h
  have hl := planeForm_nonneg_on_hull (-c) (c - a) (a * c)
    {(0, 0), (a, 0), (c, c), (0, b)} (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp [planeForm] <;> nlinarith [mul_pos ha hc]) (x, y) h
  have hr := planeForm_nonneg_on_hull (c - b) (-c) (b * c)
    {(0, 0), (a, 0), (c, c), (0, b)} (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp [planeForm] <;> nlinarith [mul_pos hb hc]) (x, y) h
  dsimp [planeForm] at hx hy hl hr
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem diagonal_compress_mem (a b c x y h : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a * b ≤ c * (a + b))
    (hxy : (x, y) ∈ nodeQuadrilateral a b c) (hh : 0 ≤ h) (hhx : h ≤ x) (hhy : h ≤ y) :
    (x - y, h) ∈ rowTriangle a b c := by
  obtain ⟨hx, hy, hl, hr⟩ := nodeQuadrilateral_constraints a b c ha hb hc hab x y hxy
  apply mem_rowTriangle_of_inequalities a b c (x - y) h ha hb hc hh
  · by_cases hq : y ≤ x
    · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hhy)]
    · have hyx : x ≤ y := le_of_not_ge hq
      have hxc : x ≤ c := by
        by_contra hn
        have hx' : c < x := lt_of_not_ge hn
        nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hyx), mul_pos hb (sub_pos.mpr hx')]
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (hhx.trans hxc)),
        mul_nonneg hc.le (sub_nonneg.mpr hyx)]
  · by_cases hq : x ≤ y
    · nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hhx)]
    · have hyx : y ≤ x := le_of_not_ge hq
      have hyc : y ≤ c := by
        by_contra hn
        have hy' : c < y := lt_of_not_ge hn
        nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hyx), mul_pos ha (sub_pos.mpr hy')]
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr (hhy.trans hyc)),
        mul_nonneg hc.le (sub_nonneg.mpr hyx)]
def diagonalIndex (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
noncomputable def diagonalRows (s : Finset (ℕ × ℕ)) : Finset ℤ := s.image diagonalIndex
noncomputable def diagonalRow (s : Finset (ℕ × ℕ)) (q : ℤ) : Finset (ℕ × ℕ) :=
  s.filter (fun p => diagonalIndex p = q)
noncomputable def rowStart (q : ℤ) : ℕ := (-q).toNat
noncomputable def rowHeight (s : Finset (ℕ × ℕ)) (q : ℤ) : ℕ :=
  (diagonalRow s q).sup (fun p => min p.1 p.2)
theorem diagonalRow_nonempty (s : Finset (ℕ × ℕ)) (q : diagonalRows s) :
    (diagonalRow s q).Nonempty := by
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp q.property
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, he⟩⟩
theorem rowStart_add_min (p : ℕ × ℕ) :
    rowStart (diagonalIndex p) + min p.1 p.2 = p.2 := by
  simp only [rowStart, diagonalIndex]
  omega
noncomputable def rowEmbedding (s : Finset (ℕ × ℕ)) (p : s) :
    RowIndex (fun q : diagonalRows s => rowHeight s q) :=
  ⟨⟨diagonalIndex p, Finset.mem_image.mpr ⟨p, p.property, rfl⟩⟩,
    ⟨min p.val.1 p.val.2, Nat.lt_succ_of_le (by
      change min p.val.1 p.val.2 ≤ (diagonalRow s (diagonalIndex p.val)).sup _
      exact Finset.le_sup (f := fun t : ℕ × ℕ => min t.1 t.2)
        (b := p.val) (Finset.mem_filter.mpr ⟨p.property, rfl⟩))⟩⟩
theorem rowEmbedding_second (s : Finset (ℕ × ℕ)) (p : s) :
    rowStart (rowEmbedding s p).1 + ((rowEmbedding s p).2 : ℕ) = p.val.2 :=
  rowStart_add_min p
theorem rowEmbedding_first (s : Finset (ℕ × ℕ)) (p : s) :
    ((rowEmbedding s p).1 : ℤ) +
      ((rowStart (rowEmbedding s p).1 + ((rowEmbedding s p).2 : ℕ) : ℕ) : ℤ) = p.val.1 := by
  rw [rowEmbedding_second]
  change (p.val.1 : ℤ) - p.val.2 + p.val.2 = p.val.1
  omega
theorem rowEmbedding_injective (s : Finset (ℕ × ℕ)) : Function.Injective (rowEmbedding s) := by
  intro p p' h
  have hq := congrArg (fun i : RowIndex (fun q : diagonalRows s => rowHeight s q) => (i.1 : ℤ)) h
  have he := congrArg (fun i : RowIndex (fun q : diagonalRows s => rowHeight s q) =>
    rowStart i.1 + (i.2 : ℕ)) h
  rw [rowEmbedding_second, rowEmbedding_second] at he
  apply Subtype.ext
  apply Prod.ext
  · change (p.val.1 : ℤ) - p.val.2 = (p'.val.1 : ℤ) - p'.val.2 at hq
    omega
  · exact he
theorem rowEnvelope_dominated (s : Finset (ℕ × ℕ))
    (i : RowIndex (fun q : diagonalRows s => rowHeight s q)) :
    ∃ p ∈ s, diagonalIndex p = i.1 ∧ (i.2 : ℕ) ≤ min p.1 p.2 := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup (diagonalRow s i.1) (diagonalRow_nonempty s i.1)
    (fun p => min p.1 p.2)
  have hle : (i.2 : ℕ) ≤ rowHeight s i.1 := Nat.le_of_lt_succ i.2.isLt
  refine ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, ?_⟩
  exact he ▸ hle
theorem compressed_row_exponent_injective {Q : Type*} (q : Q → ℤ)
    (hq : Function.Injective q) (n : Q → ℕ) :
    Function.Injective (fun i : RowIndex n => (q i.1, ((i.2 : ℕ) : ℤ))) := by
  intro i j h
  have hq' : i.1 = j.1 := hq (congrArg Prod.fst h)
  obtain ⟨i, a⟩ := i
  obtain ⟨j, b⟩ := j
  dsimp at hq'
  subst j
  have he : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := congrArg Prod.snd h
  have hh : a = b := Fin.ext (by exact_mod_cast he)
  subst b
  rfl
theorem rowEnvelope_mem_triangle (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a * b ≤ c * (a + b))
    (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ nodeQuadrilateral a b c)
    (i : RowIndex (fun q : diagonalRows s => rowHeight s q)) :
    (((i.1 : ℤ) : ℝ), ((i.2 : ℕ) : ℝ)) ∈ rowTriangle a b c := by
  obtain ⟨p, hp, hq, hh⟩ := rowEnvelope_dominated s i
  have hx : ((i.2 : ℕ) : ℝ) ≤ (p.1 : ℝ) := by
    exact_mod_cast hh.trans (min_le_left _ _)
  have hy : ((i.2 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by
    exact_mod_cast hh.trans (min_le_right _ _)
  have he : (((i.1 : ℤ) : ℝ)) = (p.1 : ℝ) - p.2 := by
    rw [← hq]
    simp only [diagonalIndex, Int.cast_sub, Int.cast_natCast]
  rw [he]
  exact diagonal_compress_mem a b c _ _ _ ha hb hc hab (hs p hp) (Nat.cast_nonneg _) hx hy
theorem quadrilateral_jet_rank_of_triangle_test (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a * b ≤ c * (a + b))
    (r m : ℕ) (points : Fin r → ℂ × ℂ) (hi : Function.Injective points)
    (hnz : ∀ l, (points l).1 ≠ 0 ∧ (points l).2 ≠ 0)
    (htest : ∀ s : Finset (ℤ × ℤ), s.Nonempty →
      (∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ rowTriangle a b c) →
      ∀ d : ℤ × ℤ → ℂ, (∀ p ∈ s, d p ≠ 0) →
        ∃ l : Fin r, ¬ MixedJetZero (laurentEval s d) (points l).1 (points l).2 m)
    (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ nodeQuadrilateral a b c) :
    ∃ p : Fin r → ℂ × ℂ, Function.Injective p ∧
      (∀ i, (p i).1 ≠ 0 ∧ (p i).2 ≠ 0) ∧
      LinearIndependent ℂ (fun e : s => finiteJetColumn r m p
        (fun x z => x ^ e.val.1 * z ^ e.val.2)) := by
  classical
  let q : diagonalRows s → ℤ := Subtype.val
  let n : diagonalRows s → ℕ := fun q => rowHeight s q
  have h₀ : LinearIndependent ℂ (fun i : RowIndex n => finiteJetColumn r m points
      (fun u z => u ^ q i.1 * z ^ (i.2 : ℕ))) := by
    have he := compressed_row_exponent_injective q Subtype.val_injective n
    have hh := monomial_jet_rank_of_test (rowTriangle a b c) r m points hnz htest
      (fun i : RowIndex n => (q i.1, ((i.2 : ℕ) : ℤ))) he
      (by simpa only [Int.cast_natCast] using rowEnvelope_mem_triangle a b c ha hb hc hab s hs)
    simpa only [zpow_natCast] using hh
  obtain ⟨p, hpi, hpn, hp⟩ := diagonal_row_compression q (fun q => rowStart q) n
    r m points hi (fun l => (hnz l).1) h₀
  refine ⟨p, hpi, hpn, ?_⟩
  have hres := hp.comp (rowEmbedding s) (rowEmbedding_injective s)
  convert hres using 1
  funext e
  congr 1
  funext x z
  dsimp only [q]
  rw [rowEmbedding_first, rowEmbedding_second, zpow_natCast]
open scoped BigOperators Topology
open Filter Set
end MaximalSeshadri.Interpolation
end
end
section -- MOD 382: OAI.AlgebraicGeometry.Seshadri.Interpolation.PrimitiveDirections
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
theorem exists_odd_integer_between (lo hi : ℝ) (hlen : 2 < hi - lo) :
    ∃ i : ℤ, Odd i ∧ lo < (i : ℝ) ∧ (i : ℝ) < hi := by
  let k : ℤ := ⌊(lo + 1) / 2⌋
  refine ⟨2 * k + 1, odd_two_mul_add_one k, ?_, ?_⟩
  · have h := Int.lt_floor_add_one ((lo + 1) / 2)
    change (lo + 1) / 2 < (k : ℝ) + 1 at h
    push_cast
    linarith
  · have h := Int.floor_le ((lo + 1) / 2)
    change (k : ℝ) ≤ (lo + 1) / 2 at h
    push_cast
    linarith
theorem primitive_direction_coordinates (d H T R : ℝ)
    (hd : 0 < d) (hH : 0 < H) (hT : 1 < T)
    (hR1 : 2 * (d * H) ≤ R) (hR2 : 8 * (1 + T) / d < R) :
    ∃ (t : ℝ) (i j : ℤ), T < t ∧ 0 < i ∧ 0 < j ∧ IsCoprime i j ∧
      (i : ℝ) / d + (j : ℝ) * (d * H * t / (1 + t)) = R ∧
      (j : ℝ) * (d * H / (1 + t)) < (i : ℝ) / d := by
  let W := d * H
  have hW : 0 < W := mul_pos hd hH
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < 2 * W) hR1
  have htwoW : 0 < 2 * W := by positivity
  have hx : 1 ≤ R / (2 * W) := (le_div_iff₀ htwoW).mpr (by simpa using hR1)
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  let j : ℤ := 2 ^ n
  have hj : 0 < j := pow_pos (by norm_num) _
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjlo : (j : ℝ) * (2 * W) ≤ R := by
    apply (le_div_iff₀ htwoW).mp
    simpa [j] using hnlo
  have hjhi : R < (j : ℝ) * (4 * W) := by
    have h := (div_lt_iff₀ htwoW).mp hnhi
    rw [pow_succ] at h
    have hjcast : (j : ℝ) = (2 : ℝ) ^ n := by simp [j]
    rw [← hjcast] at h
    nlinarith only [h]
  let a₀ := W * T / (1 + T)
  have hTp : 0 < 1 + T := by linarith
  have ha₀ : a₀ * (1 + T) = W * T := div_mul_cancel₀ _ hTp.ne'
  have hgap : (W - a₀) * (1 + T) = W := by nlinarith only [ha₀]
  have hR2' : 8 * (1 + T) < d * R := by
    have h := (div_lt_iff₀ hd).mp hR2
    nlinarith only [h]
  have hintlen : 2 < d * (R - (j : ℝ) * a₀) - d * (R - (j : ℝ) * W) := by
    apply (mul_lt_mul_iff_left₀ hTp).mp
    have hprod := mul_lt_mul_of_pos_left hjhi hd
    have heq :
        (d * (R - (j : ℝ) * a₀) - d * (R - (j : ℝ) * W)) * (1 + T) =
          d * (j : ℝ) * W := by
      calc
        _ = d * (j : ℝ) * ((W - a₀) * (1 + T)) := by ring
        _ = _ := by rw [hgap]
    rw [heq]
    nlinarith only [hprod, hR2']
  obtain ⟨i, hiOdd, hilo, hihi⟩ := exists_odd_integer_between
    (d * (R - (j : ℝ) * W)) (d * (R - (j : ℝ) * a₀)) hintlen
  have hiR : 0 < (i : ℝ) := by
    have hprod : 0 < d * (R - (j : ℝ) * W) :=
      mul_pos hd (by nlinarith only [hjlo, hR])
    exact hprod.trans hilo
  have hi : 0 < i := by exact_mod_cast hiR
  have hprim : IsCoprime i j := (Int.isCoprime_two_right.mpr hiOdd).pow_right
  let a := (R - (i : ℝ) / d) / (j : ℝ)
  have ha : a * (j : ℝ) = R - (i : ℝ) / d := div_mul_cancel₀ _ hjR.ne'
  have hilo' : R - (j : ℝ) * W < (i : ℝ) / d :=
    (lt_div_iff₀ hd).mpr (by nlinarith only [hilo])
  have hihi' : (i : ℝ) / d < R - (j : ℝ) * a₀ :=
    (div_lt_iff₀ hd).mpr (by nlinarith only [hihi])
  have ha₀a : a₀ < a := by
    apply (mul_lt_mul_iff_left₀ hjR).mp
    nlinarith only [hihi', ha]
  have haW : a < W := by
    apply (mul_lt_mul_iff_left₀ hjR).mp
    nlinarith only [hilo', ha]
  have ha₀pos : 0 < a₀ := div_pos (mul_pos hW (by linarith)) hTp
  have hap : 0 < a := ha₀pos.trans ha₀a
  have hWa : 0 < W - a := sub_pos.mpr haW
  let t := a / (W - a)
  have ht : T < t := by
    apply (lt_div_iff₀ hWa).mpr
    nlinarith only [ha₀a, ha₀, hTp]
  have htp : 0 < 1 + t := by linarith
  have hta : W * t / (1 + t) = a := by
    dsimp [t]
    field_simp
    nlinarith only [haW, hW]
  have htb : W / (1 + t) = W - a := by
    have haeq := (div_eq_iff htp.ne').mp hta
    apply (div_eq_iff htp.ne').mpr
    nlinarith only [haeq]
  refine ⟨t, i, j, ht, hi, hj, hprim, ?_, ?_⟩
  · change (i : ℝ) / d + (j : ℝ) * (W * t / (1 + t)) = R
    rw [hta]
    nlinarith only [ha]
  · change (j : ℝ) * (W / (1 + t)) < (i : ℝ) / d
    rw [htb]
    nlinarith only [ha, hjlo, hR]
def compressedTriangle (d H t : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(-(d * H / (1 + t)), 0), (d * H * t / (1 + t), 0), (0, 1 / d)}
def directionProjection (i j : ℤ) (p : ℝ × ℝ) : ℝ :=
  (i : ℝ) * p.2 - (j : ℝ) * p.1
theorem compressedTriangle_projection_endpoints (d H t : ℝ) (i j : ℤ)
    (hd : 0 < d) (hH : 0 < H) (ht : 0 < t) (hi : 0 < i) (hj : 0 < j)
    (hsep : (j : ℝ) * (d * H / (1 + t)) < (i : ℝ) / d) :
    IsLeast (directionProjection i j '' compressedTriangle d H t)
      (-(j : ℝ) * (d * H * t / (1 + t))) ∧
    IsGreatest (directionProjection i j '' compressedTriangle d H t) ((i : ℝ) / d) := by
  have ha : 0 < d * H * t / (1 + t) := by positivity
  have hb : 0 < d * H / (1 + t) := by positivity
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hic : 0 < (i : ℝ) / d := div_pos hi' hd
  have hmin (p : ℝ × ℝ) (hp : p ∈ compressedTriangle d H t) :
      -(j : ℝ) * (d * H * t / (1 + t)) ≤ directionProjection i j p := by
    have hh := planeForm_nonneg_on_hull (-(j : ℝ)) (i : ℝ)
      ((j : ℝ) * (d * H * t / (1 + t)))
      {(-(d * H / (1 + t)), 0), (d * H * t / (1 + t), 0), (0, 1 / d)}
    have hy := hh (by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> dsimp [planeForm] <;>
        simp only [mul_zero, mul_one_div, zero_add, add_zero, neg_mul, mul_neg, neg_neg] <;>
        nlinarith only [mul_pos hj' ha, mul_pos hj' hb, hic]) p hp
    dsimp [planeForm, directionProjection] at *
    linarith
  have hmax (p : ℝ × ℝ) (hp : p ∈ compressedTriangle d H t) :
      directionProjection i j p ≤ (i : ℝ) / d := by
    have hh := planeForm_nonneg_on_hull (j : ℝ) (-(i : ℝ)) ((i : ℝ) / d)
      {(-(d * H / (1 + t)), 0), (d * H * t / (1 + t), 0), (0, 1 / d)}
    have hy := hh (by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> dsimp [planeForm]
      · nlinarith only [hsep]
      · simp only [mul_zero, add_zero]
        exact add_nonneg (mul_pos hj' ha).le hic.le
      · simp [div_eq_mul_inv]) p hp
    dsimp [planeForm, directionProjection] at *
    linarith
  have hB : (d * H * t / (1 + t), 0) ∈ compressedTriangle d H t :=
    subset_convexHull ℝ _ (by simp)
  have hC : (0, 1 / d) ∈ compressedTriangle d H t :=
    subset_convexHull ℝ _ (by simp)
  constructor
  · refine ⟨⟨_, hB, ?_⟩, ?_⟩
    · simp [directionProjection]
    · rintro y ⟨p, hp, rfl⟩
      exact hmin p hp
  · refine ⟨⟨_, hC, ?_⟩, ?_⟩
    · simp [directionProjection, div_eq_mul_inv]
    · rintro y ⟨p, hp, rfl⟩
      exact hmax p hp
theorem eventual_primitive_direction (d H T : ℝ)
    (hd : 0 < d) (hH : 0 < H) (hT : 1 < T) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∃ (t : ℝ) (i j : ℤ), T < t ∧ IsCoprime i j ∧
        sSup (directionProjection i j '' compressedTriangle d H t) -
          sInf (directionProjection i j '' compressedTriangle d H t) =
            Real.sqrt ((r : ℝ) * H) := by
  have hlim : Filter.Tendsto (fun r : ℕ => Real.sqrt ((r : ℝ) * H))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hH)
  have hev := (hlim.eventually (Filter.eventually_ge_atTop (2 * (d * H)))).and
    (hlim.eventually (Filter.eventually_gt_atTop (8 * (1 + T) / d)))
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max r₀ 1, by omega, ?_⟩
  intro r hr
  obtain ⟨hR1, hR2⟩ := hr₀ r (by omega)
  obtain ⟨t, i, j, ht, hi, hj, hprim, hlen, hsep⟩ :=
    primitive_direction_coordinates d H T (Real.sqrt ((r : ℝ) * H)) hd hH hT hR1 hR2
  obtain ⟨hmin, hmax⟩ := compressedTriangle_projection_endpoints d H t i j hd hH
    (by linarith) hi hj hsep
  refine ⟨t, i, j, ht, hprim, ?_⟩
  rw [hmin.csInf_eq, hmax.csSup_eq]
  nlinarith only [hlen]
end MaximalSeshadri.Interpolation
end
end
section -- MOD 383: OAI.AlgebraicGeometry.Seshadri.Interpolation.CyclicLattices
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
def latticeHeight (i j : ℤ) (p : ℤ × ℤ) : ℤ := i * p.2 - j * p.1
def latticeCoord (r : ℕ) (i j a b : ℤ) (e p : ℤ × ℤ) : ℤ × ℤ :=
  (a * (p.1 - e.1) + b * (p.2 - e.2),
    (latticeHeight i j p - latticeHeight i j e) / (r : ℤ))
theorem latticeCoord_reconstruct (r : ℕ) (i j a b : ℤ) (e p : ℤ × ℤ)
    (hbez : a * i + b * j = 1)
    (hp : (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e) :
    (i * (latticeCoord r i j a b e p).1 - r * b * (latticeCoord r i j a b e p).2,
      j * (latticeCoord r i j a b e p).1 + r * a * (latticeCoord r i j a b e p).2) =
      (p.1 - e.1, p.2 - e.2) := by
  have hd := Int.mul_ediv_cancel' hp
  dsimp [latticeHeight] at hd
  apply Prod.ext
  · dsimp [latticeCoord, latticeHeight]
    linear_combination (p.1 - e.1) * hbez - b * hd
  · dsimp [latticeCoord, latticeHeight]
    linear_combination (p.2 - e.2) * hbez + a * hd
theorem latticeCoord_injOn (r : ℕ) (i j a b : ℤ) (e : ℤ × ℤ)
    (hbez : a * i + b * j = 1) :
    Set.InjOn (latticeCoord r i j a b e)
      {p | (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e} := by
  intro p hp q hq he
  have hp' := latticeCoord_reconstruct r i j a b e p hbez hp
  have hq' := latticeCoord_reconstruct r i j a b e q hbez hq
  rw [he] at hp'
  have hdiff := hp'.symm.trans hq'
  exact Prod.ext (by linarith only [congrArg Prod.fst hdiff])
    (by linarith only [congrArg Prod.snd hdiff])
noncomputable def cyclicTorusPoint (ζ : ℂ) (i j : ℤ) (l : ℕ) : ℂ × ℂ :=
  (ζ ^ (-((l : ℤ) * j)), ζ ^ ((l : ℤ) * i))
theorem cyclicTorusPoint_character (ζ : ℂ) (hζ : ζ ≠ 0) (i j : ℤ) (l : ℕ)
    (p : ℤ × ℤ) :
    (cyclicTorusPoint ζ i j l).1 ^ p.1 * (cyclicTorusPoint ζ i j l).2 ^ p.2 =
      ζ ^ ((l : ℤ) * latticeHeight i j p) := by
  dsimp [cyclicTorusPoint, latticeHeight]
  rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hζ]
  congr 1
  ring
theorem cyclicTorusPoint_injective (ζ : ℂ) (r : ℕ) (hr : 0 < r)
    (hζ : IsPrimitiveRoot ζ r) (i j : ℤ) (hprim : IsCoprime i j) :
    Function.Injective (fun l : Fin r => cyclicTorusPoint ζ i j l) := by
  obtain ⟨a, b, hab⟩ := hprim
  intro l n he
  have hχ := congrArg (fun p : ℂ × ℂ => p.1 ^ (-b) * p.2 ^ a) he
  have hζ0 := (hζ.isUnit hr.ne').ne_zero
  simp only [cyclicTorusPoint_character ζ hζ0 i j _ (-b, a)] at hχ
  have hh : latticeHeight i j (-b, a) = 1 := by dsimp [latticeHeight]; nlinarith only [hab]
  rw [hh] at hχ
  simp only [mul_one, zpow_natCast] at hχ
  exact Fin.ext (hζ.pow_inj l.isLt n.isLt hχ)
noncomputable def latticeAffine (r : ℕ) (i j a b : ℤ) (e : ℤ × ℤ) :
    (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := ((a : ℝ) * (p.1 - e.1) + (b : ℝ) * (p.2 - e.2),
    ((i : ℝ) * (p.2 - e.2) - (j : ℝ) * (p.1 - e.1)) / r)
  linear :=
    { toFun := fun p => ((a : ℝ) * p.1 + (b : ℝ) * p.2,
        ((i : ℝ) * p.2 - (j : ℝ) * p.1) / r)
      map_add' := by intro p q; ext <;> dsimp <;> ring
      map_smul' := by intro c p; ext <;> dsimp <;> ring }
  map_vadd' := by intro p v; ext <;> dsimp <;> ring
theorem latticeCoord_cast (r : ℕ) (hr : 0 < r) (i j a b : ℤ) (e p : ℤ × ℤ)
    (hp : (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e) :
    (((latticeCoord r i j a b e p).1 : ℝ), ((latticeCoord r i j a b e p).2 : ℝ)) =
      latticeAffine r i j a b e ((p.1 : ℝ), (p.2 : ℝ)) := by
  have hrR : ((r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Prod.ext
  · simp [latticeCoord, latticeAffine]
  · dsimp [latticeCoord, latticeAffine]
    rw [Int.cast_div hp hrR]
    push_cast
    simp only [latticeHeight]
    push_cast
    ring
theorem latticeAffine_det (r : ℕ) (i j a b : ℤ) (e : ℤ × ℤ)
    (hbez : a * i + b * j = 1) (p q v : ℝ × ℝ) :
    ((latticeAffine r i j a b e q).1 - (latticeAffine r i j a b e p).1) *
        ((latticeAffine r i j a b e v).2 - (latticeAffine r i j a b e p).2) -
      ((latticeAffine r i j a b e v).1 - (latticeAffine r i j a b e p).1) *
        ((latticeAffine r i j a b e q).2 - (latticeAffine r i j a b e p).2) =
      ((q.1 - p.1) * (v.2 - p.2) - (v.1 - p.1) * (q.2 - p.2)) / r := by
  have hbR : (a : ℝ) * i + (b : ℝ) * j = 1 := by exact_mod_cast hbez
  dsimp [latticeAffine]
  linear_combination (((q.1 - p.1) * (v.2 - p.2) - (v.1 - p.1) *
    (q.2 - p.2)) / r) * hbR
theorem MomentJetZero.congr {α : Type*} (s : Finset α)
    (c c' x x' y y' : α → ℂ) (m : ℕ) (hjet : MomentJetZero s c x y m)
    (hc : ∀ p ∈ s, c' p = c p) (hx : ∀ p ∈ s, x' p = x p)
    (hy : ∀ p ∈ s, y' p = y p) : MomentJetZero s c' x' y' m := by
  intro a b hab
  convert hjet a b hab using 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [hc p hp, hx p hp, hy p hp]
theorem MomentJetZero.nonzeroSupport {α : Type*} (s : Finset α)
    (c x y : α → ℂ) (m : ℕ) (hjet : MomentJetZero s c x y m) :
    MomentJetZero (s.filter (fun p => c p ≠ 0)) c x y m := by
  classical
  intro a b hab
  rw [Finset.sum_filter]
  convert hjet a b hab using 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : c p = 0 <;> simp [hp]
theorem latticeCoord_cast_complex (r : ℕ) (hr : 0 < r) (i j a b : ℤ) (e p : ℤ × ℤ)
    (hp : (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e) :
    (((latticeCoord r i j a b e p).1 : ℂ), ((latticeCoord r i j a b e p).2 : ℂ)) =
      ((a : ℂ) * p.1 + (b : ℂ) * p.2 - ((a : ℂ) * e.1 + (b : ℂ) * e.2),
        (-(j : ℂ) / r) * p.1 + ((i : ℂ) / r) * p.2 +
          (((j : ℂ) * e.1 - (i : ℂ) * e.2) / r)) := by
  have hrC : ((r : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Prod.ext
  · simp only [latticeCoord, Int.cast_add, Int.cast_mul, Int.cast_sub]
    ring
  · dsimp only [latticeCoord]
    rw [Int.cast_div hp hrC]
    simp only [latticeHeight]
    push_cast
    ring
theorem lattice_coordinate_moments (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (r m : ℕ)
    (hr : 0 < r) (i j a b : ℤ) (e : ℤ × ℤ)
    (hcos : ∀ p ∈ s, (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e)
    (hjet : MomentJetZero s c (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m) :
    MomentJetZero s c (fun p => ((latticeCoord r i j a b e p).1 : ℂ))
      (fun p => ((latticeCoord r i j a b e p).2 : ℂ)) m := by
  have h := MomentJetZero.affine s c (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m hjet
    (a : ℂ) (b : ℂ) (-((a : ℂ) * e.1 + (b : ℂ) * e.2))
    (-(j : ℂ) / r) ((i : ℂ) / r)
    (((j : ℂ) * e.1 - (i : ℂ) * e.2) / r)
  intro x y hxy
  convert h x y hxy using 1
  apply Finset.sum_congr rfl
  intro p hp
  have heq := latticeCoord_cast_complex r hr i j a b e p (hcos p hp)
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp only at h1 h2
  dsimp only
  rw [h1, h2]
  simp only [sub_eq_add_neg]
theorem lattice_moments (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (r m : ℕ)
    (hr : 0 < r) (i j a b : ℤ) (e : ℤ × ℤ) (hbez : a * i + b * j = 1)
    (hcos : ∀ p ∈ s, (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e)
    (hjet : MomentJetZero s c (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m) :
    EulerJetZero (s.image (latticeCoord r i j a b e))
      (c ∘ Function.invFunOn (latticeCoord r i j a b e) s) m := by
  have hinj : Set.InjOn (latticeCoord r i j a b e) s :=
    (latticeCoord_injOn r i j a b e hbez).mono hcos
  have h' := lattice_coordinate_moments s c r m hr i j a b e hcos hjet
  exact (eulerJetZero_iff_momentJetZero _ _ _).mpr
    (MomentJetZero.image s c (latticeCoord r i j a b e) hinj
      (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m h')
theorem latticeAffine_snd_sub (r : ℕ) (i j a b : ℤ) (e : ℤ × ℤ)
    (p q : ℝ × ℝ) :
    (latticeAffine r i j a b e q).2 - (latticeAffine r i j a b e p).2 =
      (directionProjection i j q - directionProjection i j p) / r := by
  dsimp [latticeAffine, directionProjection]
  ring
theorem sqrt_mul_div (r : ℕ) (hr : 0 < r) (H : ℝ) (hH : 0 < H) :
    Real.sqrt ((r : ℝ) * H) / r = Real.sqrt (H / r) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [Real.sqrt_div (le_of_lt hH), Real.sqrt_mul hrR.le]
  have hs : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrR
  have hs2 := Real.sq_sqrt hrR.le
  apply (div_eq_div_iff hrR.ne' hs.ne').mpr
  calc
    _ = Real.sqrt H * (Real.sqrt (r : ℝ)) ^ 2 := by ring
    _ = _ := by rw [hs2]
end MaximalSeshadri.Interpolation
end
end
section -- MOD 384: OAI.AlgebraicGeometry.Seshadri.Interpolation.TorusJets
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
theorem triangle_cyclic_jet_test (p₀ p₁ p₂ : ℝ × ℝ) (H : ℝ) (hH : 0 < H)
    (r : ℕ) (hr : 0 < r) (i j : ℤ) (hprim : IsCoprime i j)
    (h01 : directionProjection i j p₀ ≤ directionProjection i j p₁)
    (h12 : directionProjection i j p₁ ≤ directionProjection i j p₂)
    (hrange : directionProjection i j p₂ - directionProjection i j p₀ =
      Real.sqrt ((r : ℝ) * H))
    (harea : triangleDoubleArea p₀ p₁ p₂ = H)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (hsupp : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ convexHull ℝ {p₀, p₁, p₂})
    (c : ℤ × ℤ → ℂ) (hc : ∀ p ∈ s, c p ≠ 0)
    (m : ℕ) (hm : Real.sqrt (H / r) < (m : ℝ))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    ∃ l : Fin r, ¬ MixedJetZero (laurentEval s c)
      (cyclicTorusPoint ζ i j l).1 (cyclicTorusPoint ζ i j l).2 m := by
  classical
  by_contra! hall
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hζ0 : ζ ≠ 0 := (hζ.isUnit hr.ne').ne_zero
  have hmoment (l : ℕ) (hl : l < r) :
      MomentJetZero s (fun p => c p * ζ ^ ((l : ℤ) * latticeHeight i j p))
        (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m := by
    have h := mixedJetZero_moments s c (cyclicTorusPoint ζ i j l).1
      (cyclicTorusPoint ζ i j l).2
      (zpow_ne_zero _ hζ0) (zpow_ne_zero _ hζ0) m (hall ⟨l, hl⟩)
    apply h.congr s _ _ _ _ _ _ m
    · intro p _
      rw [mul_assoc, cyclicTorusPoint_character ζ hζ0]
    · intro _ _; rfl
    · intro _ _; rfl
  obtain ⟨e, he⟩ := hs
  let s' := s.filter (fun p => (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e)
  have hs' : s'.Nonempty := ⟨e, by simp [s', he]⟩
  have hcos : ∀ p ∈ s', (r : ℤ) ∣ latticeHeight i j p - latticeHeight i j e :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  have hproject : MomentJetZero s' c (fun p => (p.1 : ℂ)) (fun p => (p.2 : ℂ)) m :=
    root_project_moments s c _ _ (latticeHeight i j) r m hr ζ hζ hmoment (latticeHeight i j e)
  obtain ⟨a, b, hbez⟩ := hprim
  let f := latticeCoord r i j a b e
  let F := latticeAffine r i j a b e
  have hinj : Set.InjOn f s' := (latticeCoord_injOn r i j a b e hbez).mono hcos
  have hjet := lattice_moments s' c r m hr i j a b e hbez hcos hproject
  have h01' : (F p₀).2 ≤ (F p₁).2 := by
    have h := div_nonneg (sub_nonneg.mpr h01) hrR.le
    rw [← latticeAffine_snd_sub r i j a b e p₀ p₁] at h
    exact sub_nonneg.mp h
  have h12' : (F p₁).2 ≤ (F p₂).2 := by
    have h := div_nonneg (sub_nonneg.mpr h12) hrR.le
    rw [← latticeAffine_snd_sub r i j a b e p₁ p₂] at h
    exact sub_nonneg.mp h
  have hrange' : (F p₂).2 - (F p₀).2 = Real.sqrt (H / r) := by
    rw [latticeAffine_snd_sub, hrange, sqrt_mul_div r hr H hH]
  have harea' : triangleDoubleArea (F p₀) (F p₁) (F p₂) = (Real.sqrt (H / r)) ^ 2 := by
    dsimp only [triangleDoubleArea, F]
    rw [latticeAffine_det r i j a b e hbez, abs_div, abs_of_pos hrR]
    change triangleDoubleArea p₀ p₁ p₂ / r = _
    rw [harea, Real.sq_sqrt (div_pos hH hrR).le]
  have hsupp' : ∀ q ∈ s'.image f, ((q.1 : ℝ), (q.2 : ℝ)) ∈
      convexHull ℝ {F p₀, F p₁, F p₂} := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [latticeCoord_cast r hr i j a b e p (hcos p hp)]
    have hmem : F ((p.1 : ℝ), (p.2 : ℝ)) ∈ F '' convexHull ℝ {p₀, p₁, p₂} :=
      Set.mem_image_of_mem F (hsupp p (Finset.mem_filter.mp hp).1)
    simpa only [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_singleton] using hmem
  have hc' : ∀ q ∈ s'.image f, (c ∘ Function.invFunOn f s') q ≠ 0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [Function.comp_apply, hinj.leftInvOn_invFunOn hp]
    exact hc p (Finset.mem_filter.mp hp).1
  exact triangle_euler_test (F p₀) (F p₁) (F p₂) (Real.sqrt (H / r))
    (Real.sqrt_pos.mpr (div_pos hH hrR)) h01' h12' hrange' harea'
    (s'.image f) (hs'.image f) hsupp' _ hc' m hm hjet
theorem scaled_compressed_triangle (d H t k : ℝ) :
    k • compressedTriangle d H t =
      convexHull ℝ {(k * (d * H * t / (1 + t)), 0),
        (-(k * (d * H / (1 + t))), 0), (0, k / d)} := by
  rw [compressedTriangle, ← convexHull_smul]
  simp only [Set.smul_set_insert, Set.smul_set_singleton, Prod.smul_mk, smul_eq_mul,
    mul_neg, mul_zero, mul_one_div]
  rw [Set.insert_comm]
theorem scaled_compressed_area (d H t k : ℝ) (hd : 0 < d) (hH : 0 < H) (ht : 0 < t) :
    triangleDoubleArea (k * (d * H * t / (1 + t)), 0)
      (-(k * (d * H / (1 + t))), 0) (0, k / d) = k ^ 2 * H := by
  have htp : 1 + t ≠ 0 := by positivity
  have heq : (-(k * (d * H / (1 + t))) - k * (d * H * t / (1 + t))) * (k / d) =
      -(k ^ 2 * H) := by
    field_simp
    ring
  dsimp [triangleDoubleArea]
  simp only [sub_zero, mul_zero, sub_self, zero_sub]
  rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg k) hH.le)]
theorem sqrt_scale (k x : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (k ^ 2 * x) = k * Real.sqrt x := by
  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
theorem compressed_cyclic_jet_test (d H t : ℝ) (hd : 0 < d) (hH : 0 < H) (ht : 0 < t)
    (r : ℕ) (hr : 0 < r) (i j : ℤ) (hj : 0 < j) (hprim : IsCoprime i j)
    (hlen : (i : ℝ) / d + (j : ℝ) * (d * H * t / (1 + t)) = Real.sqrt ((r : ℝ) * H))
    (hsep : (j : ℝ) * (d * H / (1 + t)) < (i : ℝ) / d)
    (k m : ℕ) (hk : 0 < k) (hm : (k : ℝ) * Real.sqrt (H / r) < (m : ℝ))
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (hsupp : ∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ (k : ℝ) • compressedTriangle d H t)
    (c : ℤ × ℤ → ℂ) (hc : ∀ p ∈ s, c p ≠ 0) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    ∃ l : Fin r, ¬ MixedJetZero (laurentEval s c)
      (cyclicTorusPoint ζ i j l).1 (cyclicTorusPoint ζ i j l).2 m := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  let A := d * H * t / (1 + t)
  let B := d * H / (1 + t)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have h01 : directionProjection i j ((k : ℝ) * A, 0) ≤
      directionProjection i j (-((k : ℝ) * B), 0) := by
    dsimp [directionProjection]
    nlinarith only [mul_pos hjR (mul_pos hkR hA), mul_pos hjR (mul_pos hkR hB)]
  have h12 : directionProjection i j (-((k : ℝ) * B), 0) ≤
      directionProjection i j (0, (k : ℝ) / d) := by
    have h := mul_le_mul_of_nonneg_left hsep.le hkR.le
    dsimp [directionProjection]
    dsimp [B] at *
    calc
      _ = (k : ℝ) * ((j : ℝ) * (d * H / (1 + t))) := by ring
      _ ≤ (k : ℝ) * ((i : ℝ) / d) := h
      _ = _ := by ring
  have hsqrt : Real.sqrt ((r : ℝ) * ((k : ℝ) ^ 2 * H)) =
      (k : ℝ) * Real.sqrt ((r : ℝ) * H) := by
    rw [show (r : ℝ) * ((k : ℝ) ^ 2 * H) = (k : ℝ) ^ 2 * ((r : ℝ) * H) by ring,
      sqrt_scale _ _ hkR.le]
  have hrange : directionProjection i j (0, (k : ℝ) / d) -
      directionProjection i j ((k : ℝ) * A, 0) =
      Real.sqrt ((r : ℝ) * ((k : ℝ) ^ 2 * H)) := by
    rw [hsqrt, ← hlen]
    dsimp [directionProjection, A]
    ring
  have hm' : Real.sqrt ((k : ℝ) ^ 2 * H / r) < (m : ℝ) := by
    rw [mul_div_assoc, sqrt_scale _ _ hkR.le]
    exact hm
  apply triangle_cyclic_jet_test ((k : ℝ) * A, 0) (-((k : ℝ) * B), 0)
    (0, (k : ℝ) / d) ((k : ℝ) ^ 2 * H) (mul_pos (sq_pos_of_pos hkR) hH)
    r hr i j hprim h01 h12 hrange (scaled_compressed_area d H t k hd hH ht)
    s hs _ c hc m hm' ζ hζ
  intro p hp
  simpa only [scaled_compressed_triangle] using hsupp p hp
theorem eventual_torus_jet_test (d H T : ℝ) (hd : 0 < d) (hH : 0 < H) (hT : 1 < T) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∃ t : ℝ, T < t ∧ ∃ points : Fin r → ℂ × ℂ,
        Function.Injective points ∧ (∀ l, (points l).1 ≠ 0 ∧ (points l).2 ≠ 0) ∧
        ∀ (k m : ℕ), 0 < k → 0 < m → (k : ℝ) * Real.sqrt (H / r) < (m : ℝ) →
          ∀ (s : Finset (ℤ × ℤ)), s.Nonempty →
            (∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ (k : ℝ) • compressedTriangle d H t) →
            ∀ c : ℤ × ℤ → ℂ, (∀ p ∈ s, c p ≠ 0) →
              ∃ l : Fin r, ¬ MixedJetZero (laurentEval s c) (points l).1 (points l).2 m := by
  have hlim : Filter.Tendsto (fun r : ℕ => Real.sqrt ((r : ℝ) * H))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hH)
  have hev := (hlim.eventually (Filter.eventually_ge_atTop (2 * (d * H)))).and
    (hlim.eventually (Filter.eventually_gt_atTop (8 * (1 + T) / d)))
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max r₀ 1, by omega, ?_⟩
  intro r hr
  have hrpos : 0 < r := by omega
  obtain ⟨hR1, hR2⟩ := hr₀ r (by omega)
  obtain ⟨t, i, j, ht, _hi, hj, hprim, hlen, hsep⟩ :=
    primitive_direction_coordinates d H T (Real.sqrt ((r : ℝ) * H)) hd hH hT hR1 hR2
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ))
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hrpos.ne'
  have hζ0 : ζ ≠ 0 := (hζ.isUnit hrpos.ne').ne_zero
  refine ⟨t, ht, (fun l => cyclicTorusPoint ζ i j l),
    cyclicTorusPoint_injective ζ r hrpos hζ i j hprim, ?_, ?_⟩
  · intro l
    exact ⟨zpow_ne_zero _ hζ0, zpow_ne_zero _ hζ0⟩
  · intro k m hk _hm hm s hs hsupp c hc
    exact compressed_cyclic_jet_test d H t hd hH (by linarith) r hrpos i j hj hprim hlen hsep
      k m hk hm s hs hsupp c hc ζ hζ
open scoped BigOperators ContDiff
open Filter Topology
end MaximalSeshadri.Interpolation
end
end
section -- MOD 385: OAI.AlgebraicGeometry.Seshadri.Interpolation.GermInterpolation
section
namespace MaximalSeshadri.Interpolation
open scoped BigOperators Pointwise
open scoped BigOperators ContDiff
open Filter Topology
open scoped BigOperators Topology
open Filter Set
def initialExponentSet (V : Submodule ℂ (Exponent → ℂ)) (t : ℝ) : Set Exponent :=
  {e | ∃ c ∈ V, LexInitial c t e}
theorem exists_initial_basis (V : Submodule ℂ (Exponent → ℂ))
    [FiniteDimensional ℂ V] (t : ℝ) (ht : 0 < t) :
    (initialExponentSet V t).Finite ∧
      ∃ b : Module.Basis (initialExponentSet V t) ℂ V,
        ∀ e, LexInitial (b e : Exponent → ℂ) t e := by
  classical
  let E := initialExponentSet V t
  have hex (e : E) : ∃ c : V, LexInitial (c : Exponent → ℂ) t e := by
    obtain ⟨c, hc, he⟩ := e.property
    exact ⟨⟨c, hc⟩, he⟩
  choose c hc using hex
  have hli : LinearIndependent ℂ c := by
    apply LinearIndependent.of_comp V.subtype
    exact linearIndependent_of_lexInitial (fun e => (c e : Exponent → ℂ))
      (fun e => e.val) t hc Subtype.val_injective
  have : Finite E := hli.finite
  let := Fintype.ofFinite E
  let ev : V →ₗ[ℂ] (E → ℂ) := LinearMap.pi (fun e => (LinearMap.proj e.val).comp V.subtype)
  have hev : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro f hf
    by_contra hf0
    have hcoeff : (f : Exponent → ℂ) ≠ 0 := by
      intro h
      exact hf0 (Subtype.ext h)
    obtain ⟨e, he⟩ := exists_lexInitial f t ht hcoeff
    let ee : E := ⟨e, ⟨f, f.property, he⟩⟩
    have hh := congrFun (LinearMap.mem_ker.mp hf) ee
    exact he.1 hh
  have hcard : Fintype.card E = Module.finrank ℂ V := by
    apply le_antisymm hli.fintype_card_le_finrank
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hev
  refine ⟨Set.toFinite _, ?_⟩
  refine ⟨Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge, ?_⟩
  intro e
  simpa only [Module.Basis.mk_apply] using hc e
theorem card_initialExponentSet (V : Submodule ℂ (Exponent → ℂ))
    [FiniteDimensional ℂ V] (t : ℝ) (ht : 0 < t) :
    Nat.card (initialExponentSet V t) = Module.finrank ℂ V := by
  classical
  obtain ⟨hE, b, _⟩ := exists_initial_basis V t ht
  let := hE.fintype
  simpa only [Nat.card_eq_fintype_card] using (Module.finrank_eq_card_basis b).symm
theorem initial_monomial_jet_transfer (V : Submodule ℂ (Exponent → ℂ))
    [FiniteDimensional ℂ V] (hc : ∀ c ∈ V, ConvergentSeries c)
    (t : ℝ) (ht : 0 < t) (r m : ℕ) (p : Fin r → ℂ × ℂ)
    (hp : Function.Injective p)
    (hjet : LinearIndependent ℂ (fun e : initialExponentSet V t =>
      finiteJetColumn r m p (fun x z => x ^ e.val.1 * z ^ e.val.2))) :
    ∃ R : ℝ, 0 < R ∧ (∀ c ∈ V, DerivativeSummable c R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : Fin r → ℂ × ℂ, Function.Injective q ∧
        (∀ j, ‖(q j).1‖ < min ε R ∧ ‖(q j).2‖ < min ε R) ∧
        Function.Injective (fun f : V => finiteJetColumn r m q (seriesEval f)) := by
  classical
  obtain ⟨hE, b, hb⟩ := exists_initial_basis V t ht
  have := hE.to_subtype
  have hc' (e : initialExponentSet V t) : ConvergentSeries (b e : Exponent → ℂ) :=
    hc _ (b e).property
  obtain ⟨u, htu, hu⟩ := exists_strictWeight_of_lex
    (fun e => (b e : Exponent → ℂ)) (fun e => e.val) t ht hb
  obtain ⟨R, hR, hDR⟩ := exists_commonDerivativeRadius V hc
  refine ⟨R, hR, hDR, ?_⟩
  intro ε hε
  obtain ⟨q, hqi, hqn, hqj⟩ := initial_monomial_jet_transfer_strict
    (fun e => (b e : Exponent → ℂ)) (fun e => e.val) u (ht.trans htu) hu hc'
    r m p hp hjet (min ε R) (lt_min hε hR)
  have hqR (j) : ‖(q j).1‖ < R ∧ ‖(q j).2‖ < R :=
    ⟨(hqn j).1.trans_le (min_le_right _ _), (hqn j).2.trans_le (min_le_right _ _)⟩
  refine ⟨q, hqi, hqn, ?_⟩
  have hjli : LinearIndependent ℂ (seriesJetMap V R hDR r m q hqR ∘ b) := by
    simpa only [Function.comp_def, seriesJetMap_eq] using hqj
  have hinj := LinearMap.injective_of_linearIndependent b.span_eq hjli
  intro f g hfg
  apply hinj
  simpa only [seriesJetMap_eq] using hfg
theorem rowTriangle_scaled (d H t k : ℝ) :
    rowTriangle (k * (d * H * t / (1 + t))) (k * (d * H / (1 + t))) (k / d) =
      k • compressedTriangle d H t := by
  rw [scaled_compressed_triangle, rowTriangle, Set.insert_comm]
theorem exists_node_weight_range (d H : ℝ) (hd : 0 < d) (hH : 0 < H) :
    ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T < t → d ^ 2 * H * t < (1 + t) ^ 2 := by
  refine ⟨d ^ 2 * H + 2, ?_, ?_⟩
  · have hpos : 0 < d ^ 2 * H := mul_pos (sq_pos_of_pos hd) hH
    linarith
  intro t ht
  have hpos : 0 < d ^ 2 * H := mul_pos (sq_pos_of_pos hd) hH
  have ht0 : 0 < t := by linarith
  nlinarith [mul_pos ht0 (sub_pos.mpr ht)]
theorem scaled_node_parameters (d H t k : ℝ) (hd : 0 < d) (hH : 0 < H)
    (ht : 0 < t) (hk : 0 < k) (hweight : d ^ 2 * H * t < (1 + t) ^ 2) :
    (k * (d * H * t / (1 + t))) * (k * (d * H / (1 + t))) ≤
      (k / d) * (k * (d * H * t / (1 + t)) + k * (d * H / (1 + t))) := by
  have hden : 0 < 1 + t := by positivity
  have heq : (k / d) * (k * (d * H * t / (1 + t)) + k * (d * H / (1 + t))) =
      k ^ 2 * H := by
    field_simp; ring
  rw [heq]
  have hmul : d ^ 2 * H * t * (k ^ 2 * H) ≤ (1 + t) ^ 2 * (k ^ 2 * H) :=
    mul_le_mul_of_nonneg_right hweight.le (by positivity)
  have heq2 : (k * (d * H * t / (1 + t))) * (k * (d * H / (1 + t))) *
      (1 + t) ^ 2 = d ^ 2 * H * t * (k ^ 2 * H) := by
    field_simp
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hden)).mp
  rw [heq2, mul_comm (k ^ 2 * H)]
  exact hmul
theorem eventual_germ_jet_test (d H T : ℝ) (hd : 0 < d) (hH : 0 < H) (hT : 1 < T)
    (hweight : ∀ t : ℝ, T < t → d ^ 2 * H * t < (1 + t) ^ 2)
    (V : ℕ → Submodule ℂ (Exponent → ℂ))
    [∀ k, FiniteDimensional ℂ (V k)]
    (hconv : ∀ k c, c ∈ V k → ConvergentSeries c)
    (hbound : ∀ k, 0 < k → ∀ t, T < t → ∀ e ∈ initialExponentSet (V k) t,
      ((e.1 : ℝ), (e.2 : ℝ)) ∈ nodeQuadrilateral
        ((k : ℝ) * (d * H * t / (1 + t)))
        ((k : ℝ) * (d * H / (1 + t))) ((k : ℝ) / d)) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∀ k m : ℕ, 0 < k → 0 < m → (k : ℝ) * Real.sqrt (H / r) < (m : ℝ) →
      ∃ R : ℝ, 0 < R ∧ (∀ c ∈ V k, DerivativeSummable c R) ∧
        ∀ ε : ℝ, 0 < ε → ∃ q : Fin r → ℂ × ℂ, Function.Injective q ∧
          (∀ j, ‖(q j).1‖ < min ε R ∧ ‖(q j).2‖ < min ε R) ∧
          Function.Injective (fun f : V k => finiteJetColumn r m q (seriesEval f)) := by
  classical
  obtain ⟨r₀, hr₀, htorus⟩ := eventual_torus_jet_test d H T hd hH hT
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr k m hk hm hkm
  obtain ⟨t, ht, p, hpi, hpn, hp⟩ := htorus r hr
  have ht0 : 0 < t := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hE, _, _⟩ := exists_initial_basis (V k) t ht0
  let s := hE.toFinset
  have hmem (e : Exponent) : e ∈ s ↔ e ∈ initialExponentSet (V k) t := hE.mem_toFinset
  have htest : ∀ s : Finset (ℤ × ℤ), s.Nonempty →
      (∀ p ∈ s, ((p.1 : ℝ), (p.2 : ℝ)) ∈ rowTriangle
        ((k : ℝ) * (d * H * t / (1 + t)))
        ((k : ℝ) * (d * H / (1 + t))) ((k : ℝ) / d)) →
      ∀ c : ℤ × ℤ → ℂ, (∀ p ∈ s, c p ≠ 0) →
        ∃ l : Fin r, ¬ MixedJetZero (laurentEval s c) (p l).1 (p l).2 m := by
    simpa only [rowTriangle_scaled] using hp k m hk hm hkm
  obtain ⟨q, hqi, _, hq⟩ := quadrilateral_jet_rank_of_triangle_test
    ((k : ℝ) * (d * H * t / (1 + t)))
    ((k : ℝ) * (d * H / (1 + t))) ((k : ℝ) / d)
    (by positivity) (by positivity) (by positivity)
    (scaled_node_parameters d H t k hd hH ht0 hk0 (hweight t ht))
    r m p hpi hpn htest s (fun e he => hbound k hk t ht e ((hmem e).mp he))
  have hq' : LinearIndependent ℂ (fun e : initialExponentSet (V k) t =>
      finiteJetColumn r m q (fun x z => x ^ e.val.1 * z ^ e.val.2)) := by
    let f : initialExponentSet (V k) t → s := fun e => ⟨e.val, (hmem e.val).mpr e.property⟩
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun e : s => e.val) h
    exact hq.comp f hf
  exact initial_monomial_jet_transfer (V k) (hconv k) t ht0 r m q hqi hq'
end MaximalSeshadri.Interpolation
end
end
section -- MOD 386: OAI.AlgebraicGeometry.Seshadri.Jets.UniformAnalyticAlgebra
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped Topology
open Filter
variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
theorem exists_uniform_analytic_neighborhood
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ 0 ∈ U ∧
      ∀ p ∈ U, ∀ a, AnalyticAt ℂ (fun z => q (p+z) a) 0 := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let U : Set (ℂ × ℂ) := ⋂ a ∈ s, {p | AnalyticAt ℂ (fun z => q z a) p}
  have hU : IsOpen U := isOpen_biInter_finset fun a ha => isOpen_analyticAt ℂ _
  have h0 : (0 : ℂ × ℂ) ∈ U := by simp only [U, Set.mem_iInter]; exact fun a ha => hq a
  refine ⟨U,hU,h0,?_⟩
  intro p hp a
  have hall : AnalyticAt ℂ (fun z => q z a) p := by
    have ha : a ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact (Set.mem_iInter.mp (Set.mem_iInter.mp hp a) ha)
    | algebraMap c =>
      convert (analyticAt_const (𝕜 := ℂ) (v := c) (x := p)) using 1
      funext z
      exact (q z).commutes c
    | add a b ha hb ia ib =>
      convert ia.add ib using 1
      funext z
      exact map_add (q z) a b
    | mul a b ha hb ia ib =>
      have he : (fun z => q z (a*b)) = (fun z => q z a * q z b) :=
        funext fun z => map_mul (q z) a b
      rw [he]
      exact ia.mul ib
  have hh : AnalyticAt ℂ (fun z : ℂ × ℂ => p+z) 0 := analyticAt_const.add analyticAt_id
  have hall' : AnalyticAt ℂ (fun z => q z a) (p+0) := by simpa using hall
  exact hall'.comp hh
end
end MaximalSeshadri.AnalyticCoordinates
end
end
section -- MOD 387: OAI.AlgebraicGeometry.Seshadri.Geometry.EtaleAffineTest
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.ActualInterpolation MaximalSeshadri.LocalComparison
theorem Surface.eventual_etale_affine_section_test (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ U : S.scheme.affineOpens, ∃ eL : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ t : Fin 2 → Γ(S.scheme,U.1),
      (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale ∧
      letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
      ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ k m : ℕ,
        0 < k → 0 < m → (k:ℝ)*Real.sqrt ((selfIntersection S L:ℝ)/r) < (m:ℝ) →
        ∃ p : Fin r → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ), Function.Injective p ∧
          ∀ s : O S.scheme ⟶ (L.pow k).sheaf,
            (∀ i, affineCoefficient U (localPowerFrame U.1 eL k) s ∈
              (RingHom.ker (p i))^m) → s = 0 := by
  classical
  obtain ⟨d,hd,y,U,hyU,eL,t,het,q,hq0,hq,hjets,htinj,⟨V,hV,hV0,hqinj⟩,hbound⟩ :=
    S.exists_all_section_quadrilateral_etale L hL
  let : Nonempty U.1 := ⟨⟨y,hyU⟩⟩
  let : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
  have hft : (openScalars S.structureMap U.1).FiniteType := by
    exact (S.structureMap.finiteType_appLE (isAffineOpen_top _) U.2 (by simp)).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).surjective)
  let : Algebra.FiniteType ℂ Γ(S.scheme,U.1) := (RingHom.finiteType_algebraMap.mp hft)
  obtain ⟨W,hW,hW0,hqat⟩ := exists_uniform_analytic_neighborhood q hq
  let : ∀ k : ℕ, Module ℂ (GlobalSections S.scheme (modulePow S.scheme L.sheaf k)) :=
    fun k => complexSectionModule S.structureMap (L.pow k).sheaf
  let coord (k : ℕ) := affineCoefficientLinear S.structureMap U (localPowerFrame U.1 eL k)
  let C (k : ℕ) := germCoefficients (coord k) q hq
  have hci (k : ℕ) : Function.Injective (C k) :=
    germCoefficients_injective_of_taylor (coord k) q hq
      (affineCoefficientLinear_injective S.structureMap (L.pow k) U _) htinj
  let F (k : ℕ) := LinearMap.range (C k)
  let : ∀ k : ℕ, FiniteDimensional ℂ (F k) := fun k =>
    @Module.Finite.range ℂ _ _ _ _ (complexSectionModule S.structureMap (L.pow k).sheaf)
      _ _ (S.sections_finite L hL (L.pow k)) (C k)
  have hconv : ∀ k c, c ∈ F k → ConvergentSeries c := by
    rintro k c ⟨s,rfl⟩
    exact (analyticCoefficients_spec (analyticPullback q hq (coord k s))).1
  have hH : 0 < (selfIntersection S L:ℝ) := by exact_mod_cast S.selfIntersection_pos L hL
  obtain ⟨T,hT,hweight⟩ := Interpolation.exists_node_weight_range (d:ℝ)
    (selfIntersection S L:ℝ) (by exact_mod_cast hd) hH
  have hbound' : ∀ k, 0 < k → ∀ t, T < t → ∀ e ∈ Interpolation.initialExponentSet (F k) t,
      ((e.1:ℝ),(e.2:ℝ)) ∈ Interpolation.nodeQuadrilateral
        ((k:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)*t/(1+t)))
        ((k:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)/(1+t))) ((k:ℝ)/d) := by
    intro k hk t ht e he
    obtain ⟨c,⟨s,hs⟩,hc⟩ := he
    have heq := germCoefficients_eq_bivariate (coord k) q hq s
    have hsne : s ≠ 0 := by
      intro hs0
      have hc0 : c = 0 := by rw [← hs,hs0,map_zero]
      exact hc.1 (by rw [hc0]; rfl)
    have HH := hbound k hk s hsne (localPowerFrame U.1 eL k) t (by linarith) e
    apply HH
    change LexInitial (NodalLocal.bivariateCoeff
      (bivariateTaylor q hq (coord k s))) t e
    rw [← heq,hs]
    exact hc
  obtain ⟨r₀,hr₀,htest⟩ := Interpolation.eventual_germ_jet_test (d:ℝ)
    (selfIntersection S L:ℝ) T (by exact_mod_cast hd) hH hT hweight F hconv hbound'
  refine ⟨U,eL,t,het,r₀,hr₀,?_⟩
  intro r hr k m hk hm hkm
  obtain ⟨R,hR,hs,ht⟩ := htest r hr k m hk hm hkm
  obtain ⟨p,hp,-,hzero⟩ := idealPower_test_of_series_test (coord k) q hq (hci k)
    (V ∩ W) (hV.inter hW) ⟨hV0,hW0⟩ (hqinj.mono Set.inter_subset_left)
    (fun z hz => hqat z hz.2) r m R hR hs ht
  exact ⟨p,hp,hzero⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 388: OAI.AlgebraicGeometry.Seshadri.Jets.JetOpenness
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped BigOperators
open Set
variable (K R : Type*) [Field K] [CommRing R] [Algebra K R]
def kernelPoint (p : R →ₐ[K] K) : PrimeSpectrum R :=
  ⟨RingHom.ker p, RingHom.ker_isPrime p⟩
abbrev rationalPointTopology : TopologicalSpace (R →ₐ[K] K) :=
  TopologicalSpace.induced (kernelPoint K R) inferInstance
lemma isOpen_eval_ne_zero (f : R) :
    @IsOpen (R →ₐ[K] K) (rationalPointTopology K R) {p | p f ≠ 0} := by
  let _ := rationalPointTopology K R
  have hc : Continuous (kernelPoint K R) := continuous_induced_dom
  have heq : {p : R →ₐ[K] K | p f ≠ 0} =
      (kernelPoint K R) ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) := by
    ext p
    simp [kernelPoint, RingHom.mem_ker]
  rw [heq]
  exact (PrimeSpectrum.basicOpen f).isOpen.preimage hc
variable {K R}
lemma injective_mulVec_iff_exists_det {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ ∃ B : Matrix n m K, (B * M).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr h)
    refine ⟨LinearMap.toMatrix' f, ?_⟩
    have heq := congrArg LinearMap.toMatrix' hf
    simp only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] at heq
    rw [heq, Matrix.det_one]
    exact one_ne_zero
  · rintro ⟨B, hB⟩
    have hinj : Function.Injective (B * M).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB))
    intro x y hxy
    apply hinj
    simp only [← Matrix.mulVec_mulVec]
    rw [hxy]
theorem isOpen_injective_evaluation {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n R) :
    @IsOpen (R →ₐ[K] K) (rationalPointTopology K R)
      {p | Function.Injective (M.map p).mulVec} := by
  classical
  let _ := rationalPointTopology K R
  have hdet (B : Matrix n m K) (p : R →ₐ[K] K) :
      p ((B.map (algebraMap K R) * M).det) = (B * M.map p).det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul]
    congr 2
    ext i j
    exact p.commutes (B i j)
  have heq : {p : R →ₐ[K] K | Function.Injective (M.map p).mulVec} =
      ⋃ B : Matrix n m K, {p : R →ₐ[K] K | p ((B.map (algebraMap K R) * M).det) ≠ 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hdet, injective_mulVec_iff_exists_det]
  rw [heq]
  exact isOpen_iUnion fun B => isOpen_eval_ne_zero K R _
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped BigOperators
variable {F S V ι : Type*} [Field F] [CommRing S] [Algebra F S]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Finite ι]
theorem isOpen_regular_linear_test (ℓ : V →ₗ[F] (ι → S)) :
    @IsOpen (S →ₐ[F] F) (rationalPointTopology F S)
      {ρ | ∀ v, (∀ i, ρ (ℓ v i) = 0) → v = 0} := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let b := Module.finBasis F V
  let M : Matrix ι (Fin (Module.finrank F V)) S := fun i j => ℓ (b j) i
  let g (ρ : S →ₐ[F] F) : V →ₗ[F] (ι → F) :=
    LinearMap.pi fun i => ρ.toLinearMap.comp ((LinearMap.proj i).comp ℓ)
  have hmat (ρ : S →ₐ[F] F) : M.map ρ =
      LinearMap.toMatrix' ((g ρ).comp b.equivFun.symm.toLinearMap) := by
    ext i j
    simp [M, g, LinearMap.toMatrix'_apply, Module.Basis.equivFun_symm_apply]
    rfl
  have heq : {ρ : S →ₐ[F] F | ∀ v, (∀ i, ρ (ℓ v i) = 0) → v = 0} =
      {ρ : S →ₐ[F] F | Function.Injective (M.map ρ).mulVec} := by
    ext ρ
    simp only [Set.mem_ofPred_eq]
    rw [hmat]
    change (∀ v, (∀ i, ρ (ℓ v i) = 0) → v = 0) ↔
      Function.Injective (Matrix.toLin' (LinearMap.toMatrix'
        ((g ρ).comp b.equivFun.symm.toLinearMap)))
    rw [Matrix.toLin'_toMatrix']
    constructor
    · intro h
      have hg : Function.Injective (g ρ) := by
        intro v w hvw
        apply sub_eq_zero.mp
        apply h (v - w)
        intro i
        have hi := congrFun hvw i
        change ρ (ℓ v i) = ρ (ℓ w i) at hi
        simpa only [map_sub, Pi.sub_apply, sub_eq_zero] using hi
      exact hg.comp b.equivFun.symm.injective
    · intro h v hv
      have hg : Function.Injective (g ρ) := by
        intro x y hxy
        have hh : b.equivFun x = b.equivFun y := h (by simpa using hxy)
        exact b.equivFun.injective hh
      apply hg
      ext i
      change ρ (ℓ v i) = (g ρ) 0 i
      rw [map_zero]
      exact hv i
  rw [heq]
  exact isOpen_injective_evaluation M
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
variable {σ F S V : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
  [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
include σ
theorem isOpen_jet_separation (ℓ : V →ₗ[F] S) (n : ℕ) (hn : 0 < n) :
    @IsOpen (S →ₐ[F] F) (rationalPointTopology F S)
      {ρ | ∀ v, ℓ v ∈ (RingHom.ker ρ)^n → v = 0} := by
  obtain ⟨D, hD⟩ := exists_regular_jet_coeffs (σ := σ) (F := F) (S := S) n hn
  have heq : {ρ : S →ₐ[F] F | ∀ v, ℓ v ∈ (RingHom.ker ρ)^n → v = 0} =
      {ρ : S →ₐ[F] F | ∀ v, (∀ d, ρ ((D.comp ℓ) v d) = 0) → v = 0} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, LinearMap.comp_apply, hD]
  rw [heq]
  exact isOpen_regular_linear_test (D.comp ℓ)
end
noncomputable section
variable {ι σ F R V : Type*} [Finite ι] [Finite σ] [Field F]
  [CommRing R] [Algebra F R] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra F (S i)]
  [∀ i, Algebra (MvPolynomial σ F) (S i)]
  [∀ i, IsScalarTower F (MvPolynomial σ F) (S i)]
  [∀ i, Algebra.FormallyEtale (MvPolynomial σ F) (S i)]
  [∀ i, Algebra.EssFiniteType (MvPolynomial σ F) (S i)]
include σ
theorem isOpen_multipoint_jet_separation (φ : ∀ i, S i →ₐ[F] R)
    (ℓ : ∀ i, V →ₗ[F] S i) (n : ℕ) (hn : 0 < n) :
    @IsOpen (R →ₐ[F] F) (rationalPointTopology F R)
      {ρ | ∀ v, (∀ i, ℓ i v ∈ (RingHom.ker (ρ.comp (φ i)))^n) → v = 0} := by
  classical
  choose D hD using fun i =>
    exists_regular_jet_coeffs (σ := σ) (F := F) (S := S i) n hn
  let C : V →ₗ[F] ((ι × JetIndex σ n) → R) := LinearMap.pi fun j =>
    (φ j.1).toLinearMap.comp ((LinearMap.proj j.2).comp ((D j.1).comp (ℓ j.1)))
  have heq : {ρ : R →ₐ[F] F | ∀ v,
      (∀ i, ℓ i v ∈ (RingHom.ker (ρ.comp (φ i)))^n) → v = 0} =
      {ρ : R →ₐ[F] F | ∀ v, (∀ j, ρ (C v j) = 0) → v = 0} := by
    ext ρ
    simp only [Set.mem_ofPred_eq]
    apply forall_congr'
    intro v
    apply imp_congr_left
    constructor
    · intro h j
      exact (hD j.1 (ρ.comp (φ j.1)) (ℓ j.1 v)).mp (h j.1) j.2
    · intro h i
      apply (hD i (ρ.comp (φ i)) (ℓ i v)).mpr
      exact fun d => h (i, d)
  rw [heq]
  exact isOpen_regular_linear_test C
end
end MaximalSeshadri.AlgebraicJets
end
end
section -- MOD 389: OAI.AlgebraicGeometry.Seshadri.Jets.JetOpenConfigurations
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.ProjectiveBertini MaximalSeshadri.AlgebraicJets
theorem exists_open_jet_configuration (S : Surface) (r : ℕ)
    (U : S.scheme.affineOpens) (t : Fin 2 → Γ(S.scheme,U.1))
    (het : (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale)
    {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (ℓ : letI := (openScalars S.structureMap U.1).toAlgebra;
      A →ₗ[ℂ] Γ(S.scheme,U.1))
    (m : ℕ) (hm : 0 < m)
    (p : letI := (openScalars S.structureMap U.1).toAlgebra;
      Fin r → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ))
    (hp : ∀ a, (∀ i, ℓ a ∈ (RingHom.ker (p i))^m) → a = 0) :
    ∃ W : (surfacePower S r).left.Opens,
      tupleImage S r (fun i => affineComplexPoint S.structureMap U (p i)) ∈ W ∧
      ∀ q : Fin r → ComplexPoint S, tupleImage S r q ∈ W →
        ∃ ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
          Fin r → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
          (∀ i, affineComplexPoint S.structureMap U (ρ i) = q i) ∧
          ∀ a, (∀ i, ℓ a ∈ (RingHom.ker (ρ i))^m) → a = 0 := by
  classical
  let := (openScalars S.structureMap U.1).toAlgebra
  let φt := MvPolynomial.aeval (R := ℂ) t
  let := φt.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) :=
    IsScalarTower.of_algebraMap_eq fun c => (φt.commutes c).symm
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) :=
    RingHom.etale_algebraMap.mp het
  let Q := surfacePower S r
  let pr (i : Fin r) : Q.left ⟶ S.scheme := (Pi.π (fun _ : Fin r => Over.mk S.structureMap) i).left
  have hpr (i : Fin r) : pr i ≫ S.structureMap = Q.hom := Over.w _
  let pp : Fin r → ComplexPoint S := fun i => affineComplexPoint S.structureMap U (p i)
  let x := tupleImage S r pp
  let B : Q.left.Opens := ⟨⋂ i, pr i ⁻¹' (U.1 : Set S.scheme),
    isOpen_iInter_of_finite fun i => U.1.isOpen.preimage (pr i).continuous⟩
  have hxB : x ∈ B := by
    change x ∈ ⋂ i, pr i ⁻¹' (U.1 : Set S.scheme)
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro i
    change ((Pi.lift pp) ≫ Pi.π (fun _ : Fin r => Over.mk S.structureMap) i).left (fieldPoint ℂ) ∈ U.1
    rw [Pi.lift_π]
    change U.2.fromSpec _ ∈ (U.1 : Set S.scheme)
    rw [← U.2.range_fromSpec]
    exact Set.mem_range_self _
  obtain ⟨V,hV,hxV,hVB⟩ := exists_isAffineOpen_mem_and_subset hxB
  let V' : Q.left.affineOpens := ⟨V,hV⟩
  let := (openScalars Q.hom V).toAlgebra
  have hVU (i : Fin r) : V ≤ pr i ⁻¹ᵁ U.1 := fun z hz =>
    Set.mem_iInter.mp (hVB hz) i
  let φ (i : Fin r) := affineMapAlgHom Q.hom S.structureMap (pr i) (hpr i) U V' (hVU i)
  obtain ⟨a,ha⟩ := affineComplexPoint_factor Q.hom V' (Pi.lift pp) hxV
  have hap (i : Fin r) : a.comp (φ i) = p i := by
    apply affineComplexPoint_image_injective S.structureMap U
    have H := affineMapAlgHom_point Q.hom S.structureMap (pr i) (hpr i) U V' (hVU i) a
    rw [ha] at H
    have Hp : (Pi.lift pp).left ≫ pr i = (pp i).left :=
      congrArg Over.Hom.left (Pi.lift_π pp i)
    exact congrArg (fun k : complexBase ⟶ S.scheme => k (fieldPoint ℂ)) (H.trans Hp)
  have hop := isOpen_multipoint_jet_separation (σ := Fin 2)
    (fun _ : Fin r => Γ(S.scheme,U.1)) φ (fun _ => ℓ) m hm
  obtain ⟨D,hD,hDeq⟩ := isOpen_induced_iff.mp hop
  have haD : kernelPoint ℂ Γ(Q.left,V) a ∈ D := by
    change a ∈ (kernelPoint ℂ Γ(Q.left,V)) ⁻¹' D
    rw [hDeq]
    simpa only [Set.mem_ofPred_eq,hap] using hp
  let W : Q.left.Opens := ⟨hV.fromSpec '' D,hV.fromSpec.isOpenEmbedding.isOpenMap D hD⟩
  refine ⟨W,?_,?_⟩
  · refine ⟨kernelPoint ℂ Γ(Q.left,V) a,haD,?_⟩
    exact congrArg (fun k : Over.mk (𝟙 complexBase) ⟶ Over.mk Q.hom =>
      k.left (fieldPoint ℂ)) ha
  · intro q hqW
    obtain ⟨z,hzD,hzq⟩ := hqW
    have hqV : tupleImage S r q ∈ V := by
      rw [← hzq]
      change hV.fromSpec z ∈ (V : Set Q.left)
      rw [← hV.range_fromSpec]
      exact Set.mem_range_self z
    obtain ⟨b,hb⟩ := affineComplexPoint_factor Q.hom V' (Pi.lift q) hqV
    have hbz : kernelPoint ℂ Γ(Q.left,V) b = z := by
      apply hV.fromSpec.isOpenEmbedding.injective
      exact (congrArg (fun k : Over.mk (𝟙 complexBase) ⟶ Over.mk Q.hom =>
        k.left (fieldPoint ℂ)) hb).trans hzq.symm
    have hbD : b ∈ (kernelPoint ℂ Γ(Q.left,V)) ⁻¹' D := by
      change kernelPoint ℂ Γ(Q.left,V) b ∈ D
      rw [hbz]; exact hzD
    rw [hDeq] at hbD
    refine ⟨fun i => b.comp (φ i),?_,hbD⟩
    intro i
    apply Over.OverMorphism.ext
    have H := affineMapAlgHom_point Q.hom S.structureMap (pr i) (hpr i) U V' (hVU i) b
    rw [hb] at H
    exact H.trans (congrArg Over.Hom.left (Pi.lift_π q i))
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 390: OAI.AlgebraicGeometry.Seshadri.Interpolation.VeryGeneralInterpolation
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
theorem Surface.eventual_very_general_interpolation (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ U : S.scheme.affineOpens, ∃ eL : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
        ∃ Z : ℕ → Set (Configuration S r),
          (∀ n, IsClosed (Z n) ∧ Z n ≠ Set.univ) ∧
          (∃ p : Configuration S r, ∀ n, p ∉ Z n) ∧
          ∀ p : Configuration S r, (∀ n, p ∉ Z n) →
            ∀ k m : ℕ, 0 < k → 0 < m →
            (k:ℝ)*Real.sqrt ((selfIntersection S L:ℝ)/r) < (m:ℝ) →
            ∃ ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
                Fin r → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
              (∀ i, affineComplexPoint S.structureMap U (ρ i) = p.val i) ∧
              ∀ s : O S.scheme ⟶ (L.pow k).sheaf,
                (∀ i, affineCoefficient U (localPowerFrame U.1 eL k) s ∈
                  (RingHom.ker (ρ i))^m) → s = 0 := by
  classical
  obtain ⟨U,eL,t,het,r₀,hr₀,htest⟩ := S.eventual_etale_affine_section_test L hL
  let := (openScalars S.structureMap U.1).toAlgebra
  refine ⟨U,eL,r₀,hr₀,?_⟩
  intro r hr
  let Good (a : ℕ × ℕ) : Prop := 0 < a.1 ∧ 0 < a.2 ∧
    (a.1:ℝ)*Real.sqrt ((selfIntersection S L:ℝ)/r) < (a.2:ℝ)
  let Test (a : ℕ × ℕ) (p : Configuration S r) : Prop :=
    ∃ ρ : Fin r → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
      (∀ i, affineComplexPoint S.structureMap U (ρ i) = p.val i) ∧
      ∀ s : O S.scheme ⟶ (L.pow a.1).sheaf,
        (∀ i, affineCoefficient U (localPowerFrame U.1 eL a.1) s ∈
          (RingHom.ker (ρ i))^a.2) → s = 0
  have hW (a : ℕ × ℕ) (ha : Good a) :
      ∃ W : (surfacePower S r).left.Opens,
        (∃ p : Configuration S r, tupleImage S r p.val ∈ W) ∧
        ∀ p : Configuration S r, tupleImage S r p.val ∈ W → Test a p := by
    obtain ⟨ρ,hρ,hsep⟩ := htest r hr a.1 a.2 ha.1 ha.2.1 ha.2.2
    let ℓ := affineCoefficientLinear S.structureMap U (localPowerFrame U.1 eL a.1)
    obtain ⟨W,hρW,hW⟩ := @exists_open_jet_configuration S r U t het _ _
      (complexSectionModule S.structureMap (L.pow a.1).sheaf)
      (S.sections_finite L hL (L.pow a.1)) ℓ a.2 ha.2.1 ρ hsep
    let p : Configuration S r := ⟨fun i => affineComplexPoint S.structureMap U (ρ i), by
      intro i j hij
      apply hρ
      exact affineComplexPoint_image_injective S.structureMap U hij⟩
    exact ⟨W,⟨p,hρW⟩,fun q hq => hW q.val hq⟩
  choose W hmem hTest using hW
  let V (a : ℕ × ℕ) : (surfacePower S r).left.Opens :=
    if h : Good a then W a h else ⊤
  let Z : ℕ → Set (Configuration S r) := fun n =>
    {p | tupleImage S r p.val ∉ V (Nat.unpair n)}
  have hZ (n : ℕ) : IsClosed (Z n) ∧ Z n ≠ Set.univ := by
    constructor
    · have hc : Continuous (fun p : Configuration S r => tupleImage S r p.val) := by
        change @Continuous _ _ (TopologicalSpace.induced Subtype.val
          (TopologicalSpace.induced (tupleImage S r) inferInstance)) _ _
        rw [induced_compose]
        exact continuous_induced_dom
      exact ((V (Nat.unpair n)).isOpen.preimage hc).isClosed_compl
    · intro heq
      by_cases h : Good (Nat.unpair n)
      · obtain ⟨p,hp⟩ := hmem _ h
        have hpZ : p ∈ Z n := heq ▸ Set.mem_univ p
        exact hpZ (by simpa [V,h] using hp)
      · have : IsIntegral (Over.mk S.structureMap).left := S.integral
        have : SmoothOfRelativeDimension 2 (Over.mk S.structureMap).hom := S.smooth
        obtain ⟨q,hq⟩ := exists_distinct_rational_tuple (Over.mk S.structureMap) 2
          (by norm_num) r
        let p : Configuration S r := ⟨q,hq⟩
        have hpZ : p ∈ Z n := heq ▸ Set.mem_univ p
        exact hpZ (by simp [V,h])
  refine ⟨Z,hZ, surface_configuration_outside_countable_closed S r Z
    (fun n => (hZ n).1) (fun n => (hZ n).2),?_⟩
  intro p hp k m hk hm hkm
  have hab : Good (k,m) := ⟨hk,hm,hkm⟩
  have hpV : tupleImage S r p.val ∈ V (k,m) := by
    have HH := hp (Nat.pair k m)
    simpa only [Z,Nat.unpair_pair,Set.mem_ofPred_eq,not_not] using HH
  exact hTest (k,m) hab p (by simpa [V,hab] using hpV)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 391: OAI.AlgebraicGeometry.Seshadri.Jets.EffectiveJetFrames
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
theorem Surface.eventually_effective_with_arbitrary_jet_frames (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme)
    (hm : 0 ≤ mixedEuler S L M) {r : ℕ} (m : Fin r → ℕ)
    (hq : (∑ i, (m i)^2 : ℕ) < selfIntersection S M)
    (U : Fin r → S.scheme.affineOpens)
    (t : ∀ i, Fin 2 → Γ(S.scheme,(U i).1))
    (het : ∀ i, (MvPolynomial.eval₂Hom (openScalars S.structureMap (U i).1) (t i)).Etale)
    (ρ : ∀ i, letI := (openScalars S.structureMap (U i).1).toAlgebra;
      Γ(S.scheme,(U i).1) →ₐ[ℂ] ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ e : ∀ i, (M.pow n).sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme,
      ∃ s : O S.scheme ⟶ (M.pow n).sheaf, s ≠ 0 ∧
        ∀ i, affineCoefficient (U i) (e i) s ∈
          (RingHom.ker (ρ i))^(n*m i) := by
  classical
  let W : ℕ := ∑ i, (m i)^2
  let T : ℕ := ∑ i, m i
  obtain ⟨B,C,hB⟩ := S.power_H2_linear_bound L hL M hm
  obtain ⟨N,hN,hpos⟩ := quadratic_lower_eventually_pos (selfIntersection S M-W)
    (eulerCharacteristic S.structureMap 2 M.sheaf -
      eulerCharacteristic S.structureMap 2 (O S.scheme) - C - (W+T))
    (eulerCharacteristic S.structureMap 2 (O S.scheme)) (by omega) B
  refine ⟨N,hN,fun n hn e => ?_⟩
  apply S.exists_section_with_point_orders L hL (M.pow n) U
    e t het ρ (fun i => n*m i)
  have he := S.arbitrary_power_euler_quadratic L hL M n
  rw [surface_euler_expansion] at he
  have hb : (cohomologyDimension S.structureMap (M.pow n).sheaf 2 : ℤ) ≤
      B+(C:ℤ)*n := by exact_mod_cast hB n
  have hi : (0 : ℤ) ≤ cohomologyDimension S.structureMap (M.pow n).sheaf 1 := Nat.cast_nonneg _
  have hsum : (∑ i, (n*m i)*(n*m i+1)) = n*n*W+n*T := by
    dsimp only [W,T]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro index _
    ring
  rw [hsum]
  have hp := hpos n hn
  have hnon : 0 ≤ (n : ℤ)*(W+T) := by positivity
  have HH : (n : ℤ)*n*W+n*T <
      2*(cohomologyDimension S.structureMap (M.pow n).sheaf 0 : ℤ) := by
    nlinarith only [he,hb,hi,hp,hnon]
  exact_mod_cast HH
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 392: OAI.AlgebraicGeometry.Seshadri.Interpolation.AllCurveLowerBound
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
theorem curve_lower_of_homogeneous_section_test (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) {r : ℕ} (hr : 0 < r)
    (p : Configuration S r) (U : S.scheme.affineOpens)
    (eL : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (htest : ∀ k m : ℕ, 0 < k → 0 < m →
      (k:ℝ)*Real.sqrt ((selfIntersection S L:ℝ)/r) < (m:ℝ) →
      ∃ ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
          Fin r → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
        (∀ i, affineComplexPoint S.structureMap U (ρ i) = p.val i) ∧
        ∀ s : O S.scheme ⟶ (L.pow k).sheaf,
          (∀ i, affineCoefficient U (localPowerFrame U.1 eL k) s ∈
            (RingHom.ker (ρ i))^m) → s = 0)
    (C : IntegralCurve S) :
    Real.sqrt ((selfIntersection S L:ℝ)/r) * (totalMultiplicity S r C p:ℝ) ≤
      (curveDegree S L C:ℝ) := by
  classical
  by_contra hc
  have hneg : (curveDegree S L C:ℝ)-Real.sqrt ((selfIntersection S L:ℝ)/r)*
      (∑ i, curveMultiplicity S C (p.val i):ℕ) < 0 := by
    change ¬ _ ≤ _ at hc
    change _ - _ * (totalMultiplicity S r C p:ℝ) < 0
    linarith
  obtain ⟨J,ι,hJ⟩ := C.invertible_ideal S
  have hmono : Mono (C := S.scheme.Modules) (X := J.sheaf)
      (Y := structureSheaf S.scheme) ι := hJ.1
  let μ : Fin r → ℕ := fun i => curveMultiplicity S C (p.val i)
  obtain ⟨a,b,m,ha,hb,hm,ham,hbm,hmix,hquad⟩ :=
    NefNumerics.exists_integral_unequal_perturbation μ (selfIntersection S L)
      (curveDegree S L C) (selfIntersection S J) (S.selfIntersection_pos L hL)
        hr (C.ample_degree_positive S L hL) hneg
  let M := (L.pow a).tensor (J.pow b)
  have hj := C.ideal_mixed_degree S L hL J ι hJ L
  have hMM : 0 ≤ mixedEuler S L M := by
    dsimp [M]
    rw [mixedEuler_twist_pow S L hL,hj]
    linarith
  have hMQ : (∑ i, (m-b*μ i)^2:ℕ) < selfIntersection S M := by
    dsimp [M]
    rw [S.selfIntersection_twist_pow L hL,hj]
    nlinarith only [hquad]
  obtain ⟨ρ,hρ,-⟩ := htest a m ha hm ham
  have hpU (i : Fin r) : (p.val i).image ∈ U.1 := by
    rw [← hρ i]
    have H := Set.mem_range_self (f := U.2.fromSpec)
      (⟨RingHom.ker (ρ i),RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(S.scheme,U.1))
    rw [U.2.range_fromSpec] at H
    exact H
  choose V hpV hVU eJ t het using fun i => S.etale_line_frame_inside J U.1
    (p.val i).image (hpU i)
  choose σ hσ using fun i => affineComplexPoint_factor S.structureMap (V i) (p.val i) (hpV i)
  obtain ⟨N,hN,hEff⟩ := S.eventually_effective_with_arbitrary_jet_frames L hL M hMM
    (fun i => m-b*μ i) hMQ V t het σ
  let f (i : Fin r) : (L.pow (a*N)).sheaf.restrict (V i).1.ι ≅ O (V i).1.toScheme :=
    frameOnSmaller (localPowerFrame U.1 eL (a*N)) (V i).1 (hVU i)
  let e (i : Fin r) : (M.pow N).sheaf.restrict (V i).1.ι ≅ O (V i).1.toScheme :=
    twistedIdealPowerFrame L J a b N (V i).1 (eJ i) (f i)
  obtain ⟨s,hs,horders⟩ := hEff N le_rfl e
  let g := twistedIdealPowerInclusion L J ι a b N
  have : Mono g := @twistedIdealPowerInclusion_mono S.scheme L J ι hmono a b N
  have hnonzero : s ≫ g ≠ 0 := by
    intro hh
    apply hs
    apply (cancel_mono g).mp
    simpa using hh
  have hjet (i : Fin r) : affineCoefficient (V i) (f i) (s ≫ g) ∈
      (RingHom.ker (σ i))^(N*m) := by
    have hideal := C.affine_ideal_le_multiplicity S (V i) (σ i)
    rw [hσ i] at hideal
    have hmap : Ideal.span {affineMapCoefficient (V i) (e i) (f i) g} ≤
        (RingHom.ker (σ i))^(b*N*μ i) := by
      refine (twistedIdealPowerInclusion_ideal L J ι a b N (V i) (eJ i) (f i)).le.trans ?_
      refine (congrArg (fun ideal : Ideal Γ(S.scheme, (V i).1) => ideal^(b*N))
        (InvertibleLocal.presented_frame_equation C.embedding.ker J ι hJ
          (V i) (eJ i))).symm.le.trans ?_
      have HH := pow_le_pow_left' hideal (b*N)
      rw [← pow_mul] at HH
      have heq : curveMultiplicity S C (p.val i)*(b*N) = b*N*μ i := by dsimp [μ]; ring
      rw [heq] at HH
      exact HH
    have H := affineCoefficient_map_order (V i) (e i) (f i) s g
      (RingHom.ker (σ i)) (N*(m-b*μ i)) (b*N*μ i) (horders i) hmap
    have heq : N*(m-b*μ i)+b*N*μ i = N*m := by
      rw [show b*N*μ i = N*(b*μ i) by ring,← Nat.mul_add,Nat.sub_add_cancel (hbm i)]
    rwa [heq] at H
  have hkm : ((a*N:ℕ):ℝ)*Real.sqrt ((selfIntersection S L:ℝ)/r) < ((N*m:ℕ):ℝ) := by
    have H := mul_lt_mul_of_pos_left ham (show (0:ℝ) < N by exact_mod_cast hN)
    push_cast
    nlinarith only [H]
  obtain ⟨ρ',hρ',hsep⟩ := htest (a*N) (N*m) (Nat.mul_pos ha hN)
    (Nat.mul_pos hN hm) hkm
  apply hnonzero
  apply hsep
  intro i
  exact (affineCoefficient_order_restrict_iff S.structureMap U (V i) (hVU i)
    (localPowerFrame U.1 eL (a*N)) (f i) (ρ' i) (σ i)
      ((hρ' i).trans (hσ i).symm) (s ≫ g) (N*m)).mpr (hjet i)
theorem Surface.eventual_very_general_curve_lower (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∃ Z : ℕ → Set (Configuration S r),
        (∀ n, IsClosed (Z n) ∧ Z n ≠ Set.univ) ∧
        (∃ p : Configuration S r, ∀ n, p ∉ Z n) ∧
        ∀ p : Configuration S r, (∀ n, p ∉ Z n) → ∀ C : IntegralCurve S,
          Real.sqrt ((selfIntersection S L:ℝ)/r)*(totalMultiplicity S r C p:ℝ) ≤
            (curveDegree S L C:ℝ) := by
  obtain ⟨U,eL,r₀,hr₀,h⟩ := S.eventual_very_general_interpolation L hL
  refine ⟨r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨Z,hZ,hne,ht⟩ := h r hr
  exact ⟨Z,hZ,hne,fun p hp C => curve_lower_of_homogeneous_section_test S L hL
    (hr₀.trans_le hr) p U eL (ht p hp) C⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 393: OAI.AlgebraicGeometry.Seshadri.Interpolation.SeshadriUpperNumerics
section
namespace MaximalSeshadri.NefNumerics
noncomputable section
lemma exists_homogeneous_surplus (H : ℤ) (r : ℕ) (a : ℝ)
    (hH : 0 < H) (hr : 0 < r) (ha : Real.sqrt ((H:ℝ)/r) < a) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
      (r*m^2:ℕ) < (k:ℤ)^2*H ∧ (k:ℝ)*H < a*r*m := by
  let w := Real.sqrt ((H:ℝ)/r)
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hrr : 0 < (r:ℝ) := by exact_mod_cast hr
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hHr hrr)
  have ha0 : 0 < a := hw.trans ha
  have har : 0 < a*r := mul_pos ha0 hrr
  have heq : (H:ℝ) = r*w^2 := by
    dsimp [w]
    rw [Real.sq_sqrt (div_nonneg hHr.le hrr.le)]
    field_simp
  have hlt : (H:ℝ)/(a*r) < w := by
    rw [div_lt_iff₀ har,heq]
    have hh := mul_lt_mul_of_pos_left ha (mul_pos hrr hw)
    nlinarith only [hh]
  obtain ⟨s,hs,hsw⟩ := exists_rat_btwn hlt
  have hs0 : 0 < (s:ℝ) := (div_pos hHr har).trans hs
  have hsQ : 0 < s := by exact_mod_cast hs0
  let k := s.den
  let m := s.num.toNat
  have hk : 0 < k := s.den_pos
  have hm : 0 < m := by have hh := Rat.num_pos.mpr hsQ; dsimp [m]; omega
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have em : (m:ℝ) = (k:ℝ)*(s:ℝ) := by
    dsimp [k,m]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_pos.mpr hsQ).le,Rat.cast_def]
    have hd : (s.den:ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    field_simp
  refine ⟨k,m,hk,hm,?_,?_⟩
  · have hsq : (s:ℝ)^2 < w^2 := by nlinarith only [hs0,hw,hsw]
    have hmul := mul_lt_mul_of_pos_left hsq hrr
    have hh := mul_lt_mul_of_pos_left hmul (sq_pos_of_pos hkR)
    have hh' : (r:ℝ)*(m:ℝ)^2 < (k:ℝ)^2*H := by
      rw [em,heq]
      nlinarith only [hh]
    exact_mod_cast hh'
  · have hh := (div_lt_iff₀ har).mp hs
    have hmul := mul_lt_mul_of_pos_left hh hkR
    rw [em]
    nlinarith only [hmul]
end
end MaximalSeshadri.NefNumerics
end
end
section -- MOD 394: OAI.AlgebraicGeometry.Seshadri.Jets.EffectiveJets
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
theorem Surface.eventually_effective_with_jets (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) (M : LineBundle S.scheme)
    (hm : 0 ≤ mixedEuler S L M) {r : ℕ} (m : Fin r → ℕ)
    (hq : (∑ i, (m i)^2 : ℕ) < selfIntersection S M)
    (U : Fin r → S.scheme.affineOpens)
    (e : ∀ i, M.sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme)
    (t : ∀ i, Fin 2 → Γ(S.scheme,(U i).1))
    (het : ∀ i, (MvPolynomial.eval₂Hom (openScalars S.structureMap (U i).1) (t i)).Etale)
    (ρ : ∀ i, letI := (openScalars S.structureMap (U i).1).toAlgebra;
      Γ(S.scheme,(U i).1) →ₐ[ℂ] ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ s : O S.scheme ⟶ (M.pow n).sheaf, s ≠ 0 ∧
        ∀ i, affineCoefficient (U i) (localPowerFrame (U i).1 (e i) n) s ∈
          (RingHom.ker (ρ i))^(n*m i) := by
  classical
  let W : ℕ := ∑ i, (m i)^2
  let T : ℕ := ∑ i, m i
  obtain ⟨B,C,hB⟩ := S.power_H2_linear_bound L hL M hm
  obtain ⟨N,hN,hpos⟩ := quadratic_lower_eventually_pos (selfIntersection S M-W)
    (eulerCharacteristic S.structureMap 2 M.sheaf -
      eulerCharacteristic S.structureMap 2 (O S.scheme) - C - (W+T))
    (eulerCharacteristic S.structureMap 2 (O S.scheme)) (by omega) B
  refine ⟨N,hN,fun n hn => ?_⟩
  refine S.exists_section_with_point_orders L hL (M.pow n) U
    (fun i => localPowerFrame (U i).1 (e i) n) t het ρ (fun i => n*m i) ?_
  have he := S.arbitrary_power_euler_quadratic L hL M n
  rw [surface_euler_expansion] at he
  have hb : (cohomologyDimension S.structureMap (M.pow n).sheaf 2 : ℤ) ≤
      B+(C:ℤ)*n := by exact_mod_cast hB n
  have hi : (0 : ℤ) ≤ cohomologyDimension S.structureMap (M.pow n).sheaf 1 := Nat.cast_nonneg _
  have hsum : (∑ i, (n*m i)*(n*m i+1)) = n*n*W+n*T := by
    dsimp only [W,T]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro index _
    ring
  rw [hsum]
  have hp := hpos n hn
  have hnon : 0 ≤ (n : ℤ)*(W+T) := by positivity
  have HH : (n : ℤ)*n*W+n*T <
      2*(cohomologyDimension S.structureMap (M.pow n).sheaf 0 : ℤ) := by
    nlinarith only [he,hb,hi,hp,hnon]
  exact_mod_cast HH
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 395: OAI.AlgebraicGeometry.Seshadri.Interpolation.SeshadriUpper
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
theorem Surface.exists_curve_ratio_lt (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} (hr : 0 < r) (p : Configuration S r) (a : ℝ)
    (ha : Real.sqrt ((selfIntersection S L:ℝ)/r) < a) :
    ∃ C : IntegralCurve S, 0 < totalMultiplicity S r C p ∧
      (curveDegree S L C:ℝ)/(totalMultiplicity S r C p:ℝ) < a := by
  classical
  by_contra hno
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans ha.le
  have hC (C : IntegralCurve S) : a*(totalMultiplicity S r C p:ℝ) ≤ (curveDegree S L C:ℝ) := by
    by_cases hμ : 0 < totalMultiplicity S r C p
    · have hh : a ≤ (curveDegree S L C:ℝ)/(totalMultiplicity S r C p:ℝ) :=
        le_of_not_gt fun hh => hno ⟨C,hμ,hh⟩
      exact (le_div_iff₀ (show (0:ℝ) < totalMultiplicity S r C p by exact_mod_cast hμ)).mp hh
    · have hz : totalMultiplicity S r C p = 0 := by omega
      rw [hz,Nat.cast_zero,mul_zero]
      exact_mod_cast (C.ample_degree_positive S L hL).le
  obtain ⟨k,m,hk,hm,hquad,hlinear⟩ := NefNumerics.exists_homogeneous_surplus
    (selfIntersection S L) r a (S.selfIntersection_pos L hL) hr ha
  have hmix : 0 ≤ mixedEuler S L (L.pow k) := by
    rw [mixedEuler_pow_right S L hL,mixedEuler_self]
    exact mul_nonneg (Nat.cast_nonneg _) (S.selfIntersection_pos L hL).le
  have hsq : (∑ _i : Fin r, m^2:ℕ) < selfIntersection S (L.pow k) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      S.selfIntersection_pow L hL] using hquad
  choose U hp hU e t het using fun i : Fin r => S.etale_line_frame_inside (L.pow k) ⊤
    (p.val i).image (by trivial)
  choose ρ hρ using fun i => affineComplexPoint_factor S.structureMap (U i) (p.val i) (hp i)
  obtain ⟨N,hN,hEff⟩ := S.eventually_effective_with_jets L hL (L.pow k) hmix
    (fun _ : Fin r => m) hsq U e t het ρ
  obtain ⟨s,hs,horders⟩ := hEff N le_rfl
  have hb := section_bound_of_curve_bound S L hL p a ha0 hC ((L.pow k).pow N) s hs U
    (fun i => localPowerFrame (U i).1 (e i) N) ρ hρ (fun _ : Fin r => N*m) horders
  rw [mixedEuler_pow_right S L hL,mixedEuler_pow_right S L hL,mixedEuler_self] at hb
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.cast_mul,Int.cast_mul,Int.cast_natCast] at hb
  have hh := mul_lt_mul_of_pos_left hlinear (show (0:ℝ) < N by exact_mod_cast hN)
  nlinarith only [hb,hh]
lemma Surface.seshadri_ratios_nonempty (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} (hr : 0 < r) (p : Configuration S r) :
    {a : ℝ | ∃ C : IntegralCurve S, 0 < totalMultiplicity S r C p ∧
      a = (curveDegree S L C:ℝ)/(totalMultiplicity S r C p:ℝ)}.Nonempty := by
  obtain ⟨C,hC,-⟩ := S.exists_curve_ratio_lt L hL hr p
    (Real.sqrt ((selfIntersection S L:ℝ)/r)+1) (by linarith)
  exact ⟨_,C,hC,rfl⟩
lemma Surface.seshadri_ratios_bddBelow (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} (p : Configuration S r) :
    BddBelow {a : ℝ | ∃ C : IntegralCurve S, 0 < totalMultiplicity S r C p ∧
      a = (curveDegree S L C:ℝ)/(totalMultiplicity S r C p:ℝ)} := by
  refine ⟨0,?_⟩
  rintro a ⟨C,hC,rfl⟩
  exact div_nonneg (by exact_mod_cast (C.ample_degree_positive S L hL).le) (Nat.cast_nonneg _)
theorem Surface.seshadri_le_sqrt (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} (hr : 0 < r) (p : Configuration S r) :
    seshadriConstant S L r p ≤ Real.sqrt ((selfIntersection S L:ℝ)/r) := by
  apply le_of_forall_gt
  intro a ha
  obtain ⟨C,hC,hlt⟩ := S.exists_curve_ratio_lt L hL hr p a ha
  exact (csInf_le (S.seshadri_ratios_bddBelow L hL p) ⟨C,hC,rfl⟩).trans_lt hlt
lemma Surface.seshadri_eq_of_curve_lower (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) {r : ℕ} (hr : 0 < r) (p : Configuration S r)
    (hC : ∀ C : IntegralCurve S,
      Real.sqrt ((selfIntersection S L:ℝ)/r)*(totalMultiplicity S r C p:ℝ) ≤
        (curveDegree S L C:ℝ)) :
    seshadriConstant S L r p = Real.sqrt ((selfIntersection S L:ℝ)/r) := by
  apply le_antisymm (S.seshadri_le_sqrt L hL hr p)
  apply le_csInf (S.seshadri_ratios_nonempty L hL hr p)
  rintro a ⟨C,hμ,rfl⟩
  exact (le_div_iff₀ (show (0:ℝ)<totalMultiplicity S r C p by exact_mod_cast hμ)).mpr (hC C)
theorem Surface.eventual_seshadri_equality (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) : EventualSeshadriEquality S L := by
  obtain ⟨r₀,hr₀,h⟩ := S.eventual_very_general_curve_lower L hL
  refine ⟨r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨Z,hZ,hne,hC⟩ := h r hr
  exact ⟨Z,hZ,hne,fun p hp => S.seshadri_eq_of_curve_lower L hL (hr₀.trans_le hr) p (hC p hp)⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 396: OAI.AlgebraicGeometry.Seshadri.Nodal.FramedNodalDivisor
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
open MaximalSeshadri.AnalyticCoordinates
open scoped Topology
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_integral_nodal_section_framed (S : Surface)
    (L : LineBundle S.scheme) (hL : LineBundle.IsAmple S.scheme L) :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf d),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ y : S.scheme, ∃ U : S.scheme.affineOpens, ∃ hyU : y ∈ U.1,
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
       ∃ _ : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        let k := S.structureMap.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        let _ : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
        ∃ v : QuarticIndex (Fin N) → ℂ,
          (∀ x : S.scheme, x ∉ centeredOpen s ↔ x = y) ∧
          IsIntegral (doublePointQuarticIdeal k s hs v).subscheme ∧
          topologicalKrullDim (doublePointQuarticIdeal k s hs v).subscheme = 1 ∧
          InvertiblePullbackIdeal (doublePointQuarticIdeal k s hs v) (𝟙 S.scheme) ∧
          y ∈ (doublePointQuarticIdeal k s hs v).support ∧
          sectionCombination k (doublePointQuartics s) v ≠ 0 ∧
          Smooth (((doublePointQuarticIdeal k s hs v).comap (centeredOpen s).ι).subschemeι ≫
            (centeredOpen s).ι ≫ S.structureMap) ∧
          let f := U.1.topIso.hom (coefficient
            (sectionFrameOn (powerSection (s none) 4) U.1
              (hU.trans (sectionOpen_le_powerSection (s none) 4)))
            (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s) v)))
          ∃ q : (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
            ringKrullDim Γ(S.scheme,U.1) ≤ 2 ∧ (Ideal.span {f}).IsPrime ∧
            f ≠ 0 ∧ q 0 f = 0 ∧
            RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal ∧
            ∃ hq : (∀ a, AnalyticAt ℂ (fun z => q z a) 0),
            ∃ u : (ℂ × ℂ) → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
              (∀ᶠ z in 𝓝 0, q z f = u z*z.1*z.2) ∧
              (∃ i : Fin 2 → Fin N, ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
                HasFDerivAt (fun z =>
                  (q z (-affineSectionRatios s U hU (some (i 1))),
                   q z (-affineSectionRatios s U hU (some (i 0)))))
                  (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
              (∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
                (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                (analyticTaylor q hq).toRingHom) =
                  (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal^n ∧
                Function.Surjective ((Ideal.Quotient.mk
                  (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                  (analyticTaylor q hq).toRingHom)) ∧
              Function.Injective (analyticTaylor q hq) ∧
              ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn q V := by
  obtain ⟨d, hd, N, n, s, hs, e, y, hy, hc, hall⟩ := S.ample_quartic_integral L hL
  change Option (Fin N) → (O S.scheme ⟶ modulePow S.scheme L.sheaf d) at s
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let := hc
  have hbase : sectionsMorphism k s hs ≫ projectiveToSpec = S.structureMap := by
    change _ ≫ projectiveBase = _
    exact (sectionsMorphism_over _ s hs).trans (toSpec_scalarMap S.structureMap)
  obtain ⟨W,hyW,⟨eW⟩⟩ := L.locallyRankOne y
  obtain ⟨U, hyU, hUW, hU, i, ρ, τ, hρ, hτ, haug, hi, het, hk⟩ :=
    exists_centered_rational_jet_in_open S.structureMap k s hs hbase y ((hy y).mpr rfl) W hyW
  let : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
  let a := affineSectionRatios s U hU
  let P := discriminantPolynomial a τ
  have hP : P ≠ 0 := discriminantPolynomial_ne_zero a
    (affineSectionRatios_none s U hU) τ (i 0) (i 1) (hi 0) (hi 1)
  let Q := rename e.symm P
  have hQ : Q ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.renameEquiv ℂ e.symm).injective (by simpa using h))
  obtain ⟨v, hv, hint, hsm⟩ := hall Q hQ
  let f := quarticCombination a (v ∘ e.symm)
  have hf : f ∈ (RingHom.ker ρ)^2 := quarticCombination_mem_square a ρ hρ _
  have hdisc : discriminant (τ f) ≠ 0 := by
    rw [← discriminantPolynomial_eval]
    exact fun hz => hv (by simpa only [Q, P, aeval_rename] using hz)
  let : Algebra (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) :=
    (eval₂Hom (openScalars S.structureMap U.1) (fun j => -a (some (i j)))).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      exact (eval₂Hom_C (openScalars S.structureMap U.1) _ c).symm)
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) := het
  have hρx (j : Fin 2) : ρ (algebraMap (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) (X j)) = 0 := by
    change ρ ((eval₂Hom _ _) (X j)) = 0
    rw [eval₂Hom_X', map_neg, hρ, neg_zero]
  have hτx (j : Fin 2) : τ (algebraMap (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) (X j)) =
      Ideal.Quotient.mk _ (X j) := by
    change τ ((eval₂Hom _ _) (X j)) = _
    rw [eval₂Hom_X', map_neg, hi, neg_neg]
  obtain ⟨q,hq₀,hq,u,hu,hu₀,heq,⟨E,hE⟩,V,hV,hV₀,hinj⟩ :=
    etale_ordinary_node_realization ρ hρx τ hτ.ge hτx f hf hdisc
  have hjets := analyticTaylor_exactJets q hq E hE
  let : Nonempty U.1 := ⟨⟨y,hyU⟩⟩
  let : IsNoetherianRing Γ(S.scheme, U.1) := IsLocallyNoetherian.component_noetherian U
  have hinjective : Function.Injective (analyticTaylor q hq) :=
    exactJets_injective (q 0) (analyticTaylor q hq) (fun n => (hjets n).1)
  have hfn : f ≠ 0 := by
    intro he
    apply hdisc
    simp [he, discriminant]
  have hf0 : q 0 f = 0 := by
    rw [hq₀]
    exact (Ideal.pow_le_self (by decide : 2 ≠ 0) hf)
  have hsne : sectionCombination k (doublePointQuartics s) (v ∘ e.symm) ≠ 0 := by
    intro hz
    apply hfn
    dsimp only [f, a]
    rw [← quarticCombination_coefficient S.structureMap k s U hU hk,
      hz, restrictSection_zero, coefficient_zero, map_zero]
  have hquartic : sectionCombination k (augmentedQuartics s)
      (fun index => index.elim 0 (v ∘ e.symm)) =
      sectionCombination k (doublePointQuartics s) (v ∘ e.symm) :=
    sectionCombination_extend_zero k (augmentedQuartics s) (v ∘ e.symm)
  have haugne : sectionCombination k (augmentedQuartics s)
      (fun index => index.elim 0 (v ∘ e.symm)) ≠ 0 :=
    fun hzero => hsne (hquartic.symm.trans hzero)
  have hcart : InvertiblePullbackIdeal (doublePointQuarticIdeal k s hs (v ∘ e.symm))
      (𝟙 S.scheme) :=
    sectionIdeal_effective_cartier ((L.pow d).pow 4) k (augmentedQuartics s)
      (augmentedQuartics_cover s hs) (fun index => index.elim 0 (v ∘ e.symm)) haugne
  have hframeIdeal : (doublePointQuarticIdeal k s hs (v ∘ e.symm)).ideal U =
      Ideal.span {U.1.topIso.hom (coefficient
        (sectionFrameOn (powerSection (s none) 4) U.1
          (hU.trans (sectionOpen_le_powerSection (s none) 4)))
        (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s)
          (v ∘ e.symm))))} := by
    have hframe := sectionIdeal_on_any_frame k (augmentedQuartics s)
      (augmentedQuartics_cover s hs) (fun index => index.elim 0 (v ∘ e.symm)) U
      (sectionFrameOn (powerSection (s none) 4) U.1
        (hU.trans (sectionOpen_le_powerSection (s none) 4)))
    rw [hquartic] at hframe
    exact hframe
  have hsupport : y ∈ (doublePointQuarticIdeal k s hs (v ∘ e.symm)).support := by
    apply idealSheaf_mem_support_of_prime _ U y hyU
    rw [hframeIdeal]
    rw [quarticCombination_coefficient S.structureMap k s U hU hk,
      ← centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ]
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hf
  let : IsIntegral (doublePointQuarticIdeal k s hs (v ∘ e.symm)).subscheme := hint
  have hprime := ideal_prime_of_integral_subscheme
    (doublePointQuarticIdeal k s hs (v ∘ e.symm)) U y hyU hsupport
  rw [hframeIdeal] at hprime
  have hdim : topologicalKrullDim
      (doublePointQuarticIdeal k s hs (v ∘ e.symm)).subscheme = 1 := by
    apply le_antisymm
    · let : IsClosedImmersion (show S.scheme ⟶
          Proj (PolyGrade ℂ (Fin (S.embeddingDimension + 1))) from S.embedding) :=
        S.closedImmersion
      exact sectionIdeal_dimension_le_one S.structureMap S.embedding S.overComplex
        ((L.pow d).pow 4) k (augmentedQuartics s) (augmentedQuartics_cover s hs)
        (fun index => index.elim 0 (v ∘ e.symm)) haugne
    · have hfp : (Ideal.span {f}).IsPrime := by
        dsimp only [f,a]
        rw [← quarticCombination_coefficient S.structureMap k s U hU hk]
        exact hprime
      let := hfp
      have hd := MaximalSeshadri.NodalLocal.nodal_principal_dimension_eq_one
        (MaximalSeshadri.EtaleDimension.etale_surface_dimension_le ℂ _)
        q hq (hjets 2).2 f hfn u hu hu₀ heq
      have H := subscheme_dimension_ge_affine_chart
        (doublePointQuarticIdeal k s hs (v ∘ e.symm)) U
      rw [hframeIdeal] at H
      have he := quarticCombination_coefficient S.structureMap k s U hU hk (v ∘ e.symm)
      change U.1.topIso.hom (coefficient _ (restrictSection U.1.ι
        (sectionCombination k (doublePointQuartics s) (v ∘ e.symm)))) = f at he
      rw [he] at H
      exact hd ▸ H
  refine ⟨d, hd, N, s, hs, y, U, hyU, hU, frameOnSmaller eW U.1 hUW, v ∘ e.symm, hy, hint, hdim, hcart, hsupport, hsne, hsm, q,
    MaximalSeshadri.EtaleDimension.etale_surface_dimension_le ℂ _, hprime, ?_, ?_, ?_,
    hq, u, hu, hu₀, ?_, ⟨i,E,?_⟩, ?_, hinjective, V,hV,hV₀,hinj⟩
  · dsimp only
    rwa [quarticCombination_coefficient S.structureMap k s U hU hk]
  · dsimp only
    rwa [quarticCombination_coefficient S.structureMap k s U hU hk]
  · rw [hq₀]
    exact centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ
  · dsimp only
    rw [quarticCombination_coefficient S.structureMap k s U hU hk]
    exact heq
  · simpa only [RingHom.algebraMap_toAlgebra, eval₂Hom_X'] using hE
  · intro n
    have hn := hjets n
    rw [hq₀, centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ] at hn
    exact hn
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 397: OAI.AlgebraicGeometry.Seshadri.Interpolation.SurfaceQuadrilateral
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
theorem Surface.exists_all_section_quadrilateral (S : Surface)
    (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : S.scheme, ∃ U : S.scheme.affineOpens, ∃ hyU : y ∈ U.1,
      ∃ _ : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
      ∃ q : (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
        RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal ∧
        ∃ hq : ∀ b, AnalyticAt ℂ (fun z => q z b) 0,
        (∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
          (analyticTaylor q hq).toRingHom) = (RingHom.ker (q 0))^n ∧
          Function.Surjective ((Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
          (analyticTaylor q hq).toRingHom)) ∧
        Function.Injective (analyticTaylor q hq) ∧
        (∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn q V) ∧
        ∀ (a : ℕ) (_ : 0 < a) (t : O S.scheme ⟶ (L.pow a).sheaf) (_ : t ≠ 0)
          (eA : (L.pow a).sheaf.restrict U.1.ι ≅ O U.1.toScheme)
          (w : ℝ) (_ : 0 < w) (p : Exponent),
          LexInitial (bivariateCoeff (bivariateTaylor q hq (affineCoefficient U eA t))) w p →
          ((p.1:ℝ),(p.2:ℝ)) ∈ nodeQuadrilateral
            ((a:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)*w/(1+w)))
            ((a:ℝ)*((d:ℝ)*(selfIntersection S L:ℝ)/(1+w))) ((a:ℝ)/d) := by
  obtain ⟨d,hd,N,s,hs,y,U,hyU,hU,eL,v,hy,hint,hdim,hcart,hsup,hsne,hsm,q,
    hR,hprime,hfn,hf0,hq0,hq,u,hu,hu0,hnode,hder,hjets,hinj,hV⟩ :=
    S.ample_integral_nodal_section_framed L hL
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
  have hjets' := hjets
  rw [← hq0] at hjets'
  refine ⟨d*4,by omega,y,U,hyU,eL,q,hq0,hq,hjets',hinj,hV,?_⟩
  have hc : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) =
      sectionCombination k (doublePointQuartics s) v := by
    rw [sectionCombination_extend_zero]
    rfl
  have hn : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) ≠ 0 := by rwa [hc]
  let eM := sectionFrameOn (powerSection (s none) 4) U.1
    (hU.trans (sectionOpen_le_powerSection (s none) 4))
  have H := @generated_nodal_all_section_quadrilateral S L hL ((L.pow d).pow 4) (d*4)
    (by omega) (linePowerMul L d 4) (Option (QuarticIndex (Fin N))) inferInstance k
    (augmentedQuartics s) (augmentedQuartics_cover s hs) (fun j => j.elim 0 v) hn hint
    hdim U y hyU hsup eL eM hR q hq hjets' u hu hu0
  have coefficient_eq := congrArg
    (affineCoefficient (M := ((L.pow d).pow 4).sheaf) U eM) hc
  refine H ?_ ?_
  · filter_upwards [hnode] with point hpoint
    exact (congrArg (q point) coefficient_eq).trans hpoint
  · exact (congrArg (q 0) coefficient_eq).trans hf0
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 398: OAI.AlgebraicGeometry.Seshadri.Intersection.CurveSectionDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.SectionOpens MaximalSeshadri.Frames
section Curve
variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
variable {σ : Type} [Fintype σ]
variable (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
include hd a ha
theorem projective_negative_degree_section_zero (L : LineBundle X)
    (hL : eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) < 0)
    (s : O X ⟶ L.sheaf) : s = 0 := by
  by_contra hs
  have he := projective_section_euler_difference p hd a ha L s hs
  let := Module.compHom Γ(CategoryTheory.Limits.cokernel s,⊤) (baseScalars p)
  have hn : (0 : ℤ) ≤ Module.finrank ℂ Γ(CategoryTheory.Limits.cokernel s,⊤) :=
    Nat.cast_nonneg _
  rw [he] at hL
  omega
theorem projective_degree_zero_section_isoOpen (L : LineBundle X)
    (hL : eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) = 0)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) : isoOpen s = ⊤ := by
  by_contra hz
  have hh := projective_section_positive_degree p hd a ha L s hs hz
  rw [hL] at hh
  exact (lt_irrefl _ hh)
theorem projective_negative_degree_power_section_zero (L : LineBundle X)
    (hL : eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) < 0)
    (n : ℕ) (hn : 0 < n) (s : O X ⟶ (L.pow n).sheaf) : s = 0 := by
  apply projective_negative_degree_section_zero p hd a ha (L.pow n) _ s
  rw [projective_curve_power_euler p hd a ha L n]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) hL
end Curve
theorem IntegralCurve.negative_degree_section_zero (S : Surface) (C : IntegralCurve S)
    (A L : LineBundle S.scheme) (hA : A.IsAmple) (hL : curveDegree S L C < 0)
    (s : O C.scheme ⟶ (L.pullback C.embedding).sheaf) : s = 0 := by
  obtain ⟨σ,hσ,B,a,ha,hc⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := hc
  exact projective_negative_degree_section_zero (C.embedding ≫ S.structureMap)
    C.dimension a ha (L.pullback C.embedding) hL s
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 399: OAI.AlgebraicGeometry.Seshadri.Cohomology.FiniteSupportCohomology
section
noncomputable section
section
namespace MaximalSeshadri.FiniteSupport
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
lemma discrete_restriction_surjective {X : TopCat.{0}} [DiscreteTopology X]
    (F : X.Sheaf AddCommGrpCat.{0}) {U V : Opens X} (i : V ⟶ U) :
    Function.Surjective (F.obj.map i.op) := by
  classical
  intro s
  let W : Opens X := ⟨(U : Set X) \ V, isOpen_discrete _⟩
  let D : Bool → Opens X := fun b => if b then V else W
  let e : ∀ b, D b ⟶ U := fun b => homOfLE (by
    cases b
    · exact fun x hx => hx.1
    · exact i.le)
  have hcover : U ≤ ⨆ b, D b := by
    intro x hx
    by_cases hV : x ∈ V
    · exact Opens.mem_iSup.mpr ⟨true,hV⟩
    · exact Opens.mem_iSup.mpr ⟨false,hx,hV⟩
  let t : ∀ b, F.obj.obj (op (D b)) := fun b => match b with
    | true => s
    | false => 0
  have hc : TopCat.Presheaf.IsCompatible F.obj D t := by
    intro b c
    cases b <;> cases c
    · rfl
    · have h : D false ⊓ D true = ⊥ := by
        ext x
        change ((x ∈ U ∧ x ∉ V) ∧ x ∈ V) ↔ False
        tauto
      let : Subsingleton (F.obj.obj (op (D false ⊓ D true))) :=
        AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty h).isZero
      exact Subsingleton.elim _ _
    · have h : D true ⊓ D false = ⊥ := by
        ext x
        change (x ∈ V ∧ x ∈ U ∧ x ∉ V) ↔ False
        tauto
      let : Subsingleton (F.obj.obj (op (D true ⊓ D false))) :=
        AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty h).isZero
      exact Subsingleton.elim _ _
    · rfl
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' D U e hcover t hc
  exact ⟨a,ha true⟩
lemma discrete_flasque {X : TopCat.{0}} [DiscreteTopology X]
    (F : X.Sheaf AddCommGrpCat.{0}) : F.IsFlasque where
  epi i := (AddCommGrpCat.epi_iff_surjective _).mpr
    (discrete_restriction_surjective F i.unop)
variable {X Y : Scheme.{0}}
lemma proper_finite_discrete (p : X ⟶ Spec (CommRingCat.of ℂ))
    [IsProper p] [Finite X] : DiscreteTopology X := by
  let : IsFinite p := Geometry.proper_finite_scheme_isFinite p
  have he : p ⁻¹' ({⟨⊥, Ideal.isPrime_bot⟩} : Set (Spec (CommRingCat.of ℂ))) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have h := p.isDiscrete_preimage_singleton (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  rw [he] at h
  exact isDiscrete_univ_iff.mp h
lemma pushforward_flasque (f : X ⟶ Y) [DiscreteTopology X] (M : X.Modules) :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf Y.ringCatSheaf).obj
      ((Scheme.Modules.pushforward f).obj M)) where
  epi i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact discrete_restriction_surjective
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
      ((Opens.map f.base).map i.unop)
theorem finite_pushforward_ext_zero (p : X ⟶ Spec (CommRingCat.of ℂ))
    [IsProper p] [Finite X] (f : X ⟶ Y) (M : X.Modules) (n : ℕ)
    (z : Geometry.cohomology ((Scheme.Modules.pushforward f).obj M) (n+1)) : z = 0 := by
  let : DiscreteTopology X := proper_finite_discrete p
  let := pushforward_flasque f M
  exact FlasqueCohomology.flasque_ext_zero Y.ringCatSheaf n _ z
def pushforwardUnitSections (f : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of ℂ)) :
    let _ : Module ℂ Γ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X),⊤) :=
      Module.compHom _ (Geometry.baseScalars g)
    let _ : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
    Γ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X),⊤) ≃ₗ[ℂ] Γ(X,⊤) := by
  dsimp only
  letI : Module ℂ Γ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X),⊤) :=
    Module.compHom _ (Geometry.baseScalars g)
  letI : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
  refine { Equiv.refl _ with map_add' := fun _ _ => rfl, map_smul' := ?_ }
  intro r a
  change Γ(X,⊤) at a
  change (f.appTop) (Geometry.baseScalars g r) * a = Geometry.baseScalars (f ≫ g) r * a
  congr 1
theorem finite_pushforward_euler (f : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of ℂ))
    [IsProper (f ≫ g)] [Finite X] (d : ℕ) :
    Geometry.eulerCharacteristic g d
      ((Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X)) =
      let _ : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
      (Module.finrank ℂ Γ(X,⊤) : ℤ) := by
  let M := (Scheme.Modules.pushforward f).obj (Geometry.structureSheaf X)
  unfold Geometry.eulerCharacteristic
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, Geometry.cohomologyDimension_zero]
    let : Module ℂ Γ(M,⊤) := Module.compHom _ (Geometry.baseScalars g)
    let : Algebra ℂ Γ(X,⊤) := (Geometry.baseScalars (f ≫ g)).toAlgebra
    exact_mod_cast (pushforwardUnitSections f g).finrank_eq
  · intro n hn hn0
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have : Subsingleton (Geometry.cohomology M (m+1)) :=
      ⟨fun x y => (finite_pushforward_ext_zero (f ≫ g) f _ m x).trans
        (finite_pushforward_ext_zero (f ≫ g) f _ m y).symm⟩
    simp [Geometry.cohomologyDimension, Module.finrank_zero_of_subsingleton]
  · simp
end
end MaximalSeshadri.FiniteSupport
end
end
end
end
section -- MOD 400: OAI.AlgebraicGeometry.Seshadri.Intersection.IntersectionEuler
section
noncomputable section
section
namespace MaximalSeshadri.FiniteSupport
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MaximalSeshadri.Geometry
variable {X Y : Scheme.{0}}
theorem finite_pushforward_finiteDimensional (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Finite X] (n : ℕ) :
    let M := (Scheme.Modules.pushforward f).obj (structureSheaf X)
    let _ := Module.compHom (cohomology M n) (baseScalars g)
    FiniteDimensional ℂ (cohomology M n) := by
  let M := (Scheme.Modules.pushforward f).obj (structureSheaf X)
  let := Module.compHom (cohomology M n) (baseScalars g)
  cases n with
  | zero =>
    let : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars g)
    let : Algebra ℂ Γ(X,⊤) := (baseScalars (f ≫ g)).toAlgebra
    let : FiniteDimensional ℂ Γ(X,⊤) := proper_finite_functions (f ≫ g)
    let e := (cohomologyZeroSections g M).trans (pushforwardUnitSections f g)
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  | succ n =>
    let : Subsingleton (cohomology M (n+1)) :=
      ⟨fun x y => (finite_pushforward_ext_zero (f ≫ g) f _ n x).trans
        (finite_pushforward_ext_zero (f ≫ g) f _ n y).symm⟩
    infer_instance
theorem closed_ideal_euler_difference (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsClosedImmersion f]
    [IsProper (f ≫ g)] [Finite X] (d : ℕ)
    (hfiniteI : ∀ n ≤ d,
      let _ := Module.compHom (cohomology (IdealModule.idealModule f) n) (baseScalars g)
      FiniteDimensional ℂ (cohomology (IdealModule.idealModule f) n))
    (hfiniteO : ∀ n ≤ d,
      let _ := Module.compHom (cohomology (structureSheaf Y) n) (baseScalars g)
      FiniteDimensional ℂ (cohomology (structureSheaf Y) n))
    [Subsingleton (cohomology (IdealModule.idealModule f) (d+1))] :
    eulerCharacteristic g d (structureSheaf Y) -
      eulerCharacteristic g d (IdealModule.idealModule f) =
      let _ : Algebra ℂ Γ(X,⊤) := (baseScalars (f ≫ g)).toAlgebra
      (Module.finrank ℂ Γ(X,⊤) : ℤ) := by
  have h := eulerCharacteristic_add g (IdealModule.closedSequence_exact f) d
    hfiniteI hfiniteO (fun n _ => finite_pushforward_finiteDimensional f g n)
  change eulerCharacteristic g d (structureSheaf Y) =
    eulerCharacteristic g d (IdealModule.idealModule f) +
      eulerCharacteristic g d ((Scheme.Modules.pushforward f).obj (structureSheaf X)) at h
  rw [h, add_sub_cancel_left, finite_pushforward_euler]
end
end MaximalSeshadri.FiniteSupport
end
end
end
end
section -- MOD 401: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.ArtinianLength
section
noncomputable section
section
namespace MaximalSeshadri.IntersectionLength
noncomputable section
open IsLocalRing
variable (R : Type*) [CommRing R] [IsArtinianRing R]
variable (K : Type*) [Field K] [Algebra K R] [FiniteDimensional K R]
theorem finrank_eq_sum_localizations [Fintype (MaximalSpectrum R)] :
    Module.finrank K R = ∑ m : MaximalSpectrum R,
      Module.finrank K (Localization.AtPrime m.asIdeal) := by
  let : ∀ m : MaximalSpectrum R, Module.Finite K (Localization.AtPrime m.asIdeal) :=
    fun m => Module.Finite.of_surjective (IsScalarTower.toAlgHom K R
      (Localization.AtPrime m.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective m.asIdeal.primeCompl _)
  have e := (MaximalSpectrum.toPiLocalizationEquiv R).restrictScalars K
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
end
end MaximalSeshadri.IntersectionLength
end
end
end
end
section -- MOD 402: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.FiniteStalkSum
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X : Scheme}
theorem proper_finite_finrank_eq_sum_stalks (f : X ⟶ Spec (CommRingCat.of K))
    [IsProper f] [Fintype X] :
    let _ : Algebra K Γ(X,⊤) :=
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    Module.finrank K Γ(X,⊤) = ∑ x : X,
      let _ := structuralStalkAlgebra f x
      Module.finrank K (X.presheaf.stalk x) := by
  classical
  dsimp only
  let : IsAffine X := proper_finite_scheme_isAffine f
  let : Algebra K Γ(X,⊤) :=
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  let : FiniteDimensional K Γ(X,⊤) := proper_finite_functions f
  let : IsArtinianRing Γ(X,⊤) := IsArtinianRing.of_finite K Γ(X,⊤)
  let : Fintype (MaximalSpectrum Γ(X,⊤)) := Fintype.ofFinite _
  let e : X ≃ MaximalSpectrum Γ(X,⊤) :=
    (Equiv.Set.univ X).symm.trans ((isAffineOpen_top X).isoSpec.hom.homeomorph.toEquiv.trans
      IsArtinianRing.primeSpectrumEquivMaximalSpectrum)
  rw [IntersectionLength.finrank_eq_sum_localizations Γ(X,⊤) K, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  let : Algebra Γ(X,⊤) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x,trivial⟩ : (⊤ : X.Opens))
  let : Algebra K (X.presheaf.stalk x) := structuralStalkAlgebra f x
  let : IsScalarTower K Γ(X,⊤) (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (e x).asIdeal :=
    (isAffineOpen_top X).isLocalization_stalk ⟨x,trivial⟩
  exact ((IsLocalization.algEquiv (e x).asIdeal.primeCompl
    (Localization.AtPrime (e x).asIdeal) (X.presheaf.stalk x)).restrictScalars K).toLinearEquiv.finrank_eq
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 403: OAI.AlgebraicGeometry.Seshadri.Sheaves.DiscreteLineBundle
section
noncomputable section
section
namespace MaximalSeshadri.FiniteSupport
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X : Scheme.{0}} [DiscreteTopology X]
def pointOpen (x : X) : X.Opens := ⟨{x}, isOpen_discrete _⟩
lemma pointOpen_basis : Opens.IsBasis (Set.range (pointOpen (X := X))) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  exact ⟨pointOpen x, ⟨x,rfl⟩, rfl, fun y hy => by cases hy; exact hx⟩
def pointFrame (L : LineBundle X) (x : X) :
    L.sheaf.val.obj (op (pointOpen x)) ≅
      (structureSheaf X).val.obj (op (pointOpen x)) := by
  let U := (L.locallyRankOne x).choose
  have hx := (L.locallyRankOne x).choose_spec.1
  let e := (L.locallyRankOne x).choose_spec.2.some
  let h : pointOpen x ≤ U := fun y hy => by cases hy; exact hx
  let e' := overFrame e
  exact (SheafOfModules.evaluation (X.ringCatSheaf.over U) (op (Over.mk (homOfLE h)))).mapIso e'
theorem lineBundle_trivial (L : LineBundle X) : Nonempty (L.sheaf ≅ structureSheaf X) := by
  classical
  let F : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat :=
    (SheafOfModules.toSheaf.{0} X.ringCatSheaf).obj L.sheaf
  let B := pointOpen (X := X)
  let t : ∀ x, Γ(L.sheaf,B x) := fun x => (pointFrame L x).inv (1 : Γ(X,B x))
  have hc : TopCat.Presheaf.IsCompatible F.obj B t := by
    intro x y
    by_cases h : x = y
    · subst y; rfl
    · have he : B x ⊓ B y = ⊥ := by
        ext z
        change (z = x ∧ z = y) ↔ False
        constructor
        · rintro ⟨rfl,h'⟩; exact h h'
        · tauto
      let : Subsingleton (F.obj.obj (op (B x ⊓ B y))) :=
        AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty he).isZero
      exact Subsingleton.elim _ _
  have hcover : (⊤ : X.Opens) ≤ ⨆ x, B x := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,rfl⟩
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' B ⊤ (fun _ => homOfLE le_top) hcover t hc
  let s : structureSheaf X ⟶ L.sheaf :=
    (FlasqueCohomology.globalHomEquiv X.ringCatSheaf L.sheaf).symm a
  have hs (x : X) : s.val.app (op (B x)) = (pointFrame L x).inv := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hs1 : s.val.app (op (B x)) (1 : Γ(X,B x)) = t x := by
      have htop : s.app ⊤ (1 : Γ(X,⊤)) = a :=
        (FlasqueCohomology.globalHomEquiv X.ringCatSheaf L.sheaf).apply_symm_apply a
      have hn := CategoryTheory.congr_fun (s.mapPresheaf.naturality
        (homOfLE (show B x ≤ ⊤ from le_top)).op) (1 : Γ(X,⊤))
      change s.app (B x) (X.presheaf.map (homOfLE le_top).op 1) =
        L.sheaf.presheaf.map (homOfLE le_top).op (s.app ⊤ (1 : Γ(X,⊤))) at hn
      have hax : L.sheaf.presheaf.map (homOfLE (show B x ≤ ⊤ from le_top)).op a = t x := ha x
      have hn' : s.app (B x) (1 : Γ(X,B x)) =
          L.sheaf.presheaf.map (homOfLE le_top).op a := by
        simpa only [map_one, htop] using hn
      exact hn'.trans hax
    exact hs1
  have hiso : IsIso ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).map s) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis pointOpen_basis
    intro x
    change IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map (s.val.app (op (B x))))
    rw [hs]
    infer_instance
  let : Mono s := (SheafOfModules.toSheaf.{0} X.ringCatSheaf).mono_of_mono_map inferInstance
  let : Epi s := (SheafOfModules.toSheaf.{0} X.ringCatSheaf).epi_of_epi_map inferInstance
  let : IsIso s := isIso_of_mono_of_epi s
  exact ⟨(asIso s).symm⟩
end
end MaximalSeshadri.FiniteSupport
end
end
end
end
section -- MOD 404: OAI.AlgebraicGeometry.Seshadri.Intersection.FiniteLineEuler
section
noncomputable section
section
namespace MaximalSeshadri.FiniteSupport
noncomputable section
open CategoryTheory AlgebraicGeometry MaximalSeshadri.Geometry
variable {X Y : Scheme.{0}}
theorem finite_line_pushforward_euler (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Finite X]
    (L : LineBundle X) (d : ℕ) :
    eulerCharacteristic g d ((Scheme.Modules.pushforward f).obj L.sheaf) =
      let _ : Algebra ℂ Γ(X,⊤) := (baseScalars (f ≫ g)).toAlgebra
      (Module.finrank ℂ Γ(X,⊤) : ℤ) := by
  let : DiscreteTopology X := proper_finite_discrete (f ≫ g)
  obtain ⟨e⟩ := lineBundle_trivial L
  rw [eulerCharacteristic_iso g ((Scheme.Modules.pushforward f).mapIso e) d]
  exact finite_pushforward_euler f g d
theorem finite_line_pushforward_finiteDimensional (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Finite X]
    (L : LineBundle X) (n : ℕ) :
    let M := (Scheme.Modules.pushforward f).obj L.sheaf
    let _ := Module.compHom (cohomology M n) (baseScalars g)
    FiniteDimensional ℂ (cohomology M n) := by
  let : DiscreteTopology X := proper_finite_discrete (f ≫ g)
  obtain ⟨e⟩ := lineBundle_trivial L
  let M := (Scheme.Modules.pushforward f).obj L.sheaf
  let N := (Scheme.Modules.pushforward f).obj (structureSheaf X)
  let := Module.compHom (cohomology M n) (baseScalars g)
  let := Module.compHom (cohomology N n) (baseScalars g)
  let : FiniteDimensional ℂ (cohomology N n) := finite_pushforward_finiteDimensional f g n
  exact Module.Finite.of_surjective
    (cohomologyIso g ((Scheme.Modules.pushforward f).mapIso e) n).symm.toLinearMap
    (cohomologyIso g ((Scheme.Modules.pushforward f).mapIso e) n).symm.surjective
theorem finite_line_euler_eq_sum_stalks (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper (f ≫ g)] [Fintype X]
    (L : LineBundle X) (d : ℕ) :
    eulerCharacteristic g d ((Scheme.Modules.pushforward f).obj L.sheaf) =
      ∑ x : X, let _ := structuralStalkAlgebra (f ≫ g) x
        (Module.finrank ℂ (X.presheaf.stalk x) : ℤ) := by
  rw [finite_line_pushforward_euler]
  dsimp only
  have h := proper_finite_finrank_eq_sum_stalks (f ≫ g)
  dsimp only at h
  exact_mod_cast h
end
end MaximalSeshadri.FiniteSupport
end
end
end
end
section -- MOD 405: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalDivisor
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
open MaximalSeshadri.AnalyticCoordinates
open scoped Topology
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_integral_nodal_section (S : Surface)
    (L : LineBundle S.scheme) (hL : LineBundle.IsAmple S.scheme L) :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf d),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ y : S.scheme, ∃ U : S.scheme.affineOpens, ∃ hyU : y ∈ U.1,
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
        let k := S.structureMap.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        let _ : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
        ∃ v : QuarticIndex (Fin N) → ℂ,
          (∀ x : S.scheme, x ∉ centeredOpen s ↔ x = y) ∧
          IsIntegral (doublePointQuarticIdeal k s hs v).subscheme ∧
          topologicalKrullDim (doublePointQuarticIdeal k s hs v).subscheme = 1 ∧
          InvertiblePullbackIdeal (doublePointQuarticIdeal k s hs v) (𝟙 S.scheme) ∧
          y ∈ (doublePointQuarticIdeal k s hs v).support ∧
          sectionCombination k (doublePointQuartics s) v ≠ 0 ∧
          Smooth (((doublePointQuarticIdeal k s hs v).comap (centeredOpen s).ι).subschemeι ≫
            (centeredOpen s).ι ≫ S.structureMap) ∧
          let f := U.1.topIso.hom (coefficient
            (sectionFrameOn (powerSection (s none) 4) U.1
              (hU.trans (sectionOpen_le_powerSection (s none) 4)))
            (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s) v)))
          ∃ q : (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
            ringKrullDim Γ(S.scheme,U.1) ≤ 2 ∧ (Ideal.span {f}).IsPrime ∧
            f ≠ 0 ∧ q 0 f = 0 ∧
            RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal ∧
            ∃ hq : (∀ a, AnalyticAt ℂ (fun z => q z a) 0),
            ∃ u : (ℂ × ℂ) → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
              (∀ᶠ z in 𝓝 0, q z f = u z*z.1*z.2) ∧
              (∃ i : Fin 2 → Fin N, ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
                HasFDerivAt (fun z =>
                  (q z (-affineSectionRatios s U hU (some (i 1))),
                   q z (-affineSectionRatios s U hU (some (i 0)))))
                  (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
              (∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
                (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                (analyticTaylor q hq).toRingHom) =
                  (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal^n ∧
                Function.Surjective ((Ideal.Quotient.mk
                  (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                  (analyticTaylor q hq).toRingHom)) ∧
              Function.Injective (analyticTaylor q hq) ∧
              ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn q V := by
  obtain ⟨d, hd, N, n, s, hs, e, y, hy, hc, hall⟩ := S.ample_quartic_integral L hL
  change Option (Fin N) → (O S.scheme ⟶ modulePow S.scheme L.sheaf d) at s
  change (⨆ index, SectionOpens.isoOpen (s index)) = ⊤ at hs
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let := hc
  have hbase : sectionsMorphism k s hs ≫ projectiveToSpec = S.structureMap := by
    exact (sectionsMorphism_over k s hs).trans (toSpec_scalarMap S.structureMap)
  obtain ⟨U, hyU, hU, i, ρ, τ, hρ, hτ, haug, hi, het, hk⟩ :=
    exists_centered_rational_jet S.structureMap k s hs hbase y ((hy y).mpr rfl)
  let : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
  let a := affineSectionRatios s U hU
  let P := discriminantPolynomial a τ
  have hP : P ≠ 0 := discriminantPolynomial_ne_zero a
    (affineSectionRatios_none s U hU) τ (i 0) (i 1) (hi 0) (hi 1)
  let Q := rename e.symm P
  have hQ : Q ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.renameEquiv ℂ e.symm).injective (by simpa using h))
  obtain ⟨v, hv, hint, hsm⟩ := hall Q hQ
  let f := quarticCombination a (v ∘ e.symm)
  have hf : f ∈ (RingHom.ker ρ)^2 := quarticCombination_mem_square a ρ hρ _
  have hdisc : discriminant (τ f) ≠ 0 := by
    rw [← discriminantPolynomial_eval]
    exact fun hz => hv (by simpa only [Q, P, aeval_rename] using hz)
  let : Algebra (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) :=
    (eval₂Hom (openScalars S.structureMap U.1) (fun j => -a (some (i j)))).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      exact (eval₂Hom_C (openScalars S.structureMap U.1) _ c).symm)
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(S.scheme, U.1) := het
  have hρx (j : Fin 2) : ρ (algebraMap (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) (X j)) = 0 := by
    change ρ ((eval₂Hom _ _) (X j)) = 0
    rw [eval₂Hom_X', map_neg, hρ, neg_zero]
  have hτx (j : Fin 2) : τ (algebraMap (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) (X j)) =
      Ideal.Quotient.mk _ (X j) := by
    change τ ((eval₂Hom _ _) (X j)) = _
    rw [eval₂Hom_X', map_neg, hi, neg_neg]
  obtain ⟨q,hq₀,hq,u,hu,hu₀,heq,⟨E,hE⟩,V,hV,hV₀,hinj⟩ :=
    etale_ordinary_node_realization ρ hρx τ hτ.ge hτx f hf hdisc
  have hjets := analyticTaylor_exactJets q hq E hE
  have : Nonempty U.1 := ⟨⟨y,hyU⟩⟩
  have : IsNoetherianRing Γ(S.scheme, U.1) := IsLocallyNoetherian.component_noetherian U
  have hinjective : Function.Injective (analyticTaylor q hq) :=
    exactJets_injective (q 0) (analyticTaylor q hq) (fun n => (hjets n).1)
  have hfn : f ≠ 0 := by
    intro he
    apply hdisc
    simp [he, discriminant]
  have hf0 : q 0 f = 0 := by
    rw [hq₀]
    exact (Ideal.pow_le_self (by decide : 2 ≠ 0) hf)
  have hsne : sectionCombination k (doublePointQuartics s) (v ∘ e.symm) ≠ 0 := by
    intro hz
    apply hfn
    dsimp only [f, a]
    rw [← quarticCombination_coefficient S.structureMap k s U hU hk,
      hz, restrictSection_zero, coefficient_zero, map_zero]
  have hcomb : sectionCombination k (augmentedQuartics s)
      (fun index => index.elim 0 (v ∘ e.symm)) =
      sectionCombination k (doublePointQuartics s) (v ∘ e.symm) :=
    sectionCombination_extend_zero k (augmentedQuartics s) (v ∘ e.symm)
  have hlocal := sectionIdeal_on_any_frame k (augmentedQuartics s)
    (augmentedQuartics_cover s hs) (fun index => index.elim 0 (v ∘ e.symm)) U
    (sectionFrameOn (powerSection (s none) 4) U.1
      (hU.trans (sectionOpen_le_powerSection (s none) 4)))
  rw [hcomb, quarticCombination_coefficient S.structureMap k s U hU hk] at hlocal
  change (doublePointQuarticIdeal k s hs (v ∘ e.symm)).ideal U = Ideal.span {f} at hlocal
  have hcart : InvertiblePullbackIdeal (doublePointQuarticIdeal k s hs (v ∘ e.symm))
      (𝟙 S.scheme) := by
    apply sectionIdeal_effective_cartier ((L.pow d).pow 4)
    exact fun hzero => hsne (hcomb.symm.trans hzero)
  have hsupport : y ∈ (doublePointQuarticIdeal k s hs (v ∘ e.symm)).support := by
    apply idealSheaf_mem_support_of_prime _ U y hyU
    rw [hlocal,
      ← centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ]
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hf
  let : IsIntegral (doublePointQuarticIdeal k s hs (v ∘ e.symm)).subscheme := hint
  have hprime := ideal_prime_of_integral_subscheme
    (doublePointQuarticIdeal k s hs (v ∘ e.symm)) U y hyU hsupport
  rw [hlocal] at hprime
  have hdim : topologicalKrullDim
      (doublePointQuarticIdeal k s hs (v ∘ e.symm)).subscheme = 1 := by
    apply le_antisymm
    · apply sectionIdeal_dimension_le_one S.structureMap (sectionsMorphism k s hs) hbase
        ((L.pow d).pow 4)
      exact fun hzero => hsne (hcomb.symm.trans hzero)
    · have := hprime
      have hd := MaximalSeshadri.NodalLocal.nodal_principal_dimension_eq_one
        (MaximalSeshadri.EtaleDimension.etale_surface_dimension_le ℂ _)
        q hq (hjets 2).2 f hfn u hu hu₀ heq
      have H := subscheme_dimension_ge_affine_chart
        (doublePointQuarticIdeal k s hs (v ∘ e.symm)) U
      rw [hlocal] at H
      exact hd ▸ H
  refine ⟨d, hd, N, s, hs, y, U, hyU, hU, v ∘ e.symm, hy, hint, hdim, hcart, hsupport, hsne, hsm, q,
    MaximalSeshadri.EtaleDimension.etale_surface_dimension_le ℂ _, ?_, ?_, ?_, ?_,
    hq, u, hu, hu₀, ?_, ⟨i,E,?_⟩, ?_, hinjective, V,hV,hV₀,hinj⟩
  · dsimp only
    rwa [quarticCombination_coefficient S.structureMap k s U hU hk]
  · dsimp only
    rwa [quarticCombination_coefficient S.structureMap k s U hU hk]
  · dsimp only
    rwa [quarticCombination_coefficient S.structureMap k s U hU hk]
  · rw [hq₀]
    exact centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ
  · dsimp only
    rw [quarticCombination_coefficient S.structureMap k s U hU hk]
    exact heq
  · simpa only [RingHom.algebraMap_toAlgebra, eval₂Hom_X'] using hE
  · intro n
    have hn := hjets n
    rw [hq₀, centered_evaluation_kernel S.structureMap s y hy U hyU hU ρ hρ] at hn
    exact hn
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 406: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalDivisorDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
open MaximalSeshadri.AlgebraicJets MaximalSeshadri.QuadraticJets
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem Surface.ample_integral_nodal_section_with_degree (S : Surface)
    (L : LineBundle S.scheme) (hL : LineBundle.IsAmple S.scheme L) :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ,
      ∃ s : Option (Fin N) → GlobalSections S.scheme (modulePow S.scheme L.sheaf d),
      ∃ hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤,
      ∃ y : S.scheme, ∃ U : S.scheme.affineOpens, ∃ hyU : y ∈ U.1,
      ∃ hU : U.1 ≤ SectionOpens.isoOpen (s none),
        let k := S.structureMap.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        let _ : Algebra ℂ Γ(S.scheme, U.1) := (openScalars S.structureMap U.1).toAlgebra
        ∃ v : QuarticIndex (Fin N) → ℂ,
          (∀ x : S.scheme, x ∉ centeredOpen s ↔ x = y) ∧
          ∃ hint : IsIntegral (doublePointQuarticIdeal k s hs v).subscheme,
          ∃ hdim : topologicalKrullDim (doublePointQuarticIdeal k s hs v).subscheme = 1,
          InvertiblePullbackIdeal (doublePointQuarticIdeal k s hs v) (𝟙 S.scheme) ∧
          y ∈ (doublePointQuarticIdeal k s hs v).support ∧
          sectionCombination k (doublePointQuartics s) v ≠ 0 ∧
          Smooth (((doublePointQuarticIdeal k s hs v).comap (centeredOpen s).ι).subschemeι ≫
            (centeredOpen s).ι ≫ S.structureMap) ∧
          let f := U.1.topIso.hom (coefficient
            (sectionFrameOn (powerSection (s none) 4) U.1
              (hU.trans (sectionOpen_le_powerSection (s none) 4)))
            (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s) v)))
          ∃ q : (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ),
            ringKrullDim Γ(S.scheme,U.1) ≤ 2 ∧ (Ideal.span {f}).IsPrime ∧
            f ≠ 0 ∧ q 0 f = 0 ∧
            RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal ∧
            ∃ hq : (∀ a, AnalyticAt ℂ (fun z => q z a) 0),
            ∃ u : (ℂ × ℂ) → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
              (∀ᶠ z in 𝓝 0, q z f = u z*z.1*z.2) ∧
              (∃ i : Fin 2 → Fin N, ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
                HasFDerivAt (fun z =>
                  (q z (-affineSectionRatios s U hU (some (i 1))),
                   q z (-affineSectionRatios s U hU (some (i 0)))))
                  (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
              (∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk
                (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                (analyticTaylor q hq).toRingHom) =
                  (U.2.isoSpec.hom ⟨y,hyU⟩).asIdeal^n ∧
                Function.Surjective ((Ideal.Quotient.mk
                  (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
                  (analyticTaylor q hq).toRingHom)) ∧
              Function.Injective (analyticTaylor q hq) ∧
              (∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn q V) ∧
              ∀ (B : LineBundle S.scheme) (t : O S.scheme ⟶ B.sheaf)
                (eB : B.sheaf.restrict U.1.ι ≅ O U.1.toScheme),
                pullbackSection (doublePointQuarticIdeal k s hs v).subschemeι t ≠ 0 →
                let b := U.1.topIso.hom (coefficient eB (restrictSection U.1.ι t))
                (((restrictX ℂ (bivariateTaylor q hq b)).order.toNat +
                  (restrictZ ℂ (bivariateTaylor q hq b)).order.toNat : ℕ) : ℤ) ≤
                  curveDegree S B (@IntegralCurve.ofIdeal S
                    (doublePointQuarticIdeal k s hs v) hint hdim) := by
  obtain ⟨d,hd,N,s,hs,y,U,hyU,hU,v,hy,hint,hdim,hcart,hsup,hsne,hsm,q,
    hR,hprime,hfn,hf0,hq0,hq,u,hu,hu0,hnode,hder,hjets,hinj,hV⟩ :=
    S.ample_integral_nodal_section L hL
  refine ⟨d,hd,N,s,hs,y,U,hyU,hU,v,hy,hint,hdim,hcart,hsup,hsne,hsm,q,
    hR,hprime,hfn,hf0,hq0,hq,u,hu,hu0,hnode,hder,hjets,hinj,hV,?_⟩
  intro B t eB hne
  let k := S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let I := doublePointQuarticIdeal k s hs v
  let : IsIntegral I.subscheme := hint
  let : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
  let f := U.1.topIso.hom (coefficient
    (sectionFrameOn (powerSection (s none) 4) U.1
      (hU.trans (sectionOpen_le_powerSection (s none) 4)))
    (restrictSection U.1.ι (sectionCombination k (doublePointQuartics s) v)))
  have hI : I.ideal U = Ideal.span {f} := by
    change (sectionIdeal k (augmentedQuartics s) (augmentedQuartics_cover s hs)
      (fun index => index.elim 0 v)).ideal U = Ideal.span {f}
    rw [sectionIdeal_on_any_frame k _ _ _ U
      (sectionFrameOn (powerSection (s none) 4) U.1
        (hU.trans (sectionOpen_le_powerSection (s none) 4))),
      sectionCombination_extend_zero]
    rfl
  have hjets' := hjets
  rw [← hq0] at hjets'
  apply nodal_ideal_branch_sum_le_degree S L hL I hdim B t U y hyU hsup eB
    hR q hq hjets' f hfn hI u hu hu0 hnode
  intro hb
  apply hne
  have hy' : y ∈ Set.range I.subschemeι := by rw [I.range_subschemeι]; exact hsup
  obtain ⟨z,hz⟩ := hy'
  let : Nonempty (I.subschemeι ⁻¹ᵁ U.1).toScheme :=
    ⟨⟨z,by change I.subschemeι z ∈ U.1; rwa [hz]⟩⟩
  apply (pullback_section_zero_iff_local_coefficient S.structureMap I B t U eB).mpr
  rw [hI]
  exact hb
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 407: OAI.AlgebraicGeometry.Seshadri.Intersection.FiniteIntersection
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X : Scheme}
theorem finite_subscheme_of_curve [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (hd : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    Finite I.subscheme := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsNoetherian X := ⟨⟩
  have hp : (I.support : Set X) ≠ Set.univ := by
    intro he
    apply hI
    exact Scheme.IdealSheafData.support_eq_top_iff.mp (SetLike.coe_injective he)
  have hf := proper_closed_finite_of_dimension_one hd I.support.isClosed hp
  have hr : (Set.range I.subschemeι).Finite := I.range_subschemeι ▸ hf
  let : Finite (Set.range I.subschemeι) := hr.to_subtype
  exact Finite.of_injective (fun x : I.subscheme =>
    (⟨I.subschemeι x, ⟨x,rfl⟩⟩ : Set.range I.subschemeι))
    (fun a b h => I.subschemeι.isEmbedding.injective (congrArg (fun z : Set.range I.subschemeι => (z : X)) h))
theorem curve_subscheme_isFinite [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (hd : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    IsFinite (I.subschemeι ≫ f) := by
  let : Finite I.subscheme := finite_subscheme_of_curve f hd I hI
  exact proper_finite_scheme_isFinite (I.subschemeι ≫ f)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 408: OAI.AlgebraicGeometry.Seshadri.Intersection.SchematicIntersection
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X : Scheme}
theorem finite_schematic_intersection (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g]
    (I J : X.IdealSheafData) [IsIntegral I.subscheme]
    (hd : topologicalKrullDim I.subscheme ≤ 1) (hJ : ¬ J ≤ I) :
    Finite (I ⊔ J).subscheme := by
  classical
  let Q := J.comap I.subschemeι
  have hQ : Q ≠ ⊥ := by
    intro he
    apply hJ
    have h := Scheme.IdealSheafData.le_map_comap J I.subschemeι
    simpa only [show J.comap I.subschemeι = ⊥ from he,
      Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] using h
  let : Finite Q.subscheme := finite_subscheme_of_curve (I.subschemeι ≫ g) hd Q hQ
  have hfin : (Q.support : Set I.subscheme).Finite := by
    rw [← Q.range_subschemeι]
    exact Set.finite_range Q.subschemeι
  let u : (I ⊔ J).subscheme ⟶ I.subscheme :=
    Scheme.IdealSheafData.inclusion le_sup_left
  have hu : u ≫ I.subschemeι = (I ⊔ J).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι le_sup_left
  have hm (z : (I ⊔ J).subscheme) : u z ∈ Q.support := by
    rw [Scheme.IdealSheafData.support_comap]
    change I.subschemeι (u z) ∈ J.support
    rw [← Scheme.Hom.comp_apply, hu]
    have hh : (I ⊔ J).subschemeι z ∈ (I ⊔ J).support := by
      change (I ⊔ J).subschemeι z ∈ ((I ⊔ J).support : Set X)
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z,rfl⟩
    rw [Scheme.IdealSheafData.support_sup] at hh
    exact hh.2
  let : Finite (Q.support : Set I.subscheme) := hfin.to_subtype
  apply Finite.of_injective (fun z => (⟨u z,hm z⟩ : (Q.support : Set I.subscheme)))
  intro a b hab
  apply (I ⊔ J).subschemeι.isEmbedding.injective
  have h := congrArg (fun z : (Q.support : Set I.subscheme) => I.subschemeι z.1) hab
  simpa only [← Scheme.Hom.comp_apply, hu] using h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 410: OAI.AlgebraicGeometry.Seshadri.Intersection.GlobalIntersectionLength
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini
variable {K : Type} [Field K] {X : Scheme}
lemma structuralStalkAlgebra_eq_open (g : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (x : X) (hx : x ∈ U) :
    structuralStalkAlgebra g x =
      ((X.presheaf.germ U x hx).hom.comp (openScalars g U)).toAlgebra := by
  apply congrArg RingHom.toAlgebra
  ext k
  change (X.presheaf.germ ⊤ x trivial) (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k)) = _
  unfold openScalars Scheme.Hom.appLE
  change _ = (g.app ⊤ ≫ X.presheaf.map _ ≫ X.presheaf.germ U x hx) _
  rw [TopCat.Presheaf.germ_res]
  rfl
theorem intersection_local_colength_le (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g]
    (I J : X.IdealSheafData) [IsIntegral I.subscheme]
    (hd : topologicalKrullDim I.subscheme ≤ 1) (hJ : ¬ J ≤ I)
    (U : X.affineOpens) (y : (I ⊔ J).subscheme)
    (hy : (I ⊔ J).subschemeι y ∈ U.1) (t f : Γ(X,U.1))
    (hI : I.ideal U = Ideal.span {t}) (hF : J.ideal U = Ideal.span {f}) :
    let _ : Algebra K (X.presheaf.stalk ((I ⊔ J).subschemeι y)) :=
      ((X.presheaf.germ U.1 ((I ⊔ J).subschemeι y) hy).hom.comp (openScalars g U.1)).toAlgebra
    let _ : Algebra K Γ((I ⊔ J).subscheme,⊤) :=
      (((I ⊔ J).subschemeι ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    Module.finrank K ((X.presheaf.stalk ((I ⊔ J).subschemeι y)) ⧸ Ideal.span
      {X.presheaf.germ U.1 ((I ⊔ J).subschemeι y) hy f,
       X.presheaf.germ U.1 ((I ⊔ J).subschemeι y) hy t}) ≤
      Module.finrank K Γ((I ⊔ J).subscheme,⊤) := by
  let : Finite (I ⊔ J).subscheme := finite_schematic_intersection g I J hd hJ
  have h := closed_local_colength_le g (I ⊔ J).subschemeι U y hy
  rw [structuralStalkAlgebra_eq_open g U.1 _ hy] at h
  have he : (((I ⊔ J).subschemeι.ker).ideal U).map
      (X.presheaf.germ U.1 ((I ⊔ J).subschemeι y) hy).hom = Ideal.span
      {X.presheaf.germ U.1 ((I ⊔ J).subschemeι y) hy f,
       X.presheaf.germ U.1 ((I ⊔ J).subschemeι y) hy t} := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    change Ideal.map _ (I.ideal U ⊔ J.ideal U) = _
    rw [hI,hF,Ideal.map_sup,Ideal.map_span,Ideal.map_span]
    simp only [Set.image_singleton]
    rw [← Ideal.span_union]
    simp only [Set.singleton_union]
    rw [Set.pair_comm]
  rw [he] at h
  exact h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 411: OAI.AlgebraicGeometry.Seshadri.Nodal.SchemeNodalIntersection
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.NodalLocal
open scoped Topology
theorem affine_node_stalk_colength {X : Scheme} [IsLocallyNoetherian X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    (q : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      (ℂ × ℂ) → (Γ(X,U.1) →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hp : RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal)
    (hjets : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
        (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (f t : Γ(X,U.1)) (u : (ℂ × ℂ) → ℂ)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (ht : ∀ᶠ z in 𝓝 0, q z t = u z*z.1*z.2)
    (hfX : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      restrictX ℂ (bivariateTaylor q hq f) ≠ 0)
    (hfZ : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      restrictZ ℂ (bivariateTaylor q hq f) ≠ 0) :
    let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
    let _ : Algebra Γ(X,U.1) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
    let _ : Algebra ℂ (X.presheaf.stalk x) :=
      ((algebraMap Γ(X,U.1) (X.presheaf.stalk x)).comp (openScalars g U.1)).toAlgebra
    FiniteDimensional ℂ ((X.presheaf.stalk x) ⧸ Ideal.span
      {X.presheaf.germ U.1 x hx f, X.presheaf.germ U.1 x hx t}) ∧
    Module.finrank ℂ ((X.presheaf.stalk x) ⧸ Ideal.span
      {X.presheaf.germ U.1 x hx f, X.presheaf.germ U.1 x hx t}) =
      (restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat := by
  dsimp only
  let : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
  let : Algebra Γ(X,U.1) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
  let : Algebra ℂ (X.presheaf.stalk x) :=
    ((algebraMap Γ(X,U.1) (X.presheaf.stalk x)).comp (openScalars g U.1)).toAlgebra
  let : IsScalarTower ℂ Γ(X,U.1) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : (RingHom.ker (q 0)).IsPrime := RingHom.ker_isPrime _
  let : (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal.IsPrime := hp ▸ RingHom.ker_isPrime (q 0)
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (RingHom.ker (q 0)) := by
    change IsLocalization (RingHom.ker (q 0)).primeCompl (X.presheaf.stalk x)
    have he : (RingHom.ker (q 0)).primeCompl =
        (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal.primeCompl := by
      ext a
      change a ∉ RingHom.ker (q 0) ↔ a ∉ (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal
      rw [hp]
    rw [he]
    exact U.2.isLocalization_stalk ⟨x,hx⟩
  exact local_nodal_colength q hq hjets (X.presheaf.stalk x) f t u hu hu0 ht hfX hfZ
theorem affine_integral_node_stalk_colength {X : Scheme} [IsLocallyNoetherian X] [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    (hne : Nonempty U.1) (hd : ringKrullDim Γ(X,U.1) ≤ 2)
    (q : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      (ℂ × ℂ) → (Γ(X,U.1) →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hp : RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal)
    (hjets : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
        (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (f t : Γ(X,U.1)) (u : (ℂ × ℂ) → ℂ)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (ht : ∀ᶠ z in 𝓝 0, q z t = u z*z.1*z.2)
    (ht0 : t ≠ 0) (htp : (Ideal.span {t}).IsPrime)
    (hf : f ∉ Ideal.span {t}) :
    let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
    let _ : Algebra Γ(X,U.1) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
    let _ : Algebra ℂ (X.presheaf.stalk x) :=
      ((algebraMap Γ(X,U.1) (X.presheaf.stalk x)).comp (openScalars g U.1)).toAlgebra
    FiniteDimensional ℂ ((X.presheaf.stalk x) ⧸ Ideal.span
      {X.presheaf.germ U.1 x hx f, X.presheaf.germ U.1 x hx t}) ∧
    Module.finrank ℂ ((X.presheaf.stalk x) ⧸ Ideal.span
      {X.presheaf.germ U.1 x hx f, X.presheaf.germ U.1 x hx t}) =
      (restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat := by
  dsimp only
  let : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
  let : Algebra Γ(X,U.1) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
  let : Algebra ℂ (X.presheaf.stalk x) :=
    ((algebraMap Γ(X,U.1) (X.presheaf.stalk x)).comp (openScalars g U.1)).toAlgebra
  let : IsScalarTower ℂ Γ(X,U.1) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : (RingHom.ker (q 0)).IsPrime := RingHom.ker_isPrime _
  let : (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal.IsPrime := hp ▸ RingHom.ker_isPrime (q 0)
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (RingHom.ker (q 0)) := by
    change IsLocalization (RingHom.ker (q 0)).primeCompl (X.presheaf.stalk x)
    have he : (RingHom.ker (q 0)).primeCompl =
        (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal.primeCompl := by
      ext a
      change a ∉ RingHom.ker (q 0) ↔ a ∉ (U.2.isoSpec.hom ⟨x,hx⟩).asIdeal
      rw [hp]
    rw [he]
    exact U.2.isLocalization_stalk ⟨x,hx⟩
  let := hne
  let := htp
  exact integral_nodal_colength hd q hq hjets (X.presheaf.stalk x) f t ht0 u hu hu0 ht hf
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 412: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalGlobalLength
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini MaximalSeshadri.AnalyticCoordinates
open MaximalSeshadri.NodalLocal
open scoped Topology
theorem nodal_branch_orders_le_global_length {X : Scheme}
    [IsLocallyNoetherian X] [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper g]
    (I J : X.IdealSheafData) [IsIntegral I.subscheme]
    (hdI : topologicalKrullDim I.subscheme ≤ 1)
    (U : X.affineOpens) (y : (I ⊔ J).subscheme)
    (hy : (I ⊔ J).subschemeι y ∈ U.1) (hd : ringKrullDim Γ(X,U.1) ≤ 2)
    (q : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      (ℂ × ℂ) → (Γ(X,U.1) →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hp : RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨(I ⊔ J).subschemeι y,hy⟩).asIdeal)
    (hjets : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
        (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (f t : Γ(X,U.1)) (u : (ℂ × ℂ) → ℂ)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (ht : ∀ᶠ z in 𝓝 0, q z t = u z*z.1*z.2)
    (ht0 : t ≠ 0) (htp : (Ideal.span {t}).IsPrime)
    (hf : f ∉ Ideal.span {t})
    (hI : I.ideal U = Ideal.span {t}) (hF : J.ideal U = Ideal.span {f}) :
    let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
    let _ : Algebra ℂ Γ((I ⊔ J).subscheme,⊤) :=
      (((I ⊔ J).subschemeι ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
    (restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat ≤
      Module.finrank ℂ Γ((I ⊔ J).subscheme,⊤) := by
  have hJ : ¬ J ≤ I := by
    intro he
    apply hf
    rw [← hI]
    apply he U
    rw [hF]
    exact Ideal.subset_span (by simp)
  have hn := affine_integral_node_stalk_colength g U ((I ⊔ J).subschemeι y) hy
    ⟨⟨_,hy⟩⟩ hd q hq hp hjets f t u hu hu0 ht ht0 htp hf
  have hb := intersection_local_colength_le g I J hdI hJ U y hy t f hI hF
  dsimp only at hn hb ⊢
  exact hn.2 ▸ hb
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 413: OAI.AlgebraicGeometry.Seshadri.Intersection.CurveCartierEuler
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MaximalSeshadri.Projective MaximalSeshadri.Frames
variable {X : Scheme.{0}}
def cartierKernelLine (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X,U.1),
      IsRegular r ∧ I.ideal U = Ideal.span {r}) : LineBundle X where
  sheaf := IdealModule.closedModule I
  locallyRankOne x := by
    obtain ⟨U,hx,r,hr,he⟩ := hI x
    let e := U.1.topIso.commRingCatIsoToRingEquiv
    have hreg : IsLeftRegular (e.symm r) := by
      intro a b hab
      apply e.injective
      apply hr.1
      simpa only [map_mul, e.apply_symm_apply] using congrArg e hab
    refine ⟨U.1,hx,IdealModule.frame_restriction I U.1.ι (e.symm r) ?_ hreg⟩
    rw [IdealPullback.comap_ι_top,he,Ideal.map_span,Set.image_singleton]
    rfl
lemma cartier_ideal_ne_bot [IsIntegral X] (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X,U.1),
      IsRegular r ∧ I.ideal U = Ideal.span {r}) : I ≠ ⊥ := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U,hx,r,hr,he⟩ := hI x
  let : Nonempty U.1 := ⟨⟨x,hx⟩⟩
  intro hz
  have hzero : r = 0 := by
    have hm : r ∈ I.ideal U := he ▸ Ideal.subset_span (by simp)
    simpa [hz] using hm
  exact (isRegular_iff_ne_zero.mp hr) hzero
theorem projective_curve_cartier_euler_length {σ : Type} [Fintype σ]
    [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs)]
    (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X,U.1),
      IsRegular r ∧ I.ideal U = Ideal.span {r}) :
    eulerCharacteristic p 1 (structureSheaf X) -
      eulerCharacteristic p 1 (IdealModule.closedModule I) =
      letI : Algebra ℂ Γ(I.subscheme,⊤) := (baseScalars (I.subschemeι ≫ p)).toAlgebra;
      (Module.finrank ℂ Γ(I.subscheme,⊤) : ℤ) := by
  let J := cartierKernelLine I hI
  let OX : LineBundle X := ⟨structureSheaf X,fun _ =>
    ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩⟩
  let : Finite I.subscheme := finite_subscheme_of_curve p hd.le I (cartier_ideal_ne_bot I hI)
  let : J.sheaf.IsQuasicoherent := J.quasicoherent
  let : Subsingleton (cohomology (IdealModule.idealModule I.subschemeι) 2) :=
    ⟨fun x y => (projective_curve_ext_zero p hd s hs J.sheaf 0 x).trans
      (projective_curve_ext_zero p hd s hs J.sheaf 0 y).symm⟩
  exact FiniteSupport.closed_ideal_euler_difference I.subschemeι p 1
    (fun n _ => projective_curve_cohomology_finite p hd s hs J n)
    (fun n _ => projective_curve_cohomology_finite p hd s hs OX n)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 414: OAI.AlgebraicGeometry.Seshadri.Intersection.IntersectionCurveIso
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
variable {X Y : Scheme.{0}}
lemma ideal_map_comap_closed (f : Y ⟶ X) [IsClosedImmersion f]
    (J : X.IdealSheafData) : (J.comap f).map f = J ⊔ f.ker := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
  rw [IdealPullback.comap_ideal J f ⟨f ⁻¹ᵁ U.1,U.2.preimage f⟩ U le_rfl]
  have he : (f.appLE U.1 (f ⁻¹ᵁ U.1) le_rfl).hom = (f.app U.1).hom := by
    simp [Scheme.Hom.appLE]
  rw [he,Ideal.comap_map_of_surjective _ (f.app_surjective U.1 U.2)]
  change J.ideal U ⊔ Ideal.comap (f.app U.1).hom ⊥ = J.ideal U ⊔ f.ker.ideal U
  rw [Scheme.Hom.ker_apply]
  rfl
def intrinsicIntersectionIso (I J : X.IdealSheafData) :
    (J.comap I.subschemeι).subscheme ≅ (I ⊔ J).subscheme := by
  let Q := J.comap I.subschemeι
  have hQ : Q.map I.subschemeι = I ⊔ J := by
    rw [ideal_map_comap_closed,Scheme.IdealSheafData.ker_subschemeι,sup_comm]
  let u := Scheme.IdealSheafData.subschemeMap Q (I ⊔ J) I.subschemeι hQ.ge
  have hu : u ≫ (I ⊔ J).subschemeι = Q.subschemeι ≫ I.subschemeι :=
    Scheme.IdealSheafData.subschemeMap_subschemeι Q (I ⊔ J) I.subschemeι hQ.ge
  have hk : (Q.subschemeι ≫ I.subschemeι).ker = (I ⊔ J).subschemeι.ker := by
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι,hQ]
  letI : IsIso u := IsClosedImmersion.isIso_of_ker_eq _ _ u hu hk
  exact asIso u
lemma intrinsicIntersectionIso_hom_ι (I J : X.IdealSheafData) :
    (intrinsicIntersectionIso I J).hom ≫ (I ⊔ J).subschemeι =
      (J.comap I.subschemeι).subschemeι ≫ I.subschemeι :=
  by
    have hQ : I ⊔ J ≤ (J.comap I.subschemeι).map I.subschemeι := by
      rw [ideal_map_comap_closed,Scheme.IdealSheafData.ker_subschemeι,sup_comm]
    change Scheme.IdealSheafData.subschemeMap _ _ _ hQ ≫ _ = _
    exact Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hQ
variable {K : Type} [Field K]
def structuralGlobalMap (g : X ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X) :
    letI : Algebra K Γ(X,⊤) :=
      (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    letI : Algebra K Γ(Y,⊤) :=
      ((f ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    Γ(X,⊤) →ₐ[K] Γ(Y,⊤) := by
  letI : Algebra K Γ(X,⊤) :=
    (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  letI : Algebra K Γ(Y,⊤) :=
    ((f ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  refine { f.appTop.hom with commutes' := ?_ }
  intro c
  change f.appTop (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) =
    (f ≫ g).appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)
  rw [Scheme.Hom.comp_appTop]
  rfl
lemma structuralGlobal_finrank_iso (g : X ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X) [IsIso f] :
    letI : Algebra K Γ(X,⊤) :=
      (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    letI : Algebra K Γ(Y,⊤) :=
      ((f ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    Module.finrank K Γ(X,⊤) = Module.finrank K Γ(Y,⊤) := by
  let : Algebra K Γ(X,⊤) :=
    (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  let : Algebra K Γ(Y,⊤) :=
    ((f ≫ g).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  have : IsIso f.appTop := inferInstanceAs (IsIso (Scheme.Γ.map f.op))
  exact (AlgEquiv.ofBijective (structuralGlobalMap g f)
    (ConcreteCategory.bijective_of_isIso f.appTop)).toLinearEquiv.finrank_eq
lemma intrinsicIntersection_length (g : X ⟶ Spec (CommRingCat.of K))
    (I J : X.IdealSheafData) :
    letI : Algebra K Γ((I ⊔ J).subscheme,⊤) :=
      (((I ⊔ J).subschemeι ≫ g).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    letI : Algebra K Γ((J.comap I.subschemeι).subscheme,⊤) :=
      (((J.comap I.subschemeι).subschemeι ≫ (I.subschemeι ≫ g)).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    Module.finrank K Γ((I ⊔ J).subscheme,⊤) =
      Module.finrank K Γ((J.comap I.subschemeι).subscheme,⊤) := by
  have h := structuralGlobal_finrank_iso ((I ⊔ J).subschemeι ≫ g)
    (intrinsicIntersectionIso I J).hom
  rw [← Category.assoc,intrinsicIntersectionIso_hom_ι,Category.assoc] at h
  exact h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 415: OAI.AlgebraicGeometry.Seshadri.Sheaves.CartierRestriction
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme.{0}}
lemma ideal_affine_ne_bot [IsIntegral X] (Q : X.IdealSheafData) (hQ : Q ≠ ⊥)
    (U : X.affineOpens) [Nonempty U.1] : Q.ideal U ≠ ⊥ := by
  intro hz
  have hs : (U.1 : Set X) ⊆ Q.support := by
    intro x hx
    exact (Q.mem_support_iff_of_mem hx).mpr (by simp [hz])
  have hd : Dense (U.1 : Set X) := U.1.isOpen.dense (by
    obtain ⟨u⟩ : Nonempty U.1 := inferInstance
    exact ⟨u.1,u.2⟩)
  have he : (Q.support : Set X) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hd.closure_eq]
    exact closure_minimal hs Q.support.isClosed
  exact hQ (Scheme.IdealSheafData.support_eq_top_iff.mp (SetLike.coe_injective he))
lemma regular_restriction_of_not_le (I J : X.IdealSheafData)
    [IsIntegral I.subscheme] (hn : ¬ J ≤ I)
    (hJ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X,U.1),
      J.ideal U = Ideal.span {r}) :
    ∀ y : I.subscheme, ∃ U : I.subscheme.affineOpens, y ∈ U.1 ∧
      ∃ r : Γ(I.subscheme,U.1), IsRegular r ∧
        (J.comap I.subschemeι).ideal U = Ideal.span {r} := by
  have hQ : J.comap I.subschemeι ≠ ⊥ := by
    intro hz
    have hl := J.le_map_comap I.subschemeι
    rw [hz,Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.ker_subschemeι] at hl
    exact hn hl
  intro y
  obtain ⟨U,hy,r,he⟩ := hJ (I.subschemeι y)
  let V : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ U.1,U.2.preimage I.subschemeι⟩
  let : Nonempty V.1 := ⟨⟨y,hy⟩⟩
  let r' := I.subschemeι.appLE U.1 V.1 le_rfl r
  have ht : (J.comap I.subschemeι).ideal V = Ideal.span {r'} := by
    rw [IdealPullback.comap_ideal J I.subschemeι V U le_rfl,he,
      Ideal.map_span,Set.image_singleton]
  refine ⟨V,hy,r',?_,ht⟩
  apply isRegular_iff_ne_zero.mpr
  intro hr
  apply ideal_affine_ne_bot _ hQ V
  simpa [hr] using ht
theorem projective_curve_intersection_ideal_euler {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (I J : X.IdealSheafData)
    [IsIntegral I.subscheme] [IsNoetherian I.subscheme]
    [IsProper (I.subschemeι ≫ p)]
    (hd : topologicalKrullDim I.subscheme = 1)
    {M : I.subscheme.Modules} (s : σ → (Frames.O I.subscheme ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (Projective.sectionsMorphism
      ((I.subschemeι ≫ p).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs)]
    (hn : ¬ J ≤ I)
    (hJ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X,U.1),
      J.ideal U = Ideal.span {r}) :
    eulerCharacteristic (I.subschemeι ≫ p) 1 (structureSheaf I.subscheme) -
      eulerCharacteristic (I.subschemeι ≫ p) 1
        (IdealModule.closedModule (J.comap I.subschemeι)) =
      letI : Algebra ℂ Γ((I ⊔ J).subscheme,⊤) :=
        (baseScalars ((I ⊔ J).subschemeι ≫ p)).toAlgebra;
      (Module.finrank ℂ Γ((I ⊔ J).subscheme,⊤) : ℤ) := by
  have h := projective_curve_cartier_euler_length (I.subschemeι ≫ p) hd s hs
    (J.comap I.subschemeι) (regular_restriction_of_not_le I J hn hJ)
  exact h.trans (congrArg (fun length : ℕ => (length : ℤ))
    (intrinsicIntersection_length p I J).symm)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 416: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalIdealEuler
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini MaximalSeshadri.AnalyticCoordinates
open MaximalSeshadri.NodalLocal
open scoped Topology
theorem nodal_branch_orders_le_ideal_euler {X : Scheme}
    [IsLocallyNoetherian X] [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper g]
    (I J : X.IdealSheafData) [IsIntegral I.subscheme] [IsNoetherian I.subscheme]
    (hdI : topologicalKrullDim I.subscheme = 1)
    {σ : Type} [Fintype σ] {M : I.subscheme.Modules}
    (s : σ → (Frames.O I.subscheme ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (Projective.sectionsMorphism
      ((I.subschemeι ≫ g).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) s hs)]
    (hJ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X,U.1),
      J.ideal U = Ideal.span {r})
    (U : X.affineOpens) (y : (I ⊔ J).subscheme)
    (hy : (I ⊔ J).subschemeι y ∈ U.1) (hd : ringKrullDim Γ(X,U.1) ≤ 2)
    (q : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      (ℂ × ℂ) → (Γ(X,U.1) →ₐ[ℂ] ℂ))
    (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hp : RingHom.ker (q 0) = (U.2.isoSpec.hom ⟨(I ⊔ J).subschemeι y,hy⟩).asIdeal)
    (hjets : let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra;
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
        (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (f t : Γ(X,U.1)) (u : (ℂ × ℂ) → ℂ)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (ht : ∀ᶠ z in 𝓝 0, q z t = u z*z.1*z.2)
    (ht0 : t ≠ 0) (htp : (Ideal.span {t}).IsPrime)
    (hf : f ∉ Ideal.span {t})
    (hI : I.ideal U = Ideal.span {t}) (hF : J.ideal U = Ideal.span {f}) :
    let _ : Algebra ℂ Γ(X,U.1) := (openScalars g U.1).toAlgebra
    ((restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat : ℤ) ≤
      eulerCharacteristic (I.subschemeι ≫ g) 1 (structureSheaf I.subscheme) -
        eulerCharacteristic (I.subschemeι ≫ g) 1
          (IdealModule.closedModule (J.comap I.subschemeι)) := by
  have hn : ¬ J ≤ I := by
    intro he
    apply hf
    rw [← hI]
    apply he U
    rw [hF]
    exact Ideal.subset_span (by simp)
  rw [projective_curve_intersection_ideal_euler g I J hdI s hs hn hJ]
  have hb := nodal_branch_orders_le_global_length g I J hdI.le U y hy hd q hq hp
    hjets f t u hu hu0 ht ht0 htp hf hI hF
  dsimp only at hb ⊢
  exact_mod_cast hb
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 417: OAI.AlgebraicGeometry.Seshadri.Projective.ProjectiveCartier
section
noncomputable section
section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.BertiniIntegral
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem exists_smooth_integral_cartier_hyperplane
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    {n : ℕ} (X : Scheme) [IsIntegral X] [CompactSpace X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K (Option (Fin n)))) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (projectiveHyperplane h t).subscheme ∧
      Smooth ((projectiveHyperplane h t).subschemeι ≫ g) ∧
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ r : Γ(X, U.1),
        IsRegular r ∧ (projectiveHyperplane h t).ideal U = Ideal.span {r} := by
  classical
  let A := Classical.choice (exists_finite_etale_projective_atlas g h hbase)
  let C := A.chart
  let : Finite A.ι := A.finite
  let : ∀ j, Nonempty (C j).U.1 := fun j => (C j).nonempty
  let : ∀ j, IsDomain Γ(X, (C j).U.1) := fun j => inferInstance
  let : ∀ j, Algebra K Γ(X, (C j).U.1) :=
    fun j => (openScalars g (C j).U.1).toAlgebra
  let : ∀ j, Finite (C j).κ := fun j => (C j).finite
  let : ∀ j, Algebra (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (MvPolynomial.eval₂Hom (openScalars g (C j).U.1)
      (fun k => -(C j).φ (chartCoordinate (C j).coord ((C j).a k).1))).toAlgebra
  let : ∀ j, IsScalarTower K (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) := by
    intro j
    apply IsScalarTower.of_algebraMap_eq'
    ext k
    exact (MvPolynomial.eval₂Hom_C _ _ k).symm
  let : ∀ j, Algebra.Etale (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (C j).etale
  let : ∀ j, Algebra.FiniteType K Γ(X, (C j).U.1) := fun j =>
    Algebra.FiniteType.trans (R := K) (S := MvPolynomial (C j).κ K)
      (A := Γ(X, (C j).U.1)) inferInstance inferInstance
  let : Fintype A.ι := Fintype.ofFinite _
  let ψ (j : A.ι) : Γ(X, (C j).U.1) →ₐ[K] K :=
    Classical.choice (exists_point_finite_type (K := K) (R := Γ(X, (C j).U.1)))
  let v (j : A.ι) (k : Option (Fin n)) : K :=
    ψ j ((C j).φ (chartCoordinate (C j).coord k))
  let P (j : A.ι) : MvPolynomial (Option (Fin n)) K := linearEquation (v j)
  have hP (j : A.ι) : P j ≠ 0 :=
    linearEquation_ne_zero (v j) (C j).coord (by
      simp [v, chartCoordinate_self])
  let Q := q * ∏ j, P j
  have hQ : Q ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun j _ => hP j))
  let δ (j : A.ι) : Fin n ≃ ChartVariables (C j).coord :=
    Equiv.optionSubtype (C j).coord ⟨Equiv.swap none (C j).coord, by simp⟩
  let e (j : A.ι) : Option (Fin n) ≃ Option (Fin n) :=
    ((Equiv.optionSubtype (C j).coord).symm (δ j)).1
  have hp (j : A.ι) : ∃ a b : (C j).κ, a ≠ b := by
    let : Fintype (C j).κ := Fintype.ofFinite _
    have hcard : Fintype.card (C j).κ = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact (C j).card
    let : Nontrivial (C j).κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne _
  choose a b hab using hp
  have hc : ∀ j, ∀ c, (C j).φ (chartConstants (C j).coord c) =
      openScalars g (C j).U.1 c := fun j =>
    projective_affine_constants h g hbase (C j).U (spec_openScalars g (C j).U)
      _ (C j).φ (C j).factor
  obtain ⟨t, ht, hI, hS, heq⟩ :=
    smooth_integral_hyperplane_of_etale_atlas_with_equations X g h hbase
    (fun j => (C j).U) A.cover (fun j => spec_openScalars g (C j).U)
    e (fun j => (C j).φ) (fun j => (C j).factor) (fun j => (C j).κ)
    (fun j => (δ j).symm ((C j).a (a j)))
    (fun j => (δ j).symm ((C j).a (b j))) a b hab
    (by
      intro j
      change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (a j)))).1) =
        MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (a j))
      rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X'])
    (by
      intro j
      change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (b j)))).1) =
        MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (b j))
      rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X'])
    A.base A.overlap A.left A.right Q hQ
  have htq : MvPolynomial.aeval t q ≠ 0 :=
    (mul_ne_zero_iff.mp (by simpa only [Q, map_mul] using ht)).1
  have htP (j : A.ι) : MvPolynomial.aeval t (P j) ≠ 0 := by
    have hh := (mul_ne_zero_iff.mp (by simpa only [Q, map_mul] using ht)).2
    rw [map_prod] at hh
    exact Finset.prod_ne_zero_iff.mp hh j (Finset.mem_univ j)
  refine ⟨t, htq, hI, hS, fun x => ?_⟩
  obtain ⟨j, hj⟩ := A.cover x
  let r : Γ(X, (C j).U.1) := ∑ k, (C j).φ (chartConstants (C j).coord (t k)) *
    (C j).φ (chartCoordinate (C j).coord k)
  have hψr : ψ j r = MvPolynomial.aeval t (P j) := by
    simp only [r, map_sum, map_mul, hc, P, linearEquation, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    apply Finset.sum_congr rfl
    intro k hk
    have hh : ψ j (openScalars g (C j).U.1 (t k)) = t k := (ψ j).commutes _
    rw [hh, mul_comm]
    rfl
  have hr : r ≠ 0 := by
    intro hz
    apply htP j
    rw [← hψr, hz, map_zero]
  exact ⟨(C j).U, hj, r, isRegular_iff_ne_zero.mpr hr, heq j⟩
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
end
section -- MOD 418: OAI.AlgebraicGeometry.Seshadri.Projective.QuarticDivision
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}} [IsIntegral X]
theorem divide_by_doublePointQuartic (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L M : LineBundle X) {σ : Type} [Fintype σ] (k : ℂ →+* Γ(X,⊤))
    (s : Option σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : QuarticIndex σ → ℂ) (hne : sectionCombination k (doublePointQuartics s) v ≠ 0)
    (t : O X ⟶ ((L.pow 4).tensor M).sheaf)
    (ht : pullbackSection (doublePointQuarticIdeal k s hs v).subschemeι t = 0) :
    ∃! q : O X ⟶ M.sheaf,
      q ≫ sectionMultiply (L.pow 4) M (sectionCombination k (doublePointQuartics s) v) = t := by
  have hc : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) =
      sectionCombination k (doublePointQuartics s) v := by
    rw [sectionCombination_extend_zero]
    rfl
  have hn : sectionCombination k (augmentedQuartics s) (fun j => j.elim 0 v) ≠ 0 := by
    rwa [hc]
  have H := divide_by_generated_section (X := X) p (L.pow 4) M k (augmentedQuartics s)
    (augmentedQuartics_cover s hs) (fun j => j.elim 0 v) hn t ht
  exact (congrArg (fun globalSection : O X ⟶ (L.pow 4).sheaf =>
    ∃! q : O X ⟶ M.sheaf, q ≫ sectionMultiply (L.pow 4) M globalSection = t) hc).mp H
def quarticPowerProductIso (L : LineBundle X) (d n : ℕ) :
    moduleTensor X ((L.pow d).pow 4).sheaf (L.pow n).sheaf ≅
      (L.pow (d*4+n)).sheaf :=
  moduleTensorIso (linePowerMul L d 4) (Iso.refl _) ≪≫
    (linePowerAdd L (d*4) n).symm
theorem divide_by_doublePointQuartic_power (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (d n : ℕ) {σ : Type} [Fintype σ] (k : ℂ →+* Γ(X,⊤))
    (s : Option σ → (O X ⟶ (L.pow d).sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : QuarticIndex σ → ℂ) (hne : sectionCombination k (doublePointQuartics s) v ≠ 0)
    (t : O X ⟶ (L.pow (d*4+n)).sheaf)
    (ht : pullbackSection (doublePointQuarticIdeal k s hs v).subschemeι t = 0) :
    ∃! q : O X ⟶ (L.pow n).sheaf,
      q ≫ sectionMultiply ((L.pow d).pow 4) (L.pow n)
        (sectionCombination k (doublePointQuartics s) v) ≫
        (quarticPowerProductIso L d n).hom = t := by
  let e : (((L.pow d).pow 4).tensor (L.pow n)).sheaf ≅
      (L.pow (d*4+n)).sheaf := quarticPowerProductIso L d n
  have hv : pullbackSection (doublePointQuarticIdeal k s hs v).subschemeι (t ≫ e.inv) = 0 := by
    unfold pullbackSection at ht ⊢
    rw [Functor.map_comp,← Category.assoc,ht,zero_comp]
  obtain ⟨q,hq,huniq⟩ := divide_by_doublePointQuartic p (L.pow d) (L.pow n)
    k s hs v hne (t ≫ e.inv) hv
  let multiplication : (L.pow n).sheaf ⟶ (((L.pow d).pow 4).tensor (L.pow n)).sheaf :=
    sectionMultiply ((L.pow d).pow 4) (L.pow n)
      (sectionCombination k (doublePointQuartics s) v)
  change q ≫ multiplication = t ≫ e.inv at hq
  refine ⟨q,?_,?_⟩
  · change q ≫ multiplication ≫ e.hom = t
    rw [← Category.assoc,hq,Category.assoc,e.inv_hom_id,Category.comp_id]
  · intro r hr
    apply huniq
    change r ≫ multiplication = t ≫ e.inv
    apply (cancel_mono e.hom).mp
    change r ≫ multiplication ≫ e.hom = t at hr
    simpa only [Category.assoc,e.inv_hom_id,Category.comp_id] using hr
omit [IsIntegral X] in
lemma doublePointQuartic_quotient_ne_zero (L : LineBundle X) (d n : ℕ)
    (τ : O X ⟶ ((L.pow d).pow 4).sheaf)
    (t : O X ⟶ (L.pow (d*4+n)).sheaf) (ht : t ≠ 0)
    (q : O X ⟶ (L.pow n).sheaf)
    (hq : q ≫ sectionMultiply ((L.pow d).pow 4) (L.pow n) τ ≫
        (quarticPowerProductIso L d n).hom = t) : q ≠ 0 := by
  apply global_quotient_ne_zero (X := X)
    (sectionMultiply ((L.pow d).pow 4) (L.pow n) τ ≫ (quarticPowerProductIso L d n).hom)
    t ht q
  exact hq
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 419: OAI.AlgebraicGeometry.Seshadri.Sheaves.BaseChangeNatural
section
namespace MaximalSeshadri.OpenBaseChange
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.TensorPure
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
lemma naturality {M N : X.Modules} (a : M ⟶ N) :
    (Scheme.Modules.restrictFunctor U.ι).map ((Scheme.Modules.pushforward f).map a) ≫
      (iso f U N).hom =
    (iso f U M).hom ≫ (Scheme.Modules.pushforward (f ∣_ U)).map
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map a) := by
  ext V x
  change (hom f U N).app V (a.app (f ⁻¹ᵁ (U.ι ''ᵁ V)) x) =
    a.app ((f ⁻¹ᵁ U).ι ''ᵁ ((f ∣_ U) ⁻¹ᵁ V)) ((hom f U M).app V x)
  rw [hom_app,hom_app]
  exact (CategoryTheory.congr_fun (a.mapPresheaf.naturality
    (eqToHom (image_morphismRestrict_preimage f U V)).op) x).symm
end
end MaximalSeshadri.OpenBaseChange
end
end
section -- MOD 420: OAI.AlgebraicGeometry.Seshadri.Main
section
namespace MaximalSeshadri.Geometry
theorem maximalSeshadriConstants (S : Surface) (L : LineBundle S.scheme)
    (hL : LineBundle.IsAmple S.scheme L) : EventualMaximalSeshadri S L := by
  obtain ⟨r₀,hr₀,h⟩ := S.eventual_very_general_curve_lower L hL
  refine ⟨r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨Z,hZ,hne,hC⟩ := h r hr
  refine ⟨Z,hZ,hne,fun p hp => ?_⟩
  have hrpos : 0 < r := hr₀.trans_le hr
  obtain ⟨B⟩ := S.pointBlowup_exists L hL r p
  exact ⟨⟨B,B.boundaryNef_of_curve_bound S L hL hrpos (hC p hp)⟩,
    S.seshadri_eq_of_curve_lower L hL hrpos p (hC p hp)⟩
end MaximalSeshadri.Geometry
end
end
end OAI
theorem OMA.solution : OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1_H2_R1.H2 :=
  fun _p0 _p1 _p2 =>
    ⟨fun S L hL => OAI.MaximalSeshadri.Geometry.maximalSeshadriConstants S L hL,
     fun S L hL => OAI.MaximalSeshadri.Geometry.Surface.power_H0_bounds S L hL,
     fun S C A hA L n => OAI.MaximalSeshadri.Geometry.IntegralCurve.pullback_power_euler S C A hA L n,
     fun S C L hL => OAI.MaximalSeshadri.Geometry.IntegralCurve.ample_degree_positive S C L hL,
     fun S C A hA M hd => OAI.MaximalSeshadri.Geometry.IntegralCurve.H1_le S C A hA M hd⟩
