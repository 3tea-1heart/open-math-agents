import OMAReductions.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents@42074e5 中 arxiv-1807.02955.R1.H2 的 Mathlib 移植。
原陈述 @faddat，原 R1 @bigdegenenergy。此处改为直接比较行列式的七层归约。
-/

-- 711 · CurveTwoAffineVanishing
section
namespace OAI
noncomputable section
namespace PiExponent.CurveTwoAffineVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} [IsNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
theorem cohomology_subsingleton (U V : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hcover : U ⊔ V = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (cohomology M n) := by
  let D : Fin 2 → X.Opens := ![U,V]
  have hD : ∀ i, IsAffineOpen (D i) := by
    intro i
    fin_cases i
    · exact hU
    · exact hV
  have hc : (⨆ i, D i) = ⊤ := by
    calc
      (⨆ i, D i) = U ⊔ V := le_antisymm
        (iSup_le (fun i => by
          fin_cases i
          · exact le_sup_left
          · exact le_sup_right))
        (sup_le (le_iSup D 0) (le_iSup D 1))
      _ = ⊤ := hcover
  exact ⟨fun x y =>
    (SerreVanishing.ext_eq_zero_of_affine_cover 2 (by decide) D hD hc M n hn x).trans
      (SerreVanishing.ext_eq_zero_of_affine_cover 2 (by decide) D hD hc M n hn y).symm⟩
end PiExponent.CurveTwoAffineVanishing
end
end OAI
end

-- 712 · CurveFinitePushforwardCohomology
section
namespace OAI
namespace PiExponent.CurveFinitePushforwardCohomology
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Geometry.BaseSections
variable {K : Type} [Field K] {X Y : Scheme.{0}}
public def sectionsEquiv (f : Y ⟶ X) (k : K →+* Γ(X,⊤)) (M : Y.Modules) (U : X.Opens) :
    Sections k ((Scheme.Modules.pushforward f).obj M) U ≃ₗ[K]
      Sections (f.appTop.hom.comp k) M (f ⁻¹ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    change Γ(M,f ⁻¹ᵁ U) at m
    let : Module Γ(Y,f ⁻¹ᵁ U) Γ(M,f ⁻¹ᵁ U) := (M.val.obj (op (f ⁻¹ᵁ U))).isModule
    change f.app U (restrictScalar X U (k r)) • (m : Γ(M,f ⁻¹ᵁ U)) =
      restrictScalar Y (f ⁻¹ᵁ U) (f.appTop (k r)) • m
    congr 1
    exact CategoryTheory.congr_fun (f.naturality (homOfLE le_top).op) (k r)
lemma sectionsEquiv_image (f : Y ⟶ X) (k : K →+* Γ(X,⊤)) (M : Y.Modules)
    (U V : X.Opens) :
    (twoBaseImage k ((Scheme.Modules.pushforward f).obj M) U V).map
        (sectionsEquiv f k M (U ⊓ V)).toLinearMap =
      twoBaseImage (f.appTop.hom.comp k) M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [SetLike.mem_coe, twoBaseImage] at hy ⊢
    obtain ⟨a, ha, b, hb, h⟩ :=
      (Submodule.mem_sup (R := K)
        (M := Sections k ((Scheme.Modules.pushforward f).obj M) (U ⊓ V))).mp hy
    exact (Submodule.mem_sup (R := K)
      (M := Sections (f.appTop.hom.comp k) M ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)))).mpr
      ⟨a, ha, b, hb, h⟩
  · intro hx
    refine ⟨x, ?_, rfl⟩
    simp only [twoBaseImage] at hx ⊢
    obtain ⟨a, ha, b, hb, h⟩ :=
      (Submodule.mem_sup (R := K)
        (M := Sections (f.appTop.hom.comp k) M ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)))).mp hx
    exact (Submodule.mem_sup (R := K)
      (M := Sections k ((Scheme.Modules.pushforward f).obj M) (U ⊓ V))).mpr
      ⟨a, ha, b, hb, h⟩
public def cohomologyOneEquiv (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) :
    letI := Module.compHom (cohomology M 1) (f.appTop.hom.comp k)
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 1) k
    cohomology M 1 ≃ₗ[K] cohomology ((Scheme.Modules.pushforward f).obj M) 1 := by
  letI := Module.compHom (cohomology M 1) (f.appTop.hom.comp k)
  letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 1) k
  have hpre : (f ⁻¹ᵁ U) ⊔ (f ⁻¹ᵁ V) = ⊤ := by
    change f ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [hcover, Scheme.Hom.preimage_top]
  let eY := twoBaseCohomologyOne (f.appTop.hom.comp k) M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V)
    (hU.preimage f) (hV.preimage f) hpre
  let eX := twoBaseCohomologyOne k ((Scheme.Modules.pushforward f).obj M) U V hU hV hcover
  let eSections : Sections k ((Scheme.Modules.pushforward f).obj M) (U ⊓ V) ≃ₗ[K]
      Sections (f.appTop.hom.comp k) M ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)) :=
    sectionsEquiv f k M (U ⊓ V)
  let e := Submodule.Quotient.equiv _ _ eSections (sectionsEquiv_image f k M U V)
  exact eY.symm.trans (e.symm.trans eX)
public def zeroSections (k : K →+* Γ(X,⊤)) (M : X.Modules) :
    letI := Module.compHom (cohomology M 0) k
    cohomology M 0 ≃ₗ[K] Sections k M ⊤ := by
  letI := Module.compHom (cohomology M 0) k
  let e := (Ext.linearEquiv₀ (R := Γ(X,⊤)) (X := structureSheaf X) (Y := M)).trans
    (globalHomLinearEquiv M)
  refine { toFun := e
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv
           map_add' := e.map_add
           map_smul' := ?_ }
  intro r m
  change e (k r • m) = restrictScalar X ⊤ (k r) • e m
  rw [e.map_smul]
  congr 1
  change k r = X.presheaf.map (𝟙 (op ⊤)) (k r)
  rw [X.presheaf.map_id]
  rfl
public def cohomologyZeroEquiv (f : Y ⟶ X) (k : K →+* Γ(X,⊤)) (M : Y.Modules) :
    letI := Module.compHom (cohomology M 0) (f.appTop.hom.comp k)
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 0) k
    cohomology M 0 ≃ₗ[K] cohomology ((Scheme.Modules.pushforward f).obj M) 0 := by
  letI := Module.compHom (cohomology M 0) (f.appTop.hom.comp k)
  letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) 0) k
  let e := (sectionsEquiv f k M ⊤).trans
    (BaseSections.congr (f.appTop.hom.comp k) M (Scheme.Hom.preimage_top f))
  exact (zeroSections (f.appTop.hom.comp k) M).trans
    (e.symm.trans (zeroSections k ((Scheme.Modules.pushforward f).obj M)).symm)
public def cohomologyLowEquiv (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1) :
    letI := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
    cohomology M n ≃ₗ[K] cohomology ((Scheme.Modules.pushforward f).obj M) n := by
  by_cases hn0 : n = 0
  · subst n
    exact cohomologyZeroEquiv f k M
  · have hn1 : n = 1 := by omega
    subst n
    exact cohomologyOneEquiv f k M U V hU hV hcover
theorem finiteDimensional_of_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1)
    (hfinite : letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
      FiniteDimensional K (cohomology ((Scheme.Modules.pushforward f).obj M) n)) :
    let := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
    FiniteDimensional K (cohomology M n) := by
  let := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
  have := hfinite
  let e := cohomologyLowEquiv f k M U V hU hV hcover n hn
  exact FiniteDimensional.of_injective e.toLinearMap e.injective
theorem finiteDimensional_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (k : K →+* Γ(X,⊤))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1)
    (hfinite : letI := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
      FiniteDimensional K (cohomology M n)) :
    let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
    FiniteDimensional K (cohomology ((Scheme.Modules.pushforward f).obj M) n) := by
  let := Module.compHom (cohomology M n) (f.appTop.hom.comp k)
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) k
  have := hfinite
  let e := cohomologyLowEquiv f k M U V hU hV hcover n hn
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
lemma baseScalars_comp (f : Y ⟶ X) (p : X ⟶ Spec (CommRingCat.of ℂ)) :
    baseScalars (f ≫ p) = f.appTop.hom.comp (baseScalars p) := by
  ext c
  simp only [baseScalars, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply]
theorem cohomologyDimension_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (n : ℕ) (hn : n ≤ 1) :
    cohomologyDimension p ((Scheme.Modules.pushforward f).obj M) n =
      cohomologyDimension (f ≫ p) M n := by
  unfold cohomologyDimension
  rw [baseScalars_comp]
  let := Module.compHom (cohomology M n) (f.appTop.hom.comp (baseScalars p))
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
  exact (cohomologyLowEquiv f (baseScalars p) M U V hU hV hcover n hn).finrank_eq.symm
theorem euler_one_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M : Y.Modules) [M.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj M).IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) :
    eulerCharacteristic p 1 ((Scheme.Modules.pushforward f).obj M) =
      eulerCharacteristic (f ≫ p) 1 M := by
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ 1 := by
    have h := Finset.mem_range.mp hn
    omega
  rw [cohomologyDimension_pushforward f p M U V hU hV hcover n hn']
end
end PiExponent.CurveFinitePushforwardCohomology
end OAI
end

-- 713 · SupportedSheaf
section
namespace OAI
namespace PiExponentSeshadri.FiniteSupport
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
variable {X : TopCat.{0}}
lemma sections_subsingleton_of_stalks (F : X.Sheaf AddCommGrpCat.{0})
    (U : Opens X) (h : ∀ x ∈ U, Subsingleton (F.presheaf.stalk x)) :
    Subsingleton (F.obj.obj (op U)) := by
  constructor
  intro s t
  apply TopCat.Presheaf.section_ext F U s t
  intro x hx
  let := h x hx
  exact Subsingleton.elim _ _
lemma finite_closed_support_restriction_surjective
    (F : X.Sheaf AddCommGrpCat.{0}) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x))
    {U V : Opens X} (i : V ⟶ U) : Function.Surjective (F.obj.map i.op) := by
  classical
  intro s
  have hcS : IsClosed (S ∩ V) := by
    rw [← Set.biUnion_of_singleton (S ∩ (V : Set X))]
    exact (hfin.subset Set.inter_subset_left).isClosed_biUnion
      (fun x hx => hclosed x hx.1)
  let W : Opens X := U ⊓ ⟨(S ∩ V)ᶜ,hcS.isOpen_compl⟩
  let D : Bool → Opens X := fun b => if b then V else W
  let e : ∀ b, D b ⟶ U := fun b => homOfLE (by
    cases b
    · exact inf_le_left
    · exact i.le)
  have hcover : U ≤ ⨆ b, D b := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Opens.mem_iSup.mpr ⟨true,hv⟩
    · exact Opens.mem_iSup.mpr ⟨false,hx,fun h => hv h.2⟩
  let t : ∀ b, F.obj.obj (op (D b)) := fun b => match b with
    | true => s
    | false => 0
  have hz : ∀ b c, b ≠ c → Subsingleton (F.obj.obj (op (D b ⊓ D c))) := by
    intro b c hbc
    apply sections_subsingleton_of_stalks
    intro x hx
    apply hsupp
    intro hs
    cases b <;> cases c
    · exact hbc rfl
    · exact hx.1.2 ⟨hs,hx.2⟩
    · exact hx.2.2 ⟨hs,hx.1⟩
    · exact hbc rfl
  have hcomp : TopCat.Presheaf.IsCompatible F.obj D t := by
    intro b c
    by_cases he : b = c
    · subst c; rfl
    · let := hz b c he
      exact Subsingleton.elim _ _
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' D U e hcover t hcomp
  exact ⟨a,ha true⟩
lemma finite_closed_support_flasque (F : X.Sheaf AddCommGrpCat.{0})
    (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x)) : F.IsFlasque where
  epi i := (AddCommGrpCat.epi_iff_surjective _).mpr
    (finite_closed_support_restriction_surjective F S hfin hclosed hsupp i.unop)
lemma finite_closed_support_global_germ_surjective
    (F : X.Sheaf AddCommGrpCat.{0}) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x)) (x : X) :
    Function.Surjective (F.presheaf.germ ⊤ x trivial) := by
  intro z
  obtain ⟨U,hx,s,hs⟩ := F.presheaf.exists_germ_eq z
  obtain ⟨t,ht⟩ := finite_closed_support_restriction_surjective F S hfin hclosed hsupp
    (homOfLE (le_top : U ≤ ⊤)) s
  refine ⟨t,?_⟩
  rw [← hs, ← ht, TopCat.Presheaf.germ_res_apply]
end
end PiExponentSeshadri.FiniteSupport
end OAI
end

-- 714 · FiniteSupportLocalIso
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}
public def openSectionModule (M : X.Modules) (U : X.Opens) : ModuleCat Γ(X,⊤) := by
  letI := Module.compHom Γ(M,U) (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  exact ModuleCat.of Γ(X,⊤) Γ(M,U)
public def openSectionRestriction (M : X.Modules) (U : X.Opens) :
    Γ(M,⊤) →ₗ[Γ(X,⊤)] openSectionModule M U where
  toFun := M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  map_add' := map_add _
  map_smul' := fun r s => M.map_smul _ r s
public def disjointSupportCoverEquiv (M : X.Modules) {ι : Type*} (D : ι → X.Opens)
    (hcover : ⊤ ≤ ⨆ i, D i)
    (hz : ∀ i j, i ≠ j → Subsingleton Γ(M,D i ⊓ D j)) :
    Γ(M,⊤) ≃ₗ[Γ(X,⊤)] ((i : ι) → openSectionModule M (D i)) := by
  let F : (X : TopCat).Sheaf AddCommGrpCat :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let f := LinearMap.pi (fun i => openSectionRestriction M (D i))
  apply LinearEquiv.ofBijective f
  constructor
  · intro s t h
    apply F.eq_of_locally_eq' D ⊤ (fun _ => homOfLE le_top) hcover s t
    intro i
    exact congrFun h i
  · intro s
    have hc : TopCat.Presheaf.IsCompatible F.obj D s := by
      intro i j
      by_cases h : i = j
      · subst j; rfl
      · let : Subsingleton (F.obj.obj (op (D i ⊓ D j))) := hz i j h
        exact Subsingleton.elim _ _
    obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' D ⊤ (fun _ => homOfLE le_top) hcover s hc
    exact ⟨t,funext ht⟩
public def openSectionIso (M N : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ N.restrict U.ι) :
    openSectionModule M U ≃ₗ[Γ(X,⊤)] openSectionModule N U := by
  let etop := ((Scheme.Modules.toPresheaf U.toScheme).mapIso e).app (op ⊤)
  let a := (M.restrictAppIso U.ι ⊤).symm ≪≫ etop ≪≫ N.restrictAppIso U.ι ⊤
  have E : openSectionModule M (U.ι ''ᵁ ⊤) ≃ₗ[Γ(X,⊤)]
      openSectionModule N (U.ι ''ᵁ ⊤) := by
    refine { toFun := fun x => a.hom x
             invFun := fun x => a.inv x
             left_inv := by intro s; exact ConcreteCategory.congr_hom a.hom_inv_id s
             right_inv := by intro s; exact ConcreteCategory.congr_hom a.inv_hom_id s
             map_add' := map_add _
             map_smul' := ?_ }
    intro r s
    change Γ(M,U.ι ''ᵁ ⊤) at s
    change (N.restrictAppIso U.ι ⊤).hom
        (e.hom.app ⊤ ((M.restrictAppIso U.ι ⊤).inv
          ((X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op r) • s))) =
      (X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op r) • a.hom s
    rw [Scheme.Modules.smul_restrictAppIso_inv_apply,e.hom.app_smul,
      Scheme.Modules.smul_restrictAppIso_hom_apply]
    simp only [← ConcreteCategory.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Opens.opensRange_ι]
  exact htop ▸ E
public def finiteSupportLocallyIsoGlobal (M N : X.Modules) (S : Set X)
    (hfin : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hM : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x))
    (hN : ∀ x ∉ S, Subsingleton (N.presheaf.stalk x))
    (hloc : ∀ x ∈ S, ∃ U : X.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ N.restrict U.ι)) :
    Γ(M,⊤) ≃ₗ[Γ(X,⊤)] Γ(N,⊤) := by
  classical
  choose U hx he using fun x : S => hloc x x.property
  let e : ∀ x : S, M.restrict (U x).ι ≅ N.restrict (U x).ι := fun x => (he x).some
  have hc : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact hfin.isClosed_biUnion hclosed
  have hcx (x : S) : IsClosed (S \ {x.val}) := by
    rw [← Set.biUnion_of_singleton (S \ {x.val})]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion (fun y hy => hclosed y hy.1)
  let V : S → X.Opens := fun x => U x ⊓ ⟨(S \ {x.val})ᶜ,(hcx x).isOpen_compl⟩
  let D : Option S → X.Opens := fun x => match x with
    | none => ⟨Sᶜ,hc.isOpen_compl⟩
    | some x => V x
  have hV (x : S) : x.val ∈ V x := ⟨hx x,fun h => h.2 rfl⟩
  have hcover : ⊤ ≤ ⨆ i, D i := by
    intro x _
    by_cases hs : x ∈ S
    · exact Opens.mem_iSup.mpr ⟨some ⟨x,hs⟩,hV ⟨x,hs⟩⟩
    · exact Opens.mem_iSup.mpr ⟨none,hs⟩
  have honly (x : X) (hs : x ∈ S) (i : Option S) (hi : x ∈ D i) :
      i = some ⟨x,hs⟩ := by
    cases i with
    | none => exact (hi hs).elim
    | some y =>
      congr 1
      apply Subtype.ext
      by_contra hne
      exact hi.2 ⟨hs,fun h => hne h.symm⟩
  have hz (P : X.Modules) (hP : ∀ x ∉ S, Subsingleton (P.presheaf.stalk x)) :
      ∀ i j, i ≠ j → Subsingleton Γ(P,D i ⊓ D j) := by
    intro i j hij
    apply FiniteSupport.sections_subsingleton_of_stalks
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj P)
    intro x hx
    apply hP
    intro hs
    exact hij ((honly x hs i hx.1).trans (honly x hs j hx.2).symm)
  have eD (i : Option S) : openSectionModule M (D i) ≃ₗ[Γ(X,⊤)] openSectionModule N (D i) := by
    cases i with
    | none =>
      letI : Subsingleton (openSectionModule M (D none)) := by
        change Subsingleton Γ(M,D none)
        exact FiniteSupport.sections_subsingleton_of_stalks
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) _ (fun x hx => hM x hx)
      letI : Subsingleton (openSectionModule N (D none)) := by
        change Subsingleton Γ(N,D none)
        exact FiniteSupport.sections_subsingleton_of_stalks
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) _ (fun x hx => hN x hx)
      exact LinearEquiv.ofSubsingleton _ _
    | some x =>
      let hVu : V x ≤ U x := inf_le_left
      let nest (P : X.Modules) : (P.restrict (U x).ι).restrict (X.homOfLE hVu) ≅ P.restrict (V x).ι :=
        ((Scheme.Modules.restrictFunctorComp (X.homOfLE hVu) (U x).ι).app P).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hVu)).app P
      exact openSectionIso M N (V x) ((nest M).symm ≪≫
        (Scheme.Modules.restrictFunctor (X.homOfLE hVu)).mapIso (e x) ≪≫ nest N)
  exact (disjointSupportCoverEquiv M D hcover (hz M hM)).trans
    ((LinearEquiv.piCongrRight eD).trans (disjointSupportCoverEquiv N D hcover (hz N hN)).symm)
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 715 · CurveNormalizationDegree
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}
lemma cokernel_stalk_subsingleton {M N : X.Modules} (s : M ⟶ N) (x : X)
    (hx : x ∈ isoOpen s) :
    Subsingleton ((cokernel s).presheaf.stalk x) := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf ⋙
    TopCat.Sheaf.forget AddCommGrpCat X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  let : F.PreservesZeroMorphisms := by
    constructor
    intro M N
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map (0 : M ⟶ N)).hom = 0
    rw [Functor.map_zero]
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map 0 = 0
    exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_zero _ _
  let : PreservesColimitsOfSize.{0,0} F := by
    refine @comp_preservesColimits _ _ _ _ _ _ _ _ ?_ ?_
    · exact PiExponentSeshadri.ModuleSheafExact.toSheafPreservesColimits X.ringCatSheaf
    · exact inferInstanceAs (PreservesColimitsOfSize.{0,0}
        (TopCat.Sheaf.forget AddCommGrpCat.{0} (X : TopCat) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x))
  obtain ⟨U,hx,hU⟩ := (mem_isoOpen_iff s x).mp hx
  let := hU
  let : IsIso (F.map s) := stalk_isIso_of_restrict s U.ι ⟨x,hx⟩
  have hz : IsZero (F.obj (cokernel s)) :=
    (isZero_cokernel_of_epi (F.map s)).of_iso (PreservesCokernel.iso F s)
  exact AddCommGrpCat.subsingleton_of_isZero hz
theorem finite_closed_complement [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (U : X.Opens) (hU : U ≠ ⊥) :
    ((U : Set X)ᶜ).Finite ∧ ∀ x ∉ U, IsClosed ({x} : Set X) := by
  have hproper : (U : Set X)ᶜ ≠ Set.univ := by
    intro he
    apply hU
    apply SetLike.coe_injective
    simpa using he
  refine ⟨proper_closed_finite_of_dimension_one hd U.isOpen.isClosed_compl hproper, ?_⟩
  intro x hx
  have hc : closure ({x} : Set X) ⊆ (U : Set X)ᶜ :=
    closure_minimal (Set.singleton_subset_iff.mpr hx) U.isOpen.isClosed_compl
  have hsub : (closure ({x} : Set X)).Subsingleton :=
    proper_irreducible_closed_subsingleton hd isClosed_closure
      isIrreducible_singleton.closure (fun he => hproper (Set.eq_univ_of_univ_subset (he ▸ hc)))
  have he : closure ({x} : Set X) = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact hsub hy (subset_closure (Set.mem_singleton x))
    · exact subset_closure
  exact he ▸ isClosed_closure
theorem stalk_subsingleton_of_localIso (M N : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (e : M.restrict U.ι ≅ N.restrict U.ι)
    [Subsingleton (N.presheaf.stalk x)] : Subsingleton (M.presheaf.stalk x) := by
  let a := (Scheme.Modules.restrictStalkNatIso U.ι ⟨x,hx⟩).app M
  let b := (Scheme.Modules.restrictStalkNatIso U.ι ⟨x,hx⟩).app N
  let d := (Scheme.Modules.toPresheaf U.toScheme ⋙
    TopCat.Presheaf.stalkFunctor Ab (⟨x,hx⟩ : U.toScheme)).mapIso e
  let c := a.symm ≪≫ d ≪≫ b
  constructor
  intro s t
  apply (ConcreteCategory.bijective_of_isIso c.hom).injective
  exact Subsingleton.elim (α := N.presheaf.stalk x) _ _
theorem tensor_stalk_subsingleton (M : X.Modules) (L : LineBundle X) (x : X)
    [Subsingleton (M.presheaf.stalk x)] :
    Subsingleton ((moduleTensor X M L.sheaf).presheaf.stalk x) := by
  obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
  exact stalk_subsingleton_of_localIso _ M x U hx
    ((moduleTensorRestrictFrame U L.sheaf e).app M)
theorem finite_support_euler (p : X ⟶ Spec (.of ℂ)) (M : X.Modules)
    (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x)) (d : ℕ) :
    eulerCharacteristic p d M =
      letI := Module.compHom Γ(M,⊤) (baseScalars p)
      (Module.finrank ℂ Γ(M,⊤) : ℤ) := by
  let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) :=
    PiExponentSeshadri.FiniteSupport.finite_closed_support_flasque _ S hfin hclosed hsupp
  unfold eulerCharacteristic
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, cohomologyDimension_zero]
  · intro n hn hn0
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    let : Subsingleton (cohomology M (j+1)) := ⟨fun x y =>
      (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf j M x).trans
        (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf j M y).symm⟩
    simp [cohomologyDimension, Module.finrank_zero_of_subsingleton]
  · simp
theorem finite_support_tensor_euler (p : X ⟶ Spec (.of ℂ)) (M : X.Modules)
    (L : LineBundle X) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x)) (d : ℕ) :
    eulerCharacteristic p d (moduleTensor X M L.sheaf) = eulerCharacteristic p d M := by
  have ht (x : X) (hx : x ∉ S) :
      Subsingleton ((moduleTensor X M L.sheaf).presheaf.stalk x) := by
    let := hsupp x hx
    exact tensor_stalk_subsingleton M L x
  let e := finiteSupportLocallyIsoGlobal (moduleTensor X M L.sheaf) M S hfin hclosed ht hsupp
    (fun x _ => by
      obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
      exact ⟨U,hx,⟨(moduleTensorRestrictFrame U L.sheaf e).app M⟩⟩)
  let := Module.compHom Γ(moduleTensor X M L.sheaf,⊤) (baseScalars p)
  let := Module.compHom Γ(M,⊤) (baseScalars p)
  let ec : Γ(moduleTensor X M L.sheaf,⊤) ≃ₗ[ℂ] Γ(M,⊤) :=
    { e.toAddEquiv with
      map_smul' := fun r x => e.map_smul (baseScalars p r) x }
  rw [finite_support_euler p _ S hfin hclosed ht,
    finite_support_euler p M S hfin hclosed hsupp]
  exact_mod_cast ec.finrank_eq
theorem cokernel_tensor_euler [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    {M N : X.Modules} (u : M ⟶ N) (hu : isoOpen u ≠ ⊥) (L : LineBundle X) (d : ℕ) :
    eulerCharacteristic p d (moduleTensor X (cokernel u) L.sheaf) =
      eulerCharacteristic p d (cokernel u) := by
  obtain ⟨hfin,hclosed⟩ := finite_closed_complement hd (isoOpen u) hu
  exact finite_support_tensor_euler p _ L (isoOpen u : Set X)ᶜ hfin hclosed
    (fun x hx => cokernel_stalk_subsingleton u x (not_not.mp hx)) d
end PiExponent.CurveNormalizationDegree
end
end OAI
end

-- 716 · CurveNormalizationEuler
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite PiExponentSeshadri.Geometry PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}
public def LowCohomologyFinite (p : X ⟶ Spec (.of ℂ)) (M : X.Modules) : Prop :=
  ∀ n ≤ 1, letI := Module.compHom (cohomology M n) (baseScalars p)
    FiniteDimensional ℂ (cohomology M n)
theorem lowCohomologyFinite_of_iso (p : X ⟶ Spec (.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (h : LowCohomologyFinite p N) :
    LowCohomologyFinite p M := by
  intro n hn
  let := Module.compHom (cohomology M n) (baseScalars p)
  let := Module.compHom (cohomology N n) (baseScalars p)
  let := h n hn
  exact Module.Finite.of_surjective (cohomologyIso p e n).symm.toLinearMap
    (cohomologyIso p e n).symm.surjective
theorem finite_support_positive_cohomology (M : X.Modules)
    (S : Set X) (hfin : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x)) (n : ℕ) :
    Subsingleton (cohomology M (n+1)) := by
  let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) :=
    PiExponentSeshadri.FiniteSupport.finite_closed_support_flasque _ S hfin hclosed hsupp
  exact ⟨fun x y =>
    (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf n M x).trans
      (PiExponentSeshadri.FlasqueCohomology.flasque_ext_zero X.ringCatSheaf n M y).symm⟩
private theorem finite_middle {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K U] [Module.Finite K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact h x
  exact Module.Finite.of_exact he g.surjective_rangeRestrict
theorem finite_supported_quotient (p : X ⟶ Spec (.of ℂ))
    (T : ShortComplex X.Modules) (hT : T.ShortExact)
    (h₁ : LowCohomologyFinite p T.X₁) (h₂ : LowCohomologyFinite p T.X₂)
    (S : Set X) (hfin : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (T.X₃.presheaf.stalk x)) :
    LowCohomologyFinite p T.X₃ := by
  intro n hn
  let := Module.compHom (cohomology T.X₃ n) (baseScalars p)
  cases n with
  | succ n =>
      let := finite_support_positive_cohomology T.X₃ S hfin hclosed hsupp n
      infer_instance
  | zero =>
      let := sheafComplexLinear p
      let : Module.Finite ℂ (Ext (structureSheaf X) T.X₂ 0) := by
        change @Module.Finite ℂ (cohomology T.X₂ 0) _ _ (complexExtModule p T.X₂ 0)
        rw [complexExtModule_eq]
        exact h₂ 0 (by omega)
      let : Module.Finite ℂ (Ext (structureSheaf X) T.X₁ (0+1)) := by
        change @Module.Finite ℂ (cohomology T.X₁ 1) _ _ (complexExtModule p T.X₁ 1)
        rw [complexExtModule_eq]
        exact h₁ 1 le_rfl
      have he := finite_middle
        (PiExponentSeshadri.Cohomology.cohomologyMap₂ (K := ℂ) (structureSheaf X) (S := T) 0)
        (PiExponentSeshadri.Cohomology.cohomologyBoundary (K := ℂ) (structureSheaf X) hT 0)
        (PiExponentSeshadri.Cohomology.cohomology_exact₃ (K := ℂ) (structureSheaf X) hT 0)
      change @Module.Finite ℂ (cohomology T.X₃ 0) _ _ (complexExtModule p T.X₃ 0) at he
      rw [complexExtModule_eq] at he
      exact he
theorem generic_extension_tensor_euler [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (B : X.Modules) (u : structureSheaf X ⟶ B) [Mono u]
    (hu : isoOpen u ≠ ⊥) (L : LineBundle X)
    (hO : LowCohomologyFinite p (structureSheaf X))
    (hB : LowCohomologyFinite p B) (hL : LowCohomologyFinite p L.sheaf)
    (hBL : LowCohomologyFinite p (moduleTensor X B L.sheaf))
    [Subsingleton (cohomology (structureSheaf X) 2)]
    [Subsingleton (cohomology L.sheaf 2)] :
    eulerCharacteristic p 1 (moduleTensor X B L.sheaf) - eulerCharacteristic p 1 B =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let T := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have hT : T.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel T (cokernelIsCokernel u) }
  let TL := T.map (moduleTensorRightFunctor L.sheaf)
  have hTL : TL.ShortExact := moduleTensorRightFunctor_shortExact L T hT
  let S : Set X := (isoOpen u : Set X)ᶜ
  obtain ⟨hfin,hclosed⟩ := finite_closed_complement hd (isoOpen u) hu
  have hsupp (x : X) (hx : x ∉ S) : Subsingleton ((cokernel u).presheaf.stalk x) :=
    cokernel_stalk_subsingleton u x (not_not.mp hx)
  have hsuppt (x : X) (hx : x ∉ S) :
      Subsingleton ((moduleTensor X (cokernel u) L.sheaf).presheaf.stalk x) := by
    let := hsupp x hx
    exact tensor_stalk_subsingleton _ L x
  have hOL := lowCohomologyFinite_of_iso p (moduleTensorUnit L.sheaf) hL
  have hQ := finite_supported_quotient p T hT hO hB S hfin hclosed hsupp
  have hQL := finite_supported_quotient p TL hTL hOL hBL S hfin hclosed hsuppt
  let : Subsingleton (cohomology (moduleTensor X (structureSheaf X) L.sheaf) 2) := by
    let := Module.compHom (cohomology (moduleTensor X (structureSheaf X) L.sheaf) 2) (baseScalars p)
    let := Module.compHom (cohomology L.sheaf 2) (baseScalars p)
    exact (cohomologyIso p (moduleTensorUnit L.sheaf) 2).injective.subsingleton
  let : Subsingleton (cohomology TL.X₁ (1+1)) := by
    change Subsingleton (cohomology (moduleTensor X (structureSheaf X) L.sheaf) 2)
    infer_instance
  have h₀ := eulerCharacteristic_add p hT 1 hO hB hQ
  have h₁ := eulerCharacteristic_add p hTL 1 hOL hBL hQL
  change eulerCharacteristic p 1 B = eulerCharacteristic p 1 (structureSheaf X) +
    eulerCharacteristic p 1 (cokernel u) at h₀
  change eulerCharacteristic p 1 (moduleTensor X B L.sheaf) =
    eulerCharacteristic p 1 (moduleTensor X (structureSheaf X) L.sheaf) +
    eulerCharacteristic p 1 (moduleTensor X (cokernel u) L.sheaf) at h₁
  rw [eulerCharacteristic_iso p (moduleTensorUnit L.sheaf),
    cokernel_tensor_euler p hd u hu L 1] at h₁
  omega
end PiExponent.CurveNormalizationDegree
end
end OAI
end

-- 717 · CurveStalkGluing
section
namespace OAI
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace PiExponent.CurveStalkGluing
universe u
variable {X Y S : Scheme.{u}} [IsIntegral X]
theorem specMap_stalkFunctionField_fromSpecStalk (x : X) :
    (Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ X.fromSpecStalk x) =
      X.fromSpecStalk (genericPoint X) := by
  change (Spec.map (X.presheaf.stalkSpecializes
    ((genericPoint_spec X).specializes trivial)) ≫ X.fromSpecStalk x) = _
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
theorem isDominant_fromSpecFunctionField :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  constructor
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  rw [← genericPoint_closure X]
  apply closure_mono
  rw [Set.singleton_subset_iff]
  exact ⟨IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X)), by simp⟩
theorem genericPoint_mem (U : X.Opens) (x : X) (hx : x ∈ U) :
    genericPoint X ∈ U :=
  (genericPoint_specializes x).mem_open U.isOpen hx
theorem specMap_stalkFunctionField_fromSpecStalkOfMem
    (U : X.Opens) (x : X) (hx : x ∈ U) :
    (Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        U.fromSpecStalkOfMem x hx) =
      U.fromSpecStalkOfMem (genericPoint X) (genericPoint_mem U x hx) := by
  apply (cancel_mono U.ι).mp
  simp only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    specMap_stalkFunctionField_fromSpecStalk]
theorem overlap_eq (sX : X ⟶ S) (sY : Y ⟶ S) [IsSeparated sY]
    (η : Spec X.functionField ⟶ Y) (U V : X.Opens)
    (hU : genericPoint X ∈ U) (hV : genericPoint X ∈ V)
    (f : U.toScheme ⟶ Y) (g : V.toScheme ⟶ Y)
    (hf : (f ≫ sY) = U.ι ≫ sX) (hg : (g ≫ sY) = V.ι ≫ sX)
    (hfη : (U.fromSpecStalkOfMem (genericPoint X) hU ≫ f) = η)
    (hgη : (V.fromSpecStalkOfMem (genericPoint X) hV ≫ g) = η) :
    (pullback.fst U.ι V.ι ≫ f) = pullback.snd U.ι V.ι ≫ g := by
  let a := U.fromSpecStalkOfMem (genericPoint X) hU
  let b := V.fromSpecStalkOfMem (genericPoint X) hV
  have hab : (a ≫ U.ι) = b ≫ V.ι := by simp [a, b]
  let k : Spec X.functionField ⟶ pullback U.ι V.ι := pullback.lift a b hab
  let q : pullback U.ι V.ι ⟶ X := pullback.fst U.ι V.ι ≫ U.ι
  have hkq : (k ≫ q) = X.fromSpecStalk (genericPoint X) := by
    dsimp only [k, q]
    rw [← Category.assoc, pullback.lift_fst]
    exact Scheme.Opens.fromSpecStalkOfMem_ι U _ hU
  have : IsReduced (pullback U.ι V.ι) := isReduced_of_isOpenImmersion q
  have : IsDominant (k ≫ q) := by
    rw [hkq]
    exact isDominant_fromSpecFunctionField
  have : IsDominant k := IsDominant.of_comp_of_isOpenImmersion k q
  have hover : ((pullback.fst U.ι V.ι ≫ f) ≫ sY) =
      (pullback.snd U.ι V.ι ≫ g) ≫ sY := by
    rw [Category.assoc, hf, Category.assoc, hg]
    exact pullback.condition_assoc (f := U.ι) (g := V.ι) sX
  have hgeneric : (k ≫ (pullback.fst U.ι V.ι ≫ f)) =
      k ≫ (pullback.snd U.ι V.ι ≫ g) := by
    dsimp only [k]
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    exact hfη.trans hgη.symm
  exact ext_of_isDominant_of_isSeparated sY hover k hgeneric
theorem exists_morphism_of_stalk_maps
    (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] [IsSeparated sY]
    (η : Spec X.functionField ⟶ Y)
    (H : ∀ x : X, ∃ φ : Spec (X.presheaf.stalk x) ⟶ Y,
      (φ ≫ sY) = (X.fromSpecStalk x ≫ sX) ∧
      (Spec.map (CommRingCat.ofHom
        (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ φ) = η) :
    ∃ g : X ⟶ Y, (g ≫ sY) = sX ∧ (X.fromSpecStalk (genericPoint X) ≫ g) = η := by
  classical
  choose φ hφover hφη using H
  have hspread (x : X) :=
    spread_out_of_isGermInjective' sX sY (φ x) (hφover x)
  choose U hx f hφ hf using hspread
  have hgen (x : X) : genericPoint X ∈ U x := genericPoint_mem (U x) x (hx x)
  have hfη (x : X) : ((U x).fromSpecStalkOfMem (genericPoint X) (hgen x) ≫ f x) = η := by
    rw [← specMap_stalkFunctionField_fromSpecStalkOfMem (U x) x (hx x),
      Category.assoc, ← hφ x]
    exact hφη x
  have hcover : IsOpenCover U := by
    change (⨆ x, U x) = ⊤
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  let 𝒰 := X.openCoverOfIsOpenCover U hcover
  have hcompat (x y : X) :
      (pullback.fst (U x).ι (U y).ι ≫ f x) =
        pullback.snd (U x).ι (U y).ι ≫ f y :=
    overlap_eq sX sY η (U x) (U y) (hgen x) (hgen y)
      (f x) (f y) (hf x) (hf y) (hfη x) (hfη y)
  let g : X ⟶ Y := 𝒰.glueMorphisms f hcompat
  have hg (x : X) : ((U x).ι ≫ g) = f x := 𝒰.ι_glueMorphisms f hcompat x
  refine ⟨g, ?_, ?_⟩
  · apply 𝒰.hom_ext
    intro x
    change X at x
    change ((U x).ι ≫ g ≫ sY) = (U x).ι ≫ sX
    rw [← Category.assoc, hg, hf]
  · let x : X := genericPoint X
    rw [← Scheme.Opens.fromSpecStalkOfMem_ι (U x) (genericPoint X) (hgen x),
      Category.assoc, hg]
    exact hfη x
end PiExponent.CurveStalkGluing
end OAI
end

-- 718 · BirationalOpenIso
section
namespace OAI
noncomputable section
namespace PiExponent.BirationalOpenIso
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
theorem exists_open_iso_of_generic_inverse (f : Y ⟶ X)
    [LocallyOfFiniteType f] [IsSeparated f]
    (e : Y.functionField ≃+* X.functionField)
    (he : (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) ≫ f) = X.fromSpecStalk (genericPoint X)) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ IsIso (f ∣_ U) := by
  let η : Spec X.functionField ⟶ Y :=
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y)
  have hηf : (η ≫ f) = X.fromSpecStalk (genericPoint X) ≫ 𝟙 X := by
    simpa only [η, Category.assoc, Category.comp_id] using! he
  obtain ⟨U, hU, g, hη, hg⟩ := spread_out_of_isGermInjective' (𝟙 X) f η hηf
  simp only [Category.comp_id] at hg
  let V : Y.Opens := f ⁻¹ᵁ U
  have hrange : Set.range g ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨g x, ?_⟩, rfl⟩
    change f (g x) ∈ U
    have hpoint := congrArg (fun k : U.toScheme ⟶ X => k x) hg
    change f (g x) = x.1 at hpoint
    rw [hpoint]
    exact x.2
  let s : U.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι g hrange
  have hs : (s ≫ V.ι) = g := IsOpenImmersion.lift_fac _ _ _
  have hsr : (s ≫ (f ∣_ U)) = 𝟙 U.toScheme := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hs, hg, Category.id_comp]
  let : IsDominant (Y.fromSpecStalk (genericPoint Y)) :=
    CurveStalkGluing.isDominant_fromSpecFunctionField
  have hηdom : IsDominant η := by
    let : IsIso (CommRingCat.ofHom e.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
    dsimp only [η]
    infer_instance
  have : IsDominant (U.fromSpecStalkOfMem (genericPoint X) hU ≫ g) := by
    rw [← hη]
    exact hηdom
  have : IsDominant g := IsDominant.of_comp (U.fromSpecStalkOfMem (genericPoint X) hU) g
  have : IsDominant (s ≫ V.ι) := by rw [hs]; infer_instance
  have : IsDominant s := IsDominant.of_comp_of_isOpenImmersion s V.ι
  have hbase : (((f ∣_ U) ≫ s) ≫ (f ∣_ U)) = (𝟙 V.toScheme) ≫ (f ∣_ U) := by
    rw [Category.assoc, hsr, Category.comp_id, Category.id_comp]
  have hdense : (s ≫ ((f ∣_ U) ≫ s)) = s ≫ 𝟙 V.toScheme := by
    rw [← Category.assoc, hsr, Category.id_comp, Category.comp_id]
  have hrs : ((f ∣_ U) ≫ s) = 𝟙 V.toScheme :=
    ext_of_isDominant_of_isSeparated (f ∣_ U) hbase s hdense
  exact ⟨U, hU, ⟨⟨s, hrs, hsr⟩⟩⟩
end PiExponent.BirationalOpenIso
end
end OAI
end

-- 719 · CurveFinitePushforwardCoherent
section
namespace OAI
namespace PiExponent.CurveFinitePushforwardCoherent
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CoherentAffineFinite FiniteGlobalPresentation ClosedPushforwardAffine
variable {X Y : Scheme.{0}}
private def presentationOfIso_m719 (X : Scheme.{0})
    {M N : SheafOfModules X.ringCatSheaf} (e : M ≅ N)
    (P : M.Presentation) : N.Presentation := by
  let : IsIso e.hom := e.isIso_hom
  exact P.ofIsIso e.hom
theorem affine_pushforward_sections_finite [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    (hM : LocallyFinitelyGenerated M) :
    Module.Finite Γ(Y,⊤) Γ((Scheme.Modules.pushforward f).obj M,⊤) := by
  have hfin : Module.Finite Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens)) := by
    simpa only [Scheme.Hom.preimage_top] using! affine_sections_finite_of_localGenerators M hM
  let σ : Γ(Y,⊤) →+* Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) := (f.app ⊤).hom
  let : Algebra Γ(Y,⊤) Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) := σ.toAlgebra
  let : Module.Finite Γ(Y,⊤) Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) :=
    f.finite_app ⊤ (isAffineOpen_top Y)
  let : Module Γ(Y,⊤) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens)) := Module.compHom _ σ
  let : IsScalarTower Γ(Y,⊤) Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens)) :=
    IsScalarTower.of_compHom _ _ _
  have h := Module.Finite.trans (R := Γ(Y,⊤))
    Γ(X,f ⁻¹ᵁ (⊤ : Y.Opens)) Γ(M,f ⁻¹ᵁ (⊤ : Y.Opens))
  exact h
theorem affine_pushforward_exists_finitePresentation [IsAffine X] [IsAffine Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] (hM : LocallyFinitelyGenerated M) :
    ∃ P : ((Scheme.Modules.pushforward f).obj M).Presentation, P.IsFinite := by
  have := affine_pushforward_quasicoherent f M
  have := affine_pushforward_sections_finite f M hM
  exact affine_exists_finitePresentation_of_sections ((Scheme.Modules.pushforward f).obj M)
public instance pushforward_isFinitePresentation (f : X ⟶ Y) [IsFinite f]
    [IsLocallyNoetherian Y] (M : X.Modules) [M.IsFinitePresentation] :
    ((Scheme.Modules.pushforward f).obj M).IsFinitePresentation := by
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  apply isFinitePresentation_of_affine_presentations
  intro U
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine (f ⁻¹ᵁ U.1).toScheme := U.2.preimage f
  have hM := (locallyFinitelyGenerated_of_finitePresentation M).restrict (f ⁻¹ᵁ U.1).ι
  let : (M.restrict (f ⁻¹ᵁ U.1).ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor (f ⁻¹ᵁ U.1).ι M
  obtain ⟨P,hP⟩ := affine_pushforward_exists_finitePresentation (f ∣_ U.1)
    (M.restrict (f ⁻¹ᵁ U.1).ι) hM
  exact ⟨presentationOfIso_m719 U.1.toScheme
    (PiExponentSeshadri.OpenBaseChange.iso f U.1 M).symm P,
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩
end
end PiExponent.CurveFinitePushforwardCoherent
end OAI
end

-- 720 · CurveNormalizationUnit
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.SectionOpens
variable {X Y : Scheme.{0}}
public def unitMap (f : Y ⟶ X) : structureSheaf X ⟶
    (Scheme.Modules.pushforward f).obj (structureSheaf Y) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
theorem unitMap_mono (f : Y ⟶ X) [IsReduced X] [QuasiCompact f] [IsDominant f] :
    Mono (unitMap f) := by
  let : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  have h : Mono (unitMap f).val := by
    apply PresheafOfModules.mono_of_injective
    intro U
    exact f.app_injective U.unop
  exact (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map h
theorem dominant_of_iso_restrict [IsIntegral X] (f : Y ⟶ X)
    (U : X.Opens) (hU : U ≠ ⊥) [IsIso (f ∣_ U)] : IsDominant f := by
  have hne : (U : Set X).Nonempty := by
    by_contra hn
    apply hU
    apply SetLike.coe_injective
    exact Set.not_nonempty_iff_eq_empty.mp hn
  let : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hne)
  have : IsDominant ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact IsDominant.of_comp (f ⁻¹ᵁ U).ι f
theorem unitMap_restrict_isIso (f : Y ⟶ X) (U : X.Opens) [IsIso (f ∣_ U)] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (unitMap f)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have h := morphismRestrict_app f U V
  have hiso : IsIso ((f ∣_ U).app V) := by infer_instance
  have : IsIso (f.app (U.ι ''ᵁ V) ≫
      Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V)).op) := by
    rw [← h]
    exact hiso
  have : IsIso (f.app (U.ι ''ᵁ V)) :=
    (isIso_comp_right_iff (f.app (U.ι ''ᵁ V))
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V)).op)).mp inferInstance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (f.app (U.ι ''ᵁ V))
theorem unitMap_isoOpen_ne_bot (f : Y ⟶ X) (U : X.Opens)
    (hU : U ≠ ⊥) [IsIso (f ∣_ U)] : isoOpen (unitMap f) ≠ ⊥ := by
  have hle : U ≤ isoOpen (unitMap f) := by
    intro x hx
    exact (mem_isoOpen_iff _ x).mpr ⟨U,hx,unitMap_restrict_isIso f U⟩
  intro h
  exact hU (le_antisymm (h ▸ hle) bot_le)
public def pushforwardPullbackIso (f : Y ⟶ X) (L : LineBundle X) :
    moduleTensor X ((Scheme.Modules.pushforward f).obj (structureSheaf Y)) L.sheaf ≅
      (Scheme.Modules.pushforward f).obj (L.pullback f).sheaf :=
  ProjectionFormula.iso f (structureSheaf Y) L ≪≫
    (Scheme.Modules.pushforward f).mapIso (moduleTensorUnit (L.pullback f).sheaf)
end PiExponent.CurveNormalizationDegree
end
end OAI
end

-- 721 · CurveNormalizationInvariance
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}
theorem lowCohomologyFinite_pushforward (f : Y ⟶ X) [IsFinite f]
    [IsNoetherian X] [IsNoetherian Y] (p : X ⟶ Spec (.of ℂ))
    (M : Y.Modules) [M.IsFinitePresentation]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (hM : LowCohomologyFinite (f ≫ p) M) :
    LowCohomologyFinite p ((Scheme.Modules.pushforward f).obj M) := by
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  let : ((Scheme.Modules.pushforward f).obj M).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj M)).choose.isQuasicoherent
  intro n hn
  apply CurveFinitePushforwardCohomology.finiteDimensional_pushforward
    f (baseScalars p) M U V hU hV hcover n hn
  have hm := hM n hn
  rw [CurveFinitePushforwardCohomology.baseScalars_comp] at hm
  exact hm
theorem pullback_euler_degree_of_open_iso [IsIntegral X]
    [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) [IsFinite f]
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (W : X.Opens) (hW : W ≠ ⊥) [IsIso (f ∣_ W)]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (L : LineBundle X)
    (hO : LowCohomologyFinite p (structureSheaf X))
    (hL : LowCohomologyFinite p L.sheaf)
    (hOY : LowCohomologyFinite (f ≫ p) (structureSheaf Y))
    (hLY : LowCohomologyFinite (f ≫ p) (L.pullback f).sheaf)
    [Subsingleton (cohomology (structureSheaf X) 2)]
    [Subsingleton (cohomology L.sheaf 2)] :
    eulerCharacteristic (f ≫ p) 1 (L.pullback f).sheaf -
        eulerCharacteristic (f ≫ p) 1 (structureSheaf Y) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let : IsDominant f := dominant_of_iso_restrict f W hW
  let : Mono (unitMap f) := unitMap_mono f
  let : (structureSheaf Y).IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  let : (L.pullback f).sheaf.IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation (L.pullback f)
  let : (structureSheaf Y).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (structureSheaf Y)).choose.isQuasicoherent
  let : ((Scheme.Modules.pushforward f).obj (structureSheaf Y)).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj (structureSheaf Y))).choose.isQuasicoherent
  let : ((Scheme.Modules.pushforward f).obj (L.pullback f).sheaf).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj (L.pullback f).sheaf)).choose.isQuasicoherent
  have hB := lowCohomologyFinite_pushforward f p (structureSheaf Y) U V hU hV hcover hOY
  have hPL := lowCohomologyFinite_pushforward f p (L.pullback f).sheaf U V hU hV hcover hLY
  have hBL := lowCohomologyFinite_of_iso p (pushforwardPullbackIso f L) hPL
  have h := generic_extension_tensor_euler p hd
    ((Scheme.Modules.pushforward f).obj (structureSheaf Y)) (unitMap f)
    (unitMap_isoOpen_ne_bot f W hW) L hO hB hL hBL
  rw [eulerCharacteristic_iso p (pushforwardPullbackIso f L)] at h
  rw [CurveFinitePushforwardCohomology.euler_one_pushforward f p
    (L.pullback f).sheaf U V hU hV hcover,
    CurveFinitePushforwardCohomology.euler_one_pushforward f p
      (structureSheaf Y) U V hU hV hcover] at h
  exact h
theorem pullback_euler_degree [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) [IsFinite f]
    (e : Y.functionField ≃+* X.functionField)
    (he : (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) ≫ f) = X.fromSpecStalk (genericPoint X))
    (p : X ⟶ Spec (.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (L : LineBundle X)
    (hO : LowCohomologyFinite p (structureSheaf X))
    (hL : LowCohomologyFinite p L.sheaf)
    (hOY : LowCohomologyFinite (f ≫ p) (structureSheaf Y))
    (hLY : LowCohomologyFinite (f ≫ p) (L.pullback f).sheaf)
    [Subsingleton (cohomology (structureSheaf X) 2)]
    [Subsingleton (cohomology L.sheaf 2)] :
    eulerCharacteristic (f ≫ p) 1 (L.pullback f).sheaf -
        eulerCharacteristic (f ≫ p) 1 (structureSheaf Y) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  obtain ⟨W,hW,hiso⟩ := BirationalOpenIso.exists_open_iso_of_generic_inverse f e he
  let := hiso
  have hw : W ≠ ⊥ := by
    intro hw
    simp only [hw, TopologicalSpace.Opens.mem_bot] at hW
  exact pullback_euler_degree_of_open_iso f p hd W hw U V hU hV hcover L hO hL hOY hLY
end PiExponent.CurveNormalizationDegree
end
end OAI
end

-- 722 · CurveGeometricFunctionField
section
namespace OAI
noncomputable section
namespace PiExponent.CurveGeometricFunctionField
open CategoryTheory AlgebraicGeometry
variable (k A E : Type*) [Field k] [CommRing A] [IsDomain A] [Field E]
  [Algebra k A] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
  [IsFractionRing A E]
omit [IsDomain A] in
theorem fractionField_essFiniteType [Algebra.FiniteType k A] :
    Algebra.EssFiniteType k E := by
  let : Algebra.EssFiniteType A E :=
    Algebra.EssFiniteType.of_isLocalization E (nonZeroDivisors A)
  exact Algebra.EssFiniteType.comp k A E
theorem fractionField_trdeg_eq_one [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 1) : Algebra.trdeg k E = 1 := by
  let : FaithfulSMul A E :=
    (faithfulSMul_iff_algebraMap_injective A E).mpr (IsFractionRing.injective A E)
  have hd : (Algebra.trdeg k A).toNat = 1 := by
    rw [PiExponentJets.W24.finiteType_domain_krullDim_eq_trdeg k A] at hdim
    exact_mod_cast hdim
  have he := PiExponentJets.W24.localization_trdeg_toNat_eq k A E
    (nonZeroDivisors A)
  exact Cardinal.toNat_eq_one.mp (he.symm.trans hd)
public def coordinates {ι : Type*} (φ : MvPolynomial ι k →ₐ[k] A) : ι → E :=
  fun i => algebraMap A E (φ (MvPolynomial.X i))
omit [IsDomain A] in
theorem adjoin_coordinates_eq_top {ι : Type*}
    (φ : MvPolynomial ι k →ₐ[k] A) (hφ : Function.Surjective φ) :
    IntermediateField.adjoin k (Set.range (coordinates k A E φ)) = ⊤ := by
  let x := coordinates k A E φ
  let K := IntermediateField.adjoin k (Set.range x)
  have hψ : (IsScalarTower.toAlgHom k A E).comp φ = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [x, coordinates]
  have hmem (a : A) : algebraMap A E a ∈ K := by
    obtain ⟨p, rfl⟩ := hφ a
    apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
    rw [← MvPolynomial.aeval_range]
    refine ⟨p, ?_⟩
    exact (congrArg (fun f : MvPolynomial ι k →ₐ[k] E => f p) hψ).symm
  apply top_le_iff.mp
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
  exact K.div_mem (hmem a) (hmem b)
theorem of_surjective_coordinates {ι : Type*} [Finite ι]
    (φ : MvPolynomial ι k →ₐ[k] A) (hφ : Function.Surjective φ)
    (hdim : ringKrullDim A = 1) :
    Algebra.EssFiniteType k E ∧ Algebra.trdeg k E = 1 ∧
      IntermediateField.adjoin k (Set.range (coordinates k A E φ)) = ⊤ := by
  let : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective φ hφ
  exact ⟨fractionField_essFiniteType k A E,
    fractionField_trdeg_eq_one k A E hdim, adjoin_coordinates_eq_top k A E φ hφ⟩
theorem finite_over_every_parameter [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 1) :
    ∀ f : E, Transcendental k f →
      FiniteDimensional (IntermediateField.adjoin k {f}) E := by
  let := fractionField_essFiniteType k A E
  exact CurveParameterFinite.finite_over_every_parameter k E
    (fractionField_trdeg_eq_one k A E hdim)
omit [IsDomain A] in
theorem ringKrullDim_eq_one_of_affine_iso
    (X : Scheme) (e : X ≅ Spec (.of A)) (hdim : topologicalKrullDim X = 1) :
    ringKrullDim A = 1 := by
  have h := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  change topologicalKrullDim X = topologicalKrullDim (PrimeSpectrum A) at h
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h
  exact h.symm.trans hdim
theorem of_affine_curve {ι : Type*} [Finite ι]
    (X : Scheme) (e : X ≅ Spec (.of A)) (hdim : topologicalKrullDim X = 1)
    (φ : MvPolynomial ι k →ₐ[k] A) (hφ : Function.Surjective φ) :
    Algebra.EssFiniteType k E ∧ Algebra.trdeg k E = 1 ∧
      IntermediateField.adjoin k (Set.range (coordinates k A E φ)) = ⊤ :=
  of_surjective_coordinates k A E φ hφ
    (ringKrullDim_eq_one_of_affine_iso A X e hdim)
noncomputable local instance intrinsicSectionAlgebra (X : Scheme) [IsIntegral X] :
    Algebra Γ(X, ⊤) X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact (X.germToFunctionField ⊤).hom.toAlgebra
public noncomputable abbrev intrinsicFunctionFieldAlgebra (k : Type*) [Field k]
    (X : Scheme) [IsIntegral X] [Algebra k Γ(X, ⊤)] :
    Algebra k X.functionField :=
  ((algebraMap Γ(X, ⊤) X.functionField).comp (algebraMap k Γ(X, ⊤))).toAlgebra
theorem intrinsic_functionField (k : Type*) [Field k]
    (X : Scheme) [IsIntegral X] [IsAffine X] [Algebra k Γ(X, ⊤)]
    {ι : Type*} [Finite ι] (hdim : topologicalKrullDim X = 1)
    (φ : MvPolynomial ι k →ₐ[k] Γ(X, ⊤)) (hφ : Function.Surjective φ) :
    letI : Algebra k X.functionField := intrinsicFunctionFieldAlgebra k X
    Algebra.EssFiniteType k X.functionField ∧ Algebra.trdeg k X.functionField = 1 ∧
      IntermediateField.adjoin k
        (Set.range (coordinates k Γ(X, ⊤) X.functionField φ)) = ⊤ := by
  let : Algebra k X.functionField := intrinsicFunctionFieldAlgebra k X
  let : IsScalarTower k Γ(X, ⊤) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let : IsFractionRing Γ(X, ⊤) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X (⊤ : X.Opens) (isAffineOpen_top X)
  exact of_affine_curve k Γ(X, ⊤) X.functionField X X.isoSpec hdim φ hφ
end PiExponent.CurveGeometricFunctionField
end
end OAI
end

-- 723 · CurveGlobalMonomial
section
namespace OAI
noncomputable section
universe u
namespace PiExponent.CurveGlobalMonomial
open AlgebraicGeometry CategoryTheory
open CurveNormalizationModel CurveProperExtension CurveMonomialMap WeightedCompactification
theorem exists_extension
    {X Y S : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (hDVR : ∀ x : X, x ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk x))
    (η : Spec X.functionField ⟶ Y)
    (hη : (η ≫ sY) = X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ g : X ⟶ Y, (g ≫ sY) = sX ∧ (X.fromSpecStalk (genericPoint X) ≫ g) = η :=
  CurveStalkGluing.exists_morphism_of_stalk_maps sX sY η
    (exists_stalk_map sX sY hDVR η hη)
theorem exists_parameterCurve_extension
    {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (CommRingCat.of F)) [IsProper sY]
    (ηE : Spec (CommRingCat.of E) ⟶ Y)
    (hηE : (ηE ≫ sY) = Spec.map (CommRingCat.ofHom (algebraMap F E))) :
    ∃ g : parameterCurve f hf ⟶ Y,
      (g ≫ sY) = parameterCurveStructureMap f hf ∧ (parameterCurveGenericPoint f hf ≫ g) = ηE := by
  let e := parameterCurveFunctionFieldEquiv f hf
  let eSpec : Spec (CommRingCat.of E) ≅ Spec (parameterCurve f hf).functionField :=
    Scheme.Spec.mapIso e.toCommRingCatIso.op
  let η := eSpec.inv ≫ ηE
  have hη : (η ≫ sY) = (parameterCurve f hf).fromSpecStalk
      (genericPoint (parameterCurve f hf)) ≫ parameterCurveStructureMap f hf := by
    apply (cancel_epi eSpec.hom).mp
    change (eSpec.hom ≫ (eSpec.inv ≫ ηE) ≫ sY) = _
    rw [← Category.assoc, eSpec.hom_inv_id_assoc, hηE]
    exact (parameterCurveGenericPoint_over_base f hf).symm
  obtain ⟨g, hbase, hgeneric⟩ := exists_extension (parameterCurveStructureMap f hf) sY
    (parameterCurve_stalkDVR f hf) η hη
  refine ⟨g, hbase, ?_⟩
  change ((eSpec.hom ≫ (parameterCurve f hf).fromSpecStalk
    (genericPoint (parameterCurve f hf))) ≫ g) = ηE
  rw [Category.assoc, hgeneric]
  exact eSpec.hom_inv_id_assoc ηE
theorem exists_globalMonomialMap
    {F E ι σ : Type u} [Field F] [CharZero F] [Field E] [Algebra F E] [Finite σ]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (x : ι → E) :
    ∃ g : parameterCurve f hf ⟶ Proj (imageGrade (R := F) a),
      (g ≫ projection a) = parameterCurveStructureMap f hf ∧
      (parameterCurveGenericPoint f hf ≫ g) = genericMonomialMap a z hz coordinate hcoordinate x :=
  exists_parameterCurve_extension f hf (projection a)
    (genericMonomialMap a z hz coordinate hcoordinate x)
    (genericMonomialMap_over_base a z hz coordinate hcoordinate x)
end PiExponent.CurveGlobalMonomial
end
end OAI
end

-- 724 · CurveNormalizationMorphism
section
namespace OAI
noncomputable section
universe u
namespace PiExponent.CurveNormalizationMorphism
open AlgebraicGeometry CategoryTheory
open CurveNormalizationModel
public noncomputable abbrev structureFieldAlgebra
    {F : Type u} [Field F] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) : Algebra F X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom.toAlgebra
theorem genericPoint_over_structure
    {F : Type u} [Field F] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) :
    letI := structureFieldAlgebra p
    (X.fromSpecStalk (genericPoint X) ≫ p) =
      Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)) := by
  let := structureFieldAlgebra p
  exact (Spec.map_preimage _).symm
theorem genericPoint_over_section_coefficients
    {F : Type u} [Field F] {X : Scheme.{u}} [IsIntegral X]
    [Algebra F Γ(X, ⊤)] :
    letI := CurveGeometricFunctionField.intrinsicFunctionFieldAlgebra F X
    (X.fromSpecStalk (genericPoint X) ≫
      (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap F Γ(X, ⊤))))) =
        Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)) := by
  let := CurveGeometricFunctionField.intrinsicFunctionFieldAlgebra F X
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
  rfl
theorem isDominant_of_generic_identity
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : Y ⟶ X) (e : Y.functionField ≃+* X.functionField)
    (he : (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) ≫ g) = X.fromSpecStalk (genericPoint X)) :
    IsDominant g := by
  have : IsDominant ((Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y)) ≫ g) := by
    rw [Category.assoc, he]
    exact CurveStalkGluing.isDominant_fromSpecFunctionField
  exact IsDominant.of_comp (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Y.fromSpecStalk (genericPoint Y)) g
theorem nontrivial_of_dimension_one (X : Scheme.{u})
    (hdim : topologicalKrullDim X = 1) : Nontrivial X := by
  classical
  by_contra h
  have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
  have hzero := topologicalKrullDim_zero_of_discreteTopology X
  rw [hdim] at hzero
  norm_num at hzero
theorem exists_model_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X] [Algebra F X.functionField]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p]
    (hp : (X.fromSpecStalk (genericPoint X) ≫ p) =
      Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)))
    (f : X.functionField) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField] :
    ∃ g : parameterCurve f hf ⟶ X,
      (g ≫ p) = parameterCurveStructureMap f hf ∧
      (parameterCurveGenericPoint f hf ≫ g) = X.fromSpecStalk (genericPoint X) ∧
      IsProper g ∧ IsDominant g := by
  obtain ⟨g, hover, hgeneric⟩ := CurveGlobalMonomial.exists_parameterCurve_extension
    f hf p (X.fromSpecStalk (genericPoint X)) hp
  have : IsProper (g ≫ p) := by
    rw [hover]
    infer_instance
  have : IsProper g := IsProper.of_comp g p
  have : IsDominant g := isDominant_of_generic_identity g
    (parameterCurveFunctionFieldEquiv f hf) (by
      simpa only [parameterCurveGenericPoint, Category.assoc] using hgeneric)
  exact ⟨g, hover, hgeneric, inferInstance, inferInstance⟩
theorem exists_intrinsic_model_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p] :
    letI := structureFieldAlgebra p
    ∀ (f : X.functionField) (hf : Transcendental F f),
      ∀ [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField],
      ∃ g : parameterCurve f hf ⟶ X,
        (g ≫ p) = parameterCurveStructureMap f hf ∧
        (parameterCurveGenericPoint f hf ≫ g) = X.fromSpecStalk (genericPoint X) ∧
        IsProper g ∧ IsDominant g := by
  let := structureFieldAlgebra p
  intro f hf hfinite
  exact exists_model_morphism p (genericPoint_over_structure p) f hf
theorem exists_finite_model_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X] [Nontrivial X] [Algebra F X.functionField]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p]
    (hp : (X.fromSpecStalk (genericPoint X) ≫ p) =
      Spec.map (CommRingCat.ofHom (algebraMap F X.functionField)))
    (f : X.functionField) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField] :
    ∃ g : parameterCurve f hf ⟶ X,
      (g ≫ p) = parameterCurveStructureMap f hf ∧
      (parameterCurveGenericPoint f hf ≫ g) = X.fromSpecStalk (genericPoint X) ∧
      IsFinite g ∧ ∃ U : X.Opens, genericPoint X ∈ U ∧ IsIso (g ∣_ U) := by
  obtain ⟨g, hover, hgeneric, hproper, hdominant⟩ := exists_model_morphism p hp f hf
  have : IsProper g := hproper
  have : IsDominant g := hdominant
  have hfinite : IsFinite g := CurveMorphismFinite.isFinite_of_proper_dominant g
    (parameterCurve_dimension_le_one f hf)
  obtain ⟨U, hU, hUiso⟩ := BirationalOpenIso.exists_open_iso_of_generic_inverse g
    (parameterCurveFunctionFieldEquiv f hf) (by
      simpa only [parameterCurveGenericPoint, Category.assoc] using hgeneric)
  exact ⟨g, hover, hgeneric, hfinite, U, hU, hUiso⟩
theorem exists_intrinsic_normalization_morphism
    {F : Type u} [Field F] [CharZero F]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of F)) [IsProper p]
    (hdim : topologicalKrullDim X = 1) :
    letI := structureFieldAlgebra p
    ∀ (f : X.functionField) (hf : Transcendental F f),
      ∀ [FiniteDimensional (IntermediateField.adjoin F {f}) X.functionField],
      ∃ g : parameterCurve f hf ⟶ X,
        (g ≫ p) = parameterCurveStructureMap f hf ∧
        (parameterCurveGenericPoint f hf ≫ g) = X.fromSpecStalk (genericPoint X) ∧
        IsFinite g ∧ ∃ U : X.Opens, genericPoint X ∈ U ∧ IsIso (g ∣_ U) := by
  let := structureFieldAlgebra p
  intro f hf hfinite
  have : Nontrivial X := nontrivial_of_dimension_one X hdim
  exact exists_finite_model_morphism p (genericPoint_over_structure p) f hf
end PiExponent.CurveNormalizationMorphism
end
end OAI
end

-- 725 · ProjectiveCurveTwoAffine
section
namespace OAI
namespace PiExponent.ProjectiveCurveTwoAffine
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open PiExponentSeshadri.Projective PiExponentSeshadri.Geometry
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] [Fintype σ]
public def linearEquation (v : σ → K) : MvPolynomial σ K := ∑ i, C (v i) * X i
theorem linearEquation_homogeneous (v : σ → K) :
    linearEquation v ∈ PolyGrade K σ 1 :=
  IsHomogeneous.sum _ _ _ (fun _i _ => isHomogeneous_C_mul_X _ _)
public def linearEquationLinear : (σ → K) →ₗ[K] MvPolynomial σ K where
  toFun := linearEquation
  map_add' v w := by simp [linearEquation, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp [linearEquation, Algebra.smul_def, Finset.mul_sum, mul_assoc]
theorem linearEquation_single_one [DecidableEq σ] (i : σ) :
    linearEquation (Pi.single i (1 : K)) = X i := by
  classical
  simp [linearEquation, Pi.single_apply, apply_ite, ite_mul]
theorem exists_hyperplane_avoiding {K σ ι : Type} [Field K] [Infinite K]
    [Fintype σ] [Finite ι] (x : ι → Proj (PolyGrade K σ)) :
    ∃ v : σ → K, ∀ i, x i ∈ Proj.basicOpen (PolyGrade K σ) (linearEquation v) := by
  classical
  let bad (i : ι) : Submodule K (σ → K) :=
    ((x i).asHomogeneousIdeal.toIdeal.restrictScalars K).comap
      (linearEquationLinear (K := K) (σ := σ))
  have hbad (i : ι) : bad i ≠ ⊤ := by
    intro h
    have hx : x i ∈ ⨆ j : σ, Proj.basicOpen (PolyGrade K σ) (X j) := by
      rw [standardChart_cover]
      trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    have hm : Pi.single j (1 : K) ∈ bad i := h ▸ Submodule.mem_top
    change linearEquation (Pi.single j (1 : K)) ∈ (x i).asHomogeneousIdeal at hm
    rw [linearEquation_single_one] at hm
    exact hj hm
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  exact ⟨v, hv⟩
theorem two_affine_cover_of_affine_projective_map
    {K σ : Type} [Field K] [Infinite K] [Fintype σ]
    {Y : Scheme.{0}} [IsIntegral Y] [NoetherianSpace Y]
    (j : Y ⟶ Proj (PolyGrade K σ)) [IsAffineHom j]
    (hd : topologicalKrullDim Y ≤ 1) :
    ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  classical
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have hy : j y ∈ ⨆ i : σ, Proj.basicOpen (PolyGrade K σ) (X i) := by
    rw [standardChart_cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  let U := j ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (X i)
  have hU : IsAffineOpen U := (standardChart_isAffineOpen i).preimage j
  let Z : Set Y := (U : Set Y)ᶜ
  have hZ : Z.Finite := proper_closed_finite_of_dimension_one hd U.isOpen.isClosed_compl (by
    intro h
    have hyZ : y ∈ Z := h ▸ Set.mem_univ y
    exact hyZ hi)
  let : Finite Z := hZ.to_subtype
  obtain ⟨v, hv⟩ := exists_hyperplane_avoiding (fun z : Z => j z.val)
  let V := j ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (linearEquation v)
  have hV : IsAffineOpen V :=
    (Proj.isAffineOpen_basicOpen _ _ (linearEquation_homogeneous v) (by decide)).preimage j
  refine ⟨U, V, hU, hV, top_unique ?_⟩
  intro z _
  by_cases hz : z ∈ U
  · exact Or.inl hz
  · exact Or.inr (hv ⟨z, hz⟩)
theorem two_affine_cover_of_closed_embedding
    {K σ : Type} [Field K] [Infinite K] [Fintype σ]
    {Y : Scheme.{0}} [IsIntegral Y] [IsNoetherian Y]
    (j : Y ⟶ Proj (PolyGrade K σ)) [IsClosedImmersion j]
    (hd : topologicalKrullDim Y ≤ 1) :
    ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ :=
  two_affine_cover_of_affine_projective_map j hd
end
end PiExponent.ProjectiveCurveTwoAffine
end OAI
end

-- 726 · CurveNormalizationProjective
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open CurveNormalizationModel
variable {X : Scheme.{0}} [IsIntegral X]
variable {σ : Type} [Finite σ] [Nonempty σ]
variable {E : Type} [Field E] [Algebra ℂ E]
theorem parameterCurve_pullback_euler_degree
    (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    (j : X ⟶ ProjectiveO1.projectiveSpace ℂ σ) [IsClosedImmersion j]
    (hj : (j ≫ polynomialProjectiveProjection ℂ σ) = p)
    (hd : topologicalKrullDim X ≤ 1)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ X) [IsFinite g]
    (hg : (g ≫ p) = parameterCurveStructureMap f hf)
    (W : X.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)] (L : LineBundle X) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pullback g).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let : Fintype σ := Fintype.ofFinite σ
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  let : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from p]
    infer_instance
  let : (structureSheaf X).IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  let : (structureSheaf X).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (structureSheaf X)).choose.isQuasicoherent
  let : L.sheaf.IsFinitePresentation :=
    GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  obtain ⟨U,V,hU,hV,hcover⟩ :=
    ProjectiveCurveTwoAffine.two_affine_cover_of_closed_embedding j hd
  let : Subsingleton (cohomology (structureSheaf X) 2) :=
    CurveTwoAffineVanishing.cohomology_subsingleton U V hU hV hcover _ 2 le_rfl
  let : Subsingleton (cohomology L.sheaf 2) :=
    CurveTwoAffineVanishing.cohomology_subsingleton U V hU hV hcover _ 2 le_rfl
  have hO : LowCohomologyFinite p (structureSheaf X) := fun n _ =>
    ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p j hj _ n
  have hL : LowCohomologyFinite p L.sheaf := fun n _ =>
    ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p j hj _ n
  have hOY : LowCohomologyFinite (g ≫ p) (structureSheaf (parameterCurve f hf)) := by
    rw [hg]
    exact parameterCurve_finiteLineCohomology f hf ((parameterCurvePolarization f hf).pow 0)
  have hLY : LowCohomologyFinite (g ≫ p) (L.pullback g).sheaf := by
    rw [hg]
    exact parameterCurve_finiteLineCohomology f hf (L.pullback g)
  simpa only [hg] using
    pullback_euler_degree_of_open_iso g p hd W hW U V hU hV hcover L hO hL hOY hLY
theorem parameterCurve_pullback_euler_degree_of_ample
    (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (hd : topologicalKrullDim X ≤ 1)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ X) [IsFinite g]
    (hg : (g ≫ p) = parameterCurveStructureMap f hf)
    (W : X.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)] (L : LineBundle X) :
    eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pullback g).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨n,hn,τ,hτ,s,hs,hclosed⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype τ := hτ
  have : Nonempty τ := by
    have hx : genericPoint X ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
      rw [hs]
      trivial
    obtain ⟨i,-⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let j : X ⟶ ProjectiveO1.projectiveSpace ℂ τ := sectionsMorphism (baseScalars p) s hs
  have : IsClosedImmersion j := hclosed
  have hj : (j ≫ polynomialProjectiveProjection ℂ τ) = p := by
    rw [← AmpleCohomologyFinite.projectiveBase_eq_polynomialProjectiveProjection]
    exact (sectionsMorphism_over (baseScalars p) s hs).trans (toSpec_scalarMap p)
  exact parameterCurve_pullback_euler_degree p j hj hd f hf g hg W hW L
theorem exists_intrinsic_normalization_preserving_degree
    (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    (j : X ⟶ ProjectiveO1.projectiveSpace ℂ σ) [IsClosedImmersion j]
    (hj : (j ≫ polynomialProjectiveProjection ℂ σ) = p)
    (hdim : topologicalKrullDim X = 1) :
    letI := CurveNormalizationMorphism.structureFieldAlgebra p
    ∀ (f : X.functionField) (hf : Transcendental ℂ f),
      ∀ [FiniteDimensional (IntermediateField.adjoin ℂ {f}) X.functionField],
      ∃ g : parameterCurve f hf ⟶ X,
        (g ≫ p) = parameterCurveStructureMap f hf ∧
        (parameterCurveGenericPoint f hf ≫ g) = X.fromSpecStalk (genericPoint X) ∧
        IsFinite g ∧ ∀ L : LineBundle X,
          eulerCharacteristic (parameterCurveStructureMap f hf) 1 (L.pullback g).sheaf -
              eulerCharacteristic (parameterCurveStructureMap f hf) 1
                (structureSheaf (parameterCurve f hf)) =
            eulerCharacteristic p 1 L.sheaf -
              eulerCharacteristic p 1 (structureSheaf X) := by
  let := CurveNormalizationMorphism.structureFieldAlgebra p
  intro f hf hfinite
  obtain ⟨g,hg,hgeneric,hgfinite,W,hW,hiso⟩ :=
    CurveNormalizationMorphism.exists_intrinsic_normalization_morphism p hdim f hf
  let := hgfinite
  let := hiso
  have hw : W ≠ ⊥ := by
    intro hw
    simp only [hw, Opens.mem_bot] at hW
  exact ⟨g,hg,hgeneric,hgfinite,fun L =>
    parameterCurve_pullback_euler_degree p j hj hdim.le f hf g hg W hw L⟩
end PiExponent.CurveNormalizationDegree
end
end OAI
end

-- 727 · WeightedLocalSheaf
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry
open PiExponent.WeightedLocalLattice
open scoped BigOperators
universe u
namespace PiExponent.WeightedLocalSheaf
public def monomialSheaf
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    [Fintype ι] (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) :
    (Spec (CommRingCat.of A)).Modules :=
  tilde (ModuleCat.of A (monomialLattice A x monomials))
public def monomialFrame
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    monomialSheaf (A := A) x monomials ≅ structureSheaf (Spec (CommRingCat.of A)) :=
  (tilde.functor (CommRingCat.of A)).mapIso
    (monomialLattice_rank_one (A := A) x monomials hzero).some.symm.toModuleIso ≪≫
      tildeSelf
public def monomialLineBundle
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    LineBundle (Spec (CommRingCat.of A)) where
  sheaf := monomialSheaf x monomials
  locallyRankOne _ := ⟨⊤, trivial, ⟨
    (Scheme.Modules.restrictFunctor (⊤ : (Spec (CommRingCat.of A)).Opens).ι).mapIso
      (monomialFrame x monomials hzero) ≪≫
        Scheme.Modules.restrictUnitIso (⊤ : (Spec (CommRingCat.of A)).Opens).ι⟩⟩
public def monomialSectionMap
    {A K : Type*} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    [Fintype ι] (x : ι → Kˣ) (monomials : Finset (ι → ℕ))
    (a : ι → ℕ) (ha : a ∈ monomials) : A →ₗ[A] monomialLattice A x monomials where
  toFun c := ⟨c • ((∏ i, x i ^ a i : Kˣ) : K),
    Submodule.smul_mem _ c (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  map_add' c d := by ext; simp [add_smul]
  map_smul' c d := by ext; simp [mul_smul]
public def monomialSection
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    [Fintype ι] (x : ι → Kˣ) (monomials : Finset (ι → ℕ))
    (a : ι → ℕ) (ha : a ∈ monomials) :
    structureSheaf (Spec (CommRingCat.of A)) ⟶ monomialSheaf (A := A) x monomials :=
  tildeSelf.inv ≫ (tilde.functor (CommRingCat.of A)).map
    (ModuleCat.ofHom (monomialSectionMap x monomials a ha))
public def generatedSheaf
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    (y : ι → K) (s : Finset ι) : (Spec (CommRingCat.of A)).Modules :=
  tilde (ModuleCat.of A (generatedLattice A y s))
public def generatedSectionMap
    {A K : Type*} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) :
    A →ₗ[A] generatedLattice A y s where
  toFun c := ⟨c • y a, Submodule.smul_mem _ c (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  map_add' c d := by ext; simp [add_smul]
  map_smul' c d := by ext; simp [mul_smul]
theorem generatedSectionMap_bijective_of_span
    {A K : Type*} {ι : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hspan : generatedLattice A y s = Submodule.span A {y a}) :
    Function.Bijective (generatedSectionMap (A := A) y s a ha) := by
  constructor
  · intro c d h
    have h' := congrArg (fun z : generatedLattice A y s => (z : K)) h
    change c • y a = d • y a at h'
    simp only [Algebra.smul_def] at h'
    exact IsFractionRing.injective A K (mul_right_cancel₀ hya h')
  · intro z
    have hz := hspan.le z.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨c, Subtype.ext hc⟩
public def generatedSection
    {A K : Type u} {ι : Type*} [CommRing A] [Field K] [Algebra A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) :
    structureSheaf (Spec (CommRingCat.of A)) ⟶ generatedSheaf (A := A) y s :=
  tildeSelf.inv ≫ (tilde.functor (CommRingCat.of A)).map
    (ModuleCat.ofHom (generatedSectionMap y s a ha))
theorem generatedSection_isIso_of_minimum
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hmin : ∀ b ∈ s, CurveLocalOrder.fractionAddValuation A K (y a) ≤
      CurveLocalOrder.fractionAddValuation A K (y b)) :
    IsIso (generatedSection (A := A) y s a ha) := by
  let e : A ≃ₗ[A] generatedLattice A y s := LinearEquiv.ofBijective
    (generatedSectionMap (A := A) y s a ha)
    (generatedSectionMap_bijective_of_span y s a ha hya
      (generatedLattice_eq_span_of_minimum y s a ha hya hmin))
  exact (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of A)).mapIso e.toModuleIso).isIso_hom
public def generatedLineBundle
    {A K : Type u} {ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hmin : ∀ b ∈ s, CurveLocalOrder.fractionAddValuation A K (y a) ≤
      CurveLocalOrder.fractionAddValuation A K (y b)) :
    LineBundle (Spec (CommRingCat.of A)) := by
  letI := generatedSection_isIso_of_minimum y s a ha hya hmin
  refine ⟨generatedSheaf y s, fun p => ⟨⊤, trivial, ⟨?_⟩⟩⟩
  exact (Scheme.Modules.restrictFunctor (⊤ : (Spec (CommRingCat.of A)).Opens).ι).mapIso
    (asIso (generatedSection (A := A) y s a ha)).symm ≪≫
      Scheme.Modules.restrictUnitIso (⊤ : (Spec (CommRingCat.of A)).Opens).ι
end PiExponent.WeightedLocalSheaf
end
end OAI
end

-- 728 · WeightedMonomialPole
section
namespace OAI
noncomputable section
open scoped BigOperators
namespace PiExponent.WeightedMonomialPole
open WeightedCurveDegree WeightedPolynomialPole PolynomialPoleBound
variable {K ι : Type*} [Field K] [Fintype ι]
theorem coordinateOrder_le_realValuation (v : AddValuation K (WithTop ℤ)) (x : K) :
    ((coordinateOrder v x : ℝ) : WithTop ℝ) ≤ realValuation v x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [realValuation_of_ne_zero v x hx]
theorem realValuation_le_iff (v : AddValuation K (WithTop ℤ)) (x y : K) :
    realValuation v x ≤ realValuation v y ↔ v x ≤ v y :=
  (Int.cast_strictMono (R := ℝ)).withTop_map.le_iff_le
theorem monomial_order_lower (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) (a : ι → ℕ) {R : ℚ}
    (ha : (∑ i, w i * (a i : ℚ)) ≤ R) :
    ((-(R : ℝ) * (coordinatePole v x w : ℝ) : ℝ) : WithTop ℝ) ≤
      realValuation v (∏ i, x i ^ a i) := by
  have hq : -R * coordinatePole v x w ≤
      ∑ i, (a i : ℚ) * (coordinateOrder v (x i) : ℚ) := by
    have h := monomial_pole_le w (fun i => (coordinateOrder v (x i) : ℚ)) hw a ha
    change -(∑ i, (a i : ℚ) * (coordinateOrder v (x i) : ℚ)) ≤ R * coordinatePole v x w at h
    linarith
  have hr : -(R : ℝ) * (coordinatePole v x w : ℝ) ≤
      ∑ i, (a i : ℝ) * (coordinateOrder v (x i) : ℝ) := by exact_mod_cast hq
  apply (WithTop.coe_le_coe.mpr hr).trans
  rw [WithTop.coe_sum, valuation_prod]
  apply Finset.sum_le_sum
  intro i hi
  rw [(realValuation v).map_pow]
  simpa only [← WithTop.coe_nsmul, nsmul_eq_mul] using
    nsmul_le_nsmul_right (coordinateOrder_le_realValuation v (x i)) (a i)
theorem coordinateOrder_pow (v : AddValuation K (WithTop ℤ))
    (x : K) (hx : x ≠ 0) (n : ℕ) :
    coordinateOrder v (x ^ n) = (n : ℤ) * coordinateOrder v x := by
  rw [coordinateOrder, dif_neg (pow_ne_zero n hx), coordinateOrder, dif_neg hx]
  have hu : Units.mk0 (x ^ n) (pow_ne_zero n hx) = (Units.mk0 x hx) ^ n := by
    apply Units.ext
    rfl
  rw [hu, integerOrder_pow]
theorem exists_attaining_monomial [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (_hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder v (∏ i, x i ^ a i) : ℚ) = -R * coordinatePole v x w := by
  by_cases hD : coordinatePole v x w = 0
  · refine ⟨0, hzero, by simp, ?_⟩
    simp [hD, coordinateOrder, integerOrder_one]
  have hDpos : 0 < coordinatePole v x w :=
    lt_of_le_of_ne (weightedPole_nonneg w _) (Ne.symm hD)
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Option ι))) Finset.univ_nonempty
    (fun i => i.elim 0 (fun j => -(coordinateOrder v (x j) : ℚ) / w j))
  change coordinatePole v x w = _ at ho
  cases o with
  | none => exact False.elim (hD ho)
  | some i =>
    change coordinatePole v x w = -(coordinateOrder v (x i) : ℚ) / w i at ho
    have hx : x i ≠ 0 := by
      intro hx
      have hh : coordinatePole v x w = 0 := by simpa [hx, coordinateOrder] using ho
      exact hD hh
    have heval : (∏ j, x j ^ (Pi.single i (powers i) : ι → ℕ) j) = x i ^ powers i := by
      simp [Pi.single_apply]
    refine ⟨Pi.single i (powers i), hpure i, ?_, ?_⟩
    · rw [heval]
      exact pow_ne_zero _ hx
    · rw [heval, coordinateOrder_pow v (x i) hx]
      push_cast
      change (powers i : ℚ) * (coordinateOrder v (x i) : ℚ) = -R * coordinatePole v x w
      rw [ho, ← hpowers i]
      field_simp [ne_of_gt (hw i)]
theorem exists_minimizing_monomial [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → K)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder v (∏ i, x i ^ a i) : ℚ) = -R * coordinatePole v x w ∧
      ∀ b ∈ M, v (∏ i, x i ^ a i) ≤ v (∏ i, x i ^ b i) := by
  obtain ⟨a,ha,han,hao⟩ := exists_attaining_monomial v x w hw hR powers hpowers M hzero hpure
  refine ⟨a,ha,han,hao,?_⟩
  intro b hb
  apply (realValuation_le_iff v _ _).mp
  rw [realValuation_of_ne_zero v _ han]
  have he : (coordinateOrder v (∏ i, x i ^ a i) : ℝ) =
      -(R : ℝ) * (coordinatePole v x w : ℝ) := by exact_mod_cast hao
  rw [he]
  exact monomial_order_lower v x w hw b (hbudget b hb)
end PiExponent.WeightedMonomialPole
end
end OAI
end

-- 729 · WeightedSectionOrder
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.WeightedLocalSheaf PiExponent.WeightedLocalLattice
open PiExponent.LocalSectionOrder PiExponent.CurveLocalOrder
open scoped BigOperators
namespace PiExponent.WeightedSectionOrder
theorem coefficient_tilde_end {A : Type} [CommRing A] (f : A →ₗ[A] A) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (endValue (tildeSelf.inv ≫
        (tilde.functor (CommRingCat.of A)).map (ModuleCat.ofHom f) ≫ tildeSelf.hom)) = f 1 := by
  have h := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (R := CommRingCat.of A) (ModuleCat.ofHom f) ⊤) (1 : A)
  change ((tilde.functor (CommRingCat.of A)).map (ModuleCat.ofHom f)).app ⊤
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv 1) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (f 1) at h
  rw [map_one] at h
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    (((tilde.functor (CommRingCat.of A)).map (ModuleCat.ofHom f)).app ⊤ (1 : Γ(Spec (CommRingCat.of A), ⊤))) = f 1
  rw [h]
  simp
variable {A K : Type} {ι : Type*} [CommRing A] [IsDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]
public def coordinateBasis (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a}) :
    A ≃ₗ[A] generatedLattice A y s :=
  LinearEquiv.ofBijective (generatedSectionMap y s a ha)
    (generatedSectionMap_bijective_of_span y s a ha hya hspan)
public def coordinateFrame (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a}) :
    generatedSheaf (A := A) y s ≅ O (Spec (CommRingCat.of A)) :=
  (tilde.functor (CommRingCat.of A)).mapIso
    (coordinateBasis y s a ha hya hspan).symm.toModuleIso ≪≫ tildeSelf
theorem coordinate_coefficient (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) :
    localCoefficient (coordinateFrame y s a ha hya hspan) (generatedSection y s b hb) =
      (coordinateBasis y s a ha hya hspan).symm
        ⟨y b, Submodule.subset_span ⟨b, hb, rfl⟩⟩ := by
  unfold localCoefficient coefficient coordinateFrame generatedSection
  erw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp_assoc]
  have h := coefficient_tilde_end
    ((coordinateBasis y s a ha hya hspan).symm.toLinearMap.comp
      (generatedSectionMap y s b hb))
  simp only [LinearMap.comp_apply] at h
  simp [generatedSectionMap] at h
  exact h
theorem coordinate_coefficient_image (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) :
    algebraMap A K (localCoefficient (coordinateFrame y s a ha hya hspan)
      (generatedSection y s b hb)) = y b / y a := by
  rw [coordinate_coefficient, eq_div_iff hya]
  have h := (coordinateBasis y s a ha hya hspan).apply_symm_apply
    ⟨y b, Submodule.subset_span ⟨b, hb, rfl⟩⟩
  have hh := congrArg (fun z : generatedLattice A y s => (z : K)) h
  change (coordinateBasis y s a ha hya hspan).symm
    ⟨y b, Submodule.subset_span ⟨b, hb, rfl⟩⟩ • y a = y b at hh
  simpa only [Algebra.smul_def] using hh
theorem coordinate_coefficient_ne_zero (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) (hyb : y b ≠ 0) :
    localCoefficient (coordinateFrame y s a ha hya hspan) (generatedSection y s b hb) ≠ 0 := by
  intro h
  have hr := coordinate_coefficient_image y s a ha hya hspan b hb
  rw [h, map_zero] at hr
  exact div_ne_zero hyb hya hr.symm
public def sectionZeroEuler [Algebra ℂ A]
    {M : (Spec (CommRingCat.of A)).Modules}
    (e : M ≅ O (Spec (CommRingCat.of A))) (t : O (Spec (CommRingCat.of A)) ⟶ M)
    (d : ℕ) : ℤ :=
  eulerCharacteristic (CurveZeroEuler.algebraStructureMap
    (A ⧸ Ideal.span {localCoefficient e t})) d (structureSheaf (zeroScheme e t))
theorem coordinate_zero_euler_eq_order_difference
    [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s)
    (hya : y a ≠ 0) (hspan : generatedLattice A y s = Submodule.span A {y a})
    (b : ι) (hb : b ∈ s) (hyb : y b ≠ 0) (d : ℕ) :
    sectionZeroEuler (A := A) (coordinateFrame y s a ha hya hspan)
      (generatedSection y s b hb) d =
      WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y b) -
        WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y a) := by
  let c := localCoefficient (coordinateFrame y s a ha hya hspan) (generatedSection y s b hb)
  have hc : c ≠ 0 := coordinate_coefficient_ne_zero y s a ha hya hspan b hb hyb
  change eulerCharacteristic (CurveZeroEuler.algebraStructureMap (A ⧸ Ideal.span {c})) d
    (structureSheaf (Spec (CommRingCat.of (A ⧸ Ideal.span {c})))) = _
  rw [CurveZeroEuler.principal_zero_euler_eq_order hc]
  have hi := integerOrder_field_image_eq_length (K := K) hc
  have hu : Units.mk0 (algebraMap A K c)
      ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc) =
      Units.mk0 (y b) hyb / Units.mk0 (y a) hya := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mk0]
    exact coordinate_coefficient_image y s a ha hya hspan b hb
  rw [hu, WeightedCurveDegree.integerOrder_div, length_quotient_span_eq_addVal hc] at hi
  simpa only [WeightedPolynomialPole.coordinateOrder, dif_neg hyb, dif_neg hya] using hi.symm
theorem exists_constant_section_zero_euler_eq_weighted_pole
    [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)] [Fintype ι] [DecidableEq ι]
    (x : ι → K) (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) (d : ℕ) :
    let y : (ι → ℕ) → K := fun a => ∏ i, x i ^ a i
    let t : O (Spec (CommRingCat.of A)) ⟶ generatedSheaf (A := A) y M :=
      generatedSection (A := A) y M 0 hzero
    ∃ e : generatedSheaf (A := A) y M ≅ O (Spec (CommRingCat.of A)),
      t ≠ 0 ∧
      (sectionZeroEuler (A := A) (M := generatedSheaf (A := A) y M) e t d : ℚ) =
      R * WeightedPolynomialPole.coordinatePole (fractionAddValuation A K) x w := by
  dsimp only
  obtain ⟨a, ha, hya, hao, hmin⟩ := WeightedMonomialPole.exists_minimizing_monomial
    (fractionAddValuation A K) x w hw hR powers hpowers M hzero hpure hbudget
  let y : (ι → ℕ) → K := fun b => ∏ i, x i ^ b i
  have hspan : generatedLattice A y M = Submodule.span A {y a} :=
    generatedLattice_eq_span_of_minimum y M a ha hya hmin
  let e := coordinateFrame y M a ha hya hspan
  have hyzero : y 0 ≠ 0 := by simp [y]
  refine ⟨e, (localCoefficient_eq_zero_iff e _).not.mp
    (coordinate_coefficient_ne_zero y M a ha hya hspan 0 hzero hyzero), ?_⟩
  have h := coordinate_zero_euler_eq_order_difference y M a ha hya hspan 0 hzero hyzero d
  have hz : WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y 0) = 0 := by
    simp [y, WeightedPolynomialPole.coordinateOrder]
  rw [hz, zero_sub] at h
  change _ = R * WeightedPolynomialPole.coordinatePole (fractionAddValuation A K) x w
  rw [show e = coordinateFrame y M a ha hya hspan from rfl, h]
  push_cast
  exact neg_eq_iff_eq_neg.mpr (by simpa [y] using hao)
end PiExponent.WeightedSectionOrder
end
end OAI
end

-- 730 · ProjectiveLocalCoefficients
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.Projective PiExponentSeshadri.LineBundleGluing
namespace PiExponent.ProjectiveLocalCoefficients
variable {R A σ : Type} [CommRing R] [CommRing A]
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
public def normalizedMap (k : R →+* A) (z : σ → A) (i : σ) (hi : z i = 1) :
    Spec (CommRingCat.of A) ⟶ ProjectiveO1.projectiveSpace R σ :=
  fromUnitCoordinate (eval₂Hom k z) (by decide) (poly_X_mem i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : A)))
theorem chart_inverse_ratio (i j : σ) :
    (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop
      (ProjectiveO1.chartRatios i j) =
        (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
          (chartCoordinate (R := R) i j) := by
  have h := ProjectiveO1.coordinateOpen_pullback (R := R) i
  have hc := congrArg (fun q => q ≫
    (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop) h
  simp only [Category.assoc, ← Scheme.Hom.comp_appTop,
    Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.comp_id] at hc
  have hv := ConcreteCategory.congr_hom hc (chartCoordinate (R := R) i j)
  change (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
      (chartCoordinate (R := R) i j) =
    (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop
      ((ProjectiveO1.coordinateOpen i).topIso.inv
        (Proj.awayToSection (PolyGrade R σ) (X i) (chartCoordinate (R := R) i j))) at hv
  rw [ProjectiveO1.awayToSection_coordinate] at hv
  exact hv.symm
theorem exists_frame_coordinate_coefficients
    (k : R →+* A) (z : σ → A) (i : σ) (hi : z i = 1) :
    ∃ e : (Scheme.Modules.pullback (normalizedMap k z i hi)).obj
        (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ j : σ,
        LocalSectionOrder.localCoefficient (A := A) e
          (pullbackSection (normalizedMap k z i hi) (ProjectiveO1.coordinateSection j)) = z j := by
  let U := ProjectiveO1.coordinateOpen (R := R) i
  let ev := evalAway (𝒜 := PolyGrade R σ) (eval₂Hom k z) (X i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : A)))
  let q := Spec.map (CommRingCat.ofHom ev)
  let g := q ≫ (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv
  have hf : normalizedMap k z i hi = g ≫ U.ι := by
    simp only [normalizedMap, fromUnitCoordinate, Proj.awayι, g, q, ev, U, Category.assoc]
  rw [hf]
  obtain ⟨e, he⟩ := PullbackFrameCoefficient.exists_frame_of_factors_through_open U g
    (openFrame ProjectiveO1.coordinateCocycle i U le_rfl)
  refine ⟨e, fun j => ?_⟩
  have hcoef : coefficient (openFrame ProjectiveO1.coordinateCocycle i U le_rfl)
      (restrictSection U.ι (ProjectiveO1.coordinateSection j)) =
        ProjectiveO1.chartRatios i j := by
    exact ProjectiveO1.coordinateSection_coefficient_eq i j U le_rfl
  have hj := he (ProjectiveO1.coordinateSection j)
  rw [hcoef] at hj
  change coefficient e (pullbackSection (g ≫ U.ι) (ProjectiveO1.coordinateSection j)) =
    q.appTop ((Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop
      (ProjectiveO1.chartRatios i j)) at hj
  rw [chart_inverse_ratio] at hj
  unfold LocalSectionOrder.localCoefficient
  erw [hj]
  change (q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
      (chartCoordinate (R := R) i j)) = z j
  rw [Scheme.ΓSpecIso_naturality]
  change ev ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv
      (chartCoordinate (R := R) i j))) = z j
  rw [Iso.inv_hom_id_apply]
  exact evalAway_coordinate i k z hi j
end PiExponent.ProjectiveLocalCoefficients
end
end OAI
end

-- 731 · ProjectiveLatticePullback
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.WeightedLocalSheaf PiExponent.WeightedLocalLattice
open PiExponent.WeightedSectionOrder PiExponent.LocalSectionOrder
namespace PiExponent.ProjectiveLatticePullback
variable {R A K σ : Type} [CommRing R] [CommRing A] [IsDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K] [Fintype σ]
public def latticeCoordinates (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) (b : σ) : A :=
  localCoefficient (A := A) (coordinateFrame y Finset.univ a (Finset.mem_univ a) hya hspan)
    (generatedSection y Finset.univ b (Finset.mem_univ b))
theorem latticeCoordinates_self (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    latticeCoordinates y a hya hspan a = 1 := by
  apply IsFractionRing.injective A K
  rw [map_one]
  exact (coordinate_coefficient_image y Finset.univ a (Finset.mem_univ a) hya hspan
    a (Finset.mem_univ a)).trans (div_self hya)
public def latticeProjectiveMap (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    Spec (CommRingCat.of A) ⟶ ProjectiveO1.projectiveSpace R σ :=
  ProjectiveLocalCoefficients.normalizedMap k (latticeCoordinates y a hya hspan) a
    (latticeCoordinates_self y a hya hspan)
theorem exists_pullback_iso_preserving_sections
    (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    ∃ e : (Scheme.Modules.pullback (latticeProjectiveMap k y a hya hspan)).obj
        (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅
      generatedSheaf (A := A) y Finset.univ,
      ∀ b : σ,
        (pullbackSection (latticeProjectiveMap k y a hya hspan) (ProjectiveO1.coordinateSection b) ≫ e.hom) =
          generatedSection (A := A) y Finset.univ b (Finset.mem_univ b) := by
  dsimp only [latticeProjectiveMap]
  let eL := coordinateFrame y Finset.univ a (Finset.mem_univ a) hya hspan
  obtain ⟨eP, heP⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients k
    (latticeCoordinates y a hya hspan) a (latticeCoordinates_self y a hya hspan)
  refine ⟨eP ≪≫ eL.symm, fun b => ?_⟩
  apply (cancel_mono eL.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply endValue_injective
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1
  exact heP b
theorem exists_pullback_frame_zeroEuler
    [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]
    (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    ∃ e : (Scheme.Modules.pullback (latticeProjectiveMap k y a hya hspan)).obj
        (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ b : σ, y b ≠ 0 → ∀ d : ℕ,
        sectionZeroEuler (A := A) e
          (pullbackSection (latticeProjectiveMap k y a hya hspan) (ProjectiveO1.coordinateSection b)) d =
          WeightedPolynomialPole.coordinateOrder (CurveLocalOrder.fractionAddValuation A K) (y b) -
            WeightedPolynomialPole.coordinateOrder (CurveLocalOrder.fractionAddValuation A K) (y a) := by
  dsimp only [latticeProjectiveMap]
  let eL := coordinateFrame y Finset.univ a (Finset.mem_univ a) hya hspan
  obtain ⟨eP, heP⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients k
    (latticeCoordinates y a hya hspan) a (latticeCoordinates_self y a hya hspan)
  refine ⟨eP, fun b hb d => ?_⟩
  have hc := heP b
  change localCoefficient (A := A) eP _ = localCoefficient (A := A) eL _ at hc
  have h := coordinate_zero_euler_eq_order_difference y Finset.univ a (Finset.mem_univ a)
    hya hspan b (Finset.mem_univ b) hb d
  unfold sectionZeroEuler LocalSectionOrder.zeroScheme at h ⊢
  rw [hc]
  exact h
end PiExponent.ProjectiveLatticePullback
end
end OAI
end

-- 732 · CurveGlobalMonomialLocal
section
namespace OAI
noncomputable section
namespace PiExponent.ProjectiveLocalCoefficients
open AlgebraicGeometry CategoryTheory MvPolynomial
open PiExponentSeshadri.Projective
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {R A B σ : Type} [CommRing R] [CommRing A] [CommRing B]
theorem normalizedMap_natural (h : A →+* B) (k : R →+* A)
    (y : σ → A) (i : σ) (hi : y i = 1) :
    (Spec.map (CommRingCat.ofHom h) ≫ normalizedMap k y i hi) =
      normalizedMap (h.comp k) (fun j => h (y j)) i (by rw [hi, map_one]) := by
  unfold normalizedMap
  rw [fromUnitCoordinate_natural]
  congr 1
  exact coordinates_eval_natural h k y
theorem normalizedMap_scale (k : R →+* A) (a b : σ → A)
    (i j : σ) (hi : a i = 1) (hj : b j = 1)
    (c : Aˣ) (hscale : ∀ q, b q = (c : A) * a q) :
    normalizedMap k a i hi = normalizedMap k b j hj := by
  let f := eval₂Hom k a
  let g := eval₂Hom k b
  have hf : IsUnit (f (MvPolynomial.X (R := R) i)) := by
    simpa only [f, eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : A))
  have hg : IsUnit (g (MvPolynomial.X (R := R) i)) := by
    simpa only [g, eval₂Hom_X', hscale i, hi, mul_one] using c.isUnit
  have hg' : IsUnit (g (MvPolynomial.X (R := R) j)) := by
    simpa only [g, eval₂Hom_X', hj] using (isUnit_one : IsUnit (1 : A))
  have H : ∀ n p, p ∈ homogeneousSubmodule σ R n →
      g p = (c : A) ^ n * f p := by
    intro n p hp
    change eval₂ k b p = _
    have hb : b = fun q => (c : A) * a q := funext hscale
    rw [hb]
    exact homogeneous_eval₂_scale hp k a c
  unfold normalizedMap
  exact (fromUnitCoordinate_scale (𝒜 := homogeneousSubmodule σ R) (d := 1) f (by decide) (coordinates_X_mem (K := R) i)
    hf g hg c H).trans
      (fromUnitCoordinate_eq (𝒜 := homogeneousSubmodule σ R) (d := 1) (e := 1) g (by decide) (by decide)
        (coordinates_X_mem (K := R) i) (coordinates_X_mem (K := R) j) hg hg')
end PiExponent.ProjectiveLocalCoefficients
namespace PiExponent.CurveGlobalMonomialLocal
open AlgebraicGeometry CategoryTheory MvPolynomial
open ProjectiveLatticePullback ProjectiveLocalCoefficients WeightedSectionOrder
open WeightedLocalLattice PiExponentSeshadri.Projective
open scoped BigOperators
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem latticeProjectiveMap_generic
    {F A E σ : Type} [CommRing F] [CommRing A] [IsDomain A]
    [Field E] [Algebra A E] [IsFractionRing A E] [Fintype σ]
    (k : F →+* A) (y : σ → E) (i : σ) (hi : y i ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y i})
    (z : σ) (hz : y z = 1) :
    (Spec.map (CommRingCat.ofHom (algebraMap A E)) ≫ latticeProjectiveMap k y i hi hspan) =
      normalizedMap ((algebraMap A E).comp k) y z hz := by
  rw [latticeProjectiveMap, normalizedMap_natural]
  apply normalizedMap_scale _ _ y i z _ hz (Units.mk0 (y i) hi)
  intro b
  change y b = y i * algebraMap A E (latticeCoordinates y i hi hspan b)
  rw [show algebraMap A E (latticeCoordinates y i hi hspan b) = y b / y i from
    coordinate_coefficient_image y Finset.univ i (Finset.mem_univ i) hi hspan b (Finset.mem_univ b)]
  field_simp
public def monomialCoordinates {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E]
    (a : σ → ι →₀ ℕ) (x : ι → E) (s : σ) : E :=
  eval₂Hom (algebraMap F E) x (monomial (a s) 1)
theorem monomialCoordinates_eq_prod
    {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E] [Fintype ι]
    (a : σ → ι →₀ ℕ) (x : ι → E) (s : σ) :
    monomialCoordinates (F := F) a x s = ∏ j, x j ^ (a s j) := by
  rw [monomialCoordinates, eval₂Hom_monomial, map_one, one_mul]
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] theorem monomialCoordinates_zero
    {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E]
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0) :
    monomialCoordinates (F := F) a x z = 1 := by
  simp [monomialCoordinates, hz]
theorem genericMonomialMap_comp_projectiveMonomialMap
    {F E ι σ : Type} [CommRing F] [CommRing E] [Algebra F E]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (x : ι → E) :
    (CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x ≫
      WeightedCompactification.projectiveMonomialMap a) =
      normalizedMap (algebraMap F E) (monomialCoordinates (F := F) a x) z
        (monomialCoordinates_zero a x z hz) := by
  have heval : (eval₂Hom (algebraMap F E) x).comp
        (WeightedCompactification.affineMonomialMap (R := F) a) =
      eval₂Hom (algebraMap F E) (monomialCoordinates (F := F) a x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [WeightedCompactification.affineMonomialMap]
    · intro b
      simp [WeightedCompactification.affineMonomialMap, monomialCoordinates]
  rw [CurveMonomialMap.genericMonomialMap, Category.assoc,
    WeightedCompactification.affineChartMap_comp_projectiveMonomialMap,
    fromUnitCoordinate_natural]
  unfold normalizedMap
  congr 1
theorem centerMorphism_eq_latticeProjectiveMap
    {F E σ : Type} [Field F] [Field E] [Algebra F E] [Fintype σ]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (g : CurveNormalizationModel.parameterCurve f hf ⟶ ProjectiveO1.projectiveSpace F σ)
    (y : σ → E) (z : σ) (hz : y z = 1)
    (hg : (CurveNormalizationModel.parameterCurveGenericPoint f hf ≫ g) =
      normalizedMap (algebraMap F E) y z hz)
    (p : CurveValuationCenter.NormalizedPlace F E) (i : σ) (hi : y i ≠ 0)
    (hspan : generatedLattice (PlaceValuationRing.ring p) y Finset.univ =
      Submodule.span (PlaceValuationRing.ring p) {y i}) :
    (CurvePlaceCenter.centerMorphism f hf p ≫ g) =
      latticeProjectiveMap (algebraMap F (PlaceValuationRing.ring p)) y i hi hspan := by
  apply CurvePlaceCenter.centerMorphism_comp_eq_of_generic f hf p
  rw [latticeProjectiveMap_generic _ y i hi hspan z hz, hg]
  rfl
theorem centerMorphism_globalMonomialMap
    {F E ι σ : Type} [Field F] [Field E] [Algebra F E] [Fintype σ]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ j, a (coordinate j) = Finsupp.single j 1)
    (x : ι → E)
    (g : CurveNormalizationModel.parameterCurve f hf ⟶
      Proj (WeightedCompactification.imageGrade (R := F) a))
    (hg : (CurveNormalizationModel.parameterCurveGenericPoint f hf ≫ g) =
      CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x)
    (p : CurveValuationCenter.NormalizedPlace F E) (i : σ)
    (hi : monomialCoordinates (F := F) a x i ≠ 0)
    (hspan : generatedLattice (PlaceValuationRing.ring p)
        (monomialCoordinates (F := F) a x) Finset.univ =
      Submodule.span (PlaceValuationRing.ring p) {monomialCoordinates (F := F) a x i}) :
    (CurvePlaceCenter.centerMorphism f hf p ≫
        (g ≫ WeightedCompactification.projectiveMonomialMap a)) =
      latticeProjectiveMap (algebraMap F (PlaceValuationRing.ring p))
        (monomialCoordinates (F := F) a x) i hi hspan := by
  apply centerMorphism_eq_latticeProjectiveMap f hf _ _ z
    (monomialCoordinates_zero a x z hz) _ p i hi hspan
  rw [← Category.assoc, hg]
  exact genericMonomialMap_comp_projectiveMonomialMap a z hz coordinate hcoordinate x
end PiExponent.CurveGlobalMonomialLocal
end
end OAI
end

-- 733 · ProjectiveLatticeOrder
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.WeightedLocalSheaf PiExponent.WeightedLocalLattice
open PiExponent.WeightedSectionOrder PiExponent.LocalSectionOrder
open PiExponent.ProjectiveLatticePullback PiExponent.CurveLocalOrder
namespace PiExponent.ProjectiveLatticeOrder
variable {R A K σ : Type} [CommRing R] [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype σ]
theorem latticeCoordinates_order (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a})
    (b : σ) (hyb : y b ≠ 0) :
    ((IsDiscreteValuationRing.addVal A (latticeCoordinates y a hya hspan b)).toNat : ℤ) =
      WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y b) -
        WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y a) := by
  let c : A := latticeCoordinates y a hya hspan b
  have hc : c ≠ 0 := coordinate_coefficient_ne_zero y Finset.univ a
    (Finset.mem_univ a) hya hspan b (Finset.mem_univ b) hyb
  have hi := integerOrder_field_image_eq_length (K := K) hc
  have hu : Units.mk0 (algebraMap A K c)
      ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc) =
      Units.mk0 (y b) hyb / Units.mk0 (y a) hya := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mk0]
    exact coordinate_coefficient_image y Finset.univ a (Finset.mem_univ a) hya hspan
      b (Finset.mem_univ b)
  rw [hu, WeightedCurveDegree.integerOrder_div, length_quotient_span_eq_addVal hc] at hi
  simpa only [WeightedPolynomialPole.coordinateOrder, dif_neg hyb, dif_neg hya] using hi.symm
theorem exists_frame_coordinate_orders
    (k : R →+* A) (y : σ → K) (a : σ) (hya : y a ≠ 0)
    (hspan : generatedLattice A y Finset.univ = Submodule.span A {y a}) :
    ∃ e : (Scheme.Modules.pullback (latticeProjectiveMap k y a hya hspan)).obj
      (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of A)),
      ∀ b : σ, y b ≠ 0 →
      ((sectionOrder e (pullbackSection (latticeProjectiveMap k y a hya hspan)
        (ProjectiveO1.coordinateSection b))).toNat : ℤ) =
        WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y b) -
          WeightedPolynomialPole.coordinateOrder (fractionAddValuation A K) (y a) := by
  dsimp only [latticeProjectiveMap]
  obtain ⟨e, he⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients k
    (latticeCoordinates y a hya hspan) a (latticeCoordinates_self y a hya hspan)
  refine ⟨e, fun b hb => ?_⟩
  unfold sectionOrder
  rw [he]
  exact latticeCoordinates_order y a hya hspan b hb
end PiExponent.ProjectiveLatticeOrder
end
end OAI
end

-- 734 · CompositePullbackCoefficient
section
namespace OAI
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.CompositePullbackCoefficient
theorem exists_frame {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M : Z.Modules} (e : (Scheme.Modules.pullback (f ≫ g)).obj M ≅ O X) :
    ∃ e' : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ O X,
      ∀ s : O Z ⟶ M,
      coefficient e' (pullbackSection f (pullbackSection g s)) =
        coefficient e (pullbackSection (f ≫ g) s) := by
  let F := Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback (f ≫ g)
  let uF : F.obj (O Z) ≅ O X :=
    (Scheme.Modules.pullback f).mapIso (pullbackUnitIso g) ≪≫ pullbackUnitIso f
  obtain ⟨e', he'⟩ := PullbackFrameCoefficient.exists_frame_natIso_all
    F G (Scheme.Modules.pullbackComp f g) uF (pullbackUnitIso (f ≫ g)) e
  refine ⟨e', fun s => ?_⟩
  simpa only [F, G, uF, pullbackSection, Iso.trans_inv, Functor.mapIso_inv,
    Functor.comp_map, Functor.map_comp, Category.assoc] using he' s
end PiExponent.CompositePullbackCoefficient
end
end OAI
end

-- 735 · CurveGlobalCoordinateOrder
section
namespace OAI
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveNormalizationModel PiExponent.CurveModelPlaces
open PiExponent.CurveValuationCenter PiExponent.CurvePlaceCenter
open PiExponent.LocalSectionOrder PiExponent.WeightedLocalLattice
open PiExponent.ProjectiveLatticePullback PiExponent.WeightedPolynomialPole
namespace PiExponent.CurveGlobalCoordinateOrder
variable {E σ : Type} [Field E] [Algebra ℂ E] [Fintype σ]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
variable (g : parameterCurve f hf ⟶ ProjectiveO1.projectiveSpace ℂ σ)
variable (y : σ → E) (z : σ) (hz : y z = 1)
variable (hg : (parameterCurveGenericPoint f hf ≫ g) =
  ProjectiveLocalCoefficients.normalizedMap (algebraMap ℂ E) y z hz)
include hg
omit [Fintype σ] in
theorem coordinateSection_ne_zero (b : σ) (hb : y b ≠ 0) :
    pullbackSection g (ProjectiveO1.coordinateSection b) ≠ 0 := by
  have hex : ∃ e : (Scheme.Modules.pullback (parameterCurveGenericPoint f hf ≫ g)).obj
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf ≅ O (Spec (CommRingCat.of E)),
      localCoefficient e (pullbackSection (parameterCurveGenericPoint f hf ≫ g)
        (ProjectiveO1.coordinateSection b)) = y b := by
    rw [hg]
    obtain ⟨e, he⟩ := ProjectiveLocalCoefficients.exists_frame_coordinate_coefficients
      (algebraMap ℂ E) y z hz
    exact ⟨e, he b⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨e', he'⟩ := CompositePullbackCoefficient.exists_frame (parameterCurveGenericPoint f hf) g e
  have heq := congrArg (fun c => (Scheme.ΓSpecIso (CommRingCat.of E)).hom c)
    (he' (ProjectiveO1.coordinateSection b))
  change localCoefficient e' (pullbackSection (parameterCurveGenericPoint f hf)
    (pullbackSection g (ProjectiveO1.coordinateSection b))) =
    localCoefficient e (pullbackSection (parameterCurveGenericPoint f hf ≫ g)
      (ProjectiveO1.coordinateSection b)) at heq
  rw [he] at heq
  intro hs
  rw [hs] at heq
  have hz' : pullbackSection (parameterCurveGenericPoint f hf)
      (0 : O (parameterCurve f hf) ⟶
        (Scheme.Modules.pullback g).obj (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf) = 0 := by
    simp [pullbackSection]
  rw [hz', (localCoefficient_eq_zero_iff _ _).mpr rfl] at heq
  exact hb heq.symm
theorem coordinate_divisor_order (p : NormalizedPlace ℂ E) (i : σ) (hi : y i ≠ 0)
    (hspan : generatedLattice (PlaceValuationRing.ring p) y Finset.univ =
      Submodule.span (PlaceValuationRing.ring p) {y i})
    (b : σ) (hb : y b ≠ 0) :
    (CurvePlaceSectionDivisor.divisor f hf
      ((ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).pullback g)
      (pullbackSection g (ProjectiveO1.coordinateSection b))
      (coordinateSection_ne_zero f hf g y z hz hg b hb) p : ℤ) =
      coordinateOrder p.valuation (y b) - coordinateOrder p.valuation (y i) := by
  have hmap := CurveGlobalMonomialLocal.centerMorphism_eq_latticeProjectiveMap
    f hf g y z hz hg p i hi hspan
  have hex : ∃ e : (Scheme.Modules.pullback (centerMorphism f hf p ≫ g)).obj
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf ≅
        O (Spec (CommRingCat.of (PlaceValuationRing.ring p))),
      ((sectionOrder e (pullbackSection (centerMorphism f hf p ≫ g)
        (ProjectiveO1.coordinateSection b))).toNat : ℤ) =
        coordinateOrder p.valuation (y b) - coordinateOrder p.valuation (y i) := by
    rw [hmap, PlaceValuationRing.valuation_eq_fractionAddValuation]
    obtain ⟨e, he⟩ := ProjectiveLatticeOrder.exists_frame_coordinate_orders
      (algebraMap ℂ (PlaceValuationRing.ring p)) y i hi hspan
    exact ⟨e, he b hb⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨e', he'⟩ := CompositePullbackCoefficient.exists_frame (centerMorphism f hf p) g e
  erw [CurvePlaceSectionOrder.divisor_eq_local_order f hf _ _ _ p e']
  have heq := congrArg
    (fun c => (Scheme.ΓSpecIso (CommRingCat.of (PlaceValuationRing.ring p))).hom c)
    (he' (ProjectiveO1.coordinateSection b))
  change localCoefficient e' (pullbackSection (centerMorphism f hf p)
    (pullbackSection g (ProjectiveO1.coordinateSection b))) =
      localCoefficient e (pullbackSection (centerMorphism f hf p ≫ g)
        (ProjectiveO1.coordinateSection b)) at heq
  unfold sectionOrder at he ⊢
  exact (congrArg (fun c : PlaceValuationRing.ring p =>
    ((IsDiscreteValuationRing.addVal (PlaceValuationRing.ring p) c).toNat : ℤ)) heq).trans he
end PiExponent.CurveGlobalCoordinateOrder
end
end OAI
end

-- 736 · WeightedMonomialLattice
section
namespace OAI
noncomputable section
open scoped BigOperators
namespace PiExponent.WeightedMonomialLattice
open CurveLocalOrder WeightedLocalLattice WeightedPolynomialPole WeightedMonomialPole
theorem exists_weighted_generator
    {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι] [DecidableEq ι]
    (x : ι → K) (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (M : Finset (ι → ℕ)) (hzero : 0 ∈ M)
    (hpure : ∀ i, Pi.single i (powers i) ∈ M)
    (hbudget : ∀ a ∈ M, (∑ i, w i * (a i : ℚ)) ≤ R) :
    ∃ a ∈ M, (∏ i, x i ^ a i) ≠ 0 ∧
      (coordinateOrder (fractionAddValuation A K) (∏ i, x i ^ a i) : ℚ) =
        -R * coordinatePole (fractionAddValuation A K) x w ∧
      generatedLattice A (fun b => ∏ i, x i ^ b i) M =
        Submodule.span A {∏ i, x i ^ a i} ∧
      Nonempty (A ≃ₗ[A] generatedLattice A (fun b => ∏ i, x i ^ b i) M) := by
  obtain ⟨a,ha,han,hao,hmin⟩ := exists_minimizing_monomial
    (fractionAddValuation A K) x w hw hR powers hpowers M hzero hpure hbudget
  exact ⟨a,ha,han,hao,
    generatedLattice_eq_span_of_minimum _ M a ha han hmin,
    generatedLattice_rank_one_of_minimum _ M a ha han hmin⟩
end PiExponent.WeightedMonomialLattice
end
end OAI
end

-- 737 · WeightedMonomialFamilyLattice
section
namespace OAI
noncomputable section
open scoped BigOperators
open PiExponent.CurveValuationCenter PiExponent.WeightedPolynomialPole
open PiExponent.WeightedLocalLattice PiExponent.CurveGlobalMonomialLocal
namespace PiExponent.WeightedMonomialFamilyLattice
theorem exists_generator
    {E ι σ : Type} [Field E] [Algebra ℂ E] [Fintype ι] [Fintype σ]
    (p : NormalizedPlace ℂ E) (a : σ → ι →₀ ℕ) (x : ι → E)
    (z : σ) (hz : a z = 0) (w : ι → ℚ) (hw : ∀ j, 0 < w j)
    {R : ℚ} (hR : 0 < R) (powers : ι → ℕ)
    (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R) :
    ∃ i : σ, monomialCoordinates (F := ℂ) a x i ≠ 0 ∧
      (coordinateOrder p.valuation (monomialCoordinates (F := ℂ) a x i) : ℚ) =
        -R * coordinatePole p.valuation x w ∧
      generatedLattice (PlaceValuationRing.ring p) (monomialCoordinates (F := ℂ) a x)
        Finset.univ = Submodule.span (PlaceValuationRing.ring p)
          {monomialCoordinates (F := ℂ) a x i} := by
  classical
  let M : Finset (ι → ℕ) := Finset.univ.image (fun s : σ => fun j => a s j)
  have hzero : 0 ∈ M := by
    apply Finset.mem_image.mpr
    refine ⟨z, Finset.mem_univ z, ?_⟩
    funext j
    simp [hz]
  have hpureM : ∀ j, Pi.single j (powers j) ∈ M := by
    intro j
    apply Finset.mem_image.mpr
    refine ⟨pure j, Finset.mem_univ _, ?_⟩
    ext k
    simp [hpure, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hbudgetM : ∀ b ∈ M, (∑ j, w j * (b j : ℚ)) ≤ R := by
    intro b hb
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
    exact hbudget s
  obtain ⟨b, hb, hbn, hbo, hmin⟩ := WeightedMonomialPole.exists_minimizing_monomial
    p.valuation x w hw hR powers hpowers M hzero hpureM hbudgetM
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  have hn : monomialCoordinates (F := ℂ) a x i ≠ 0 := by
    simpa only [monomialCoordinates_eq_prod] using hbn
  refine ⟨i, hn, ?_, ?_⟩
  · simpa only [monomialCoordinates_eq_prod] using hbo
  · apply generatedLattice_eq_span_of_minimum _ Finset.univ i (Finset.mem_univ i) hn
    intro j hj
    rw [← PlaceValuationRing.valuation_eq_fractionAddValuation]
    simpa only [monomialCoordinates_eq_prod] using
      hmin (fun k => a j k) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
end PiExponent.WeightedMonomialFamilyLattice
end
end OAI
end

-- 738 · WeightedProjectiveCurveDegree
section
namespace OAI
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CurveNormalizationModel PiExponent.CurveValuationCenter
open PiExponent.CurveGlobalMonomialLocal PiExponent.WeightedPolynomialPole
open PiExponent.CurveGlobalCoordinateOrder
namespace PiExponent.WeightedProjectiveCurveDegree
variable {E ι σ : Type} [Field E] [Algebra ℂ E] [Fintype ι] [Fintype σ]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
theorem ambient_pullback_degree
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0)
    (g : parameterCurve f hf ⟶ ProjectiveO1.projectiveSpace ℂ σ)
    (hg : (parameterCurveGenericPoint f hf ≫ g) =
      ProjectiveLocalCoefficients.normalizedMap (algebraMap ℂ E)
        (monomialCoordinates (F := ℂ) a x) z (monomialCoordinates_zero a x z hz))
    (w : ι → ℚ) (hw : ∀ j, 0 < w j) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R)
    (hfinite : ∀ q : E, Transcendental ℂ q →
      FiniteDimensional (IntermediateField.adjoin ℂ {q}) E) :
    ((eulerCharacteristic (parameterCurveStructureMap f hf) 1
        ((ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).pullback g).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) : ℤ) : ℝ) =
      (R : ℝ) * CurveContactSum.weightedDegree hfinite x w := by
  classical
  let y := monomialCoordinates (F := ℂ) a x
  have hyz : y z = 1 := monomialCoordinates_zero a x z hz
  have hyzn : y z ≠ 0 := hyz ▸ one_ne_zero
  let L := (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).pullback g
  let s := pullbackSection g (ProjectiveO1.coordinateSection z)
  have hs : s ≠ 0 := coordinateSection_ne_zero f hf g y z hyz hg z hyzn
  let D := CurvePlaceSectionDivisor.divisor f hf L s hs
  let P := CurveContactSum.weightedPoleDivisor hfinite x w
  have hcoeff : ∀ p, (D p : ℝ) = (R : ℝ) * (P p : ℝ) := by
    intro p
    obtain ⟨i, hi, horder, hspan⟩ := WeightedMonomialFamilyLattice.exists_generator
      p a x z hz w hw hR powers hpowers pure hpure hbudget
    have hd := coordinate_divisor_order f hf g y z hyz hg p i hi hspan z hyzn
    have hzero : coordinateOrder p.valuation (y z) = 0 := by
      rw [hyz]
      simp [coordinateOrder]
    rw [hzero, zero_sub] at hd
    have hq : (D p : ℚ) = R * coordinatePole p.valuation x w := by
      have hdq : (D p : ℚ) = -(coordinateOrder p.valuation (y i) : ℚ) := by
        exact_mod_cast hd
      rw [hdq, horder]
      ring
    exact_mod_cast hq
  let T := D.support ∪ P.support
  have hDT : D.support ⊆ T := Finset.subset_union_left
  have hPT : P.support ⊆ T := Finset.subset_union_right
  have hdeg := CurvePlaceSectionDivisor.degree_eq_euler_difference_full f hf L s hs
  change ((eulerCharacteristic (parameterCurveStructureMap f hf) 1 L.sheaf -
    eulerCharacteristic (parameterCurveStructureMap f hf) 1
      (structureSheaf (parameterCurve f hf)) : ℤ) : ℝ) = _
  rw [← hdeg]
  change ((D.sum (fun _ n => (n : ℤ)) : ℤ) : ℝ) = (R : ℝ) * P.sum (fun _ n => (n : ℝ))
  rw [D.sum_of_support_subset hDT (fun _ n => (n : ℤ)) (by simp),
    P.sum_of_support_subset hPT (fun _ n => (n : ℝ)) (by simp)]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => hcoeff p)
theorem weighted_pullback_degree
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ j, a (coordinate j) = Finsupp.single j 1)
    (g : parameterCurve f hf ⟶ Proj (WeightedCompactification.imageGrade (R := ℂ) a))
    (hg : (parameterCurveGenericPoint f hf ≫ g) =
      CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x)
    (w : ι → ℚ) (hw : ∀ j, 0 < w j) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R)
    (hfinite : ∀ q : E, Transcendental ℂ q →
      FiniteDimensional (IntermediateField.adjoin ℂ {q}) E) :
    ((eulerCharacteristic (parameterCurveStructureMap f hf) 1
        ((WeightedCompactification.lineBundle (R := ℂ) a).pullback g).sheaf -
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
        (structureSheaf (parameterCurve f hf)) : ℤ) : ℝ) =
      (R : ℝ) * CurveContactSum.weightedDegree hfinite x w := by
  have he := eulerCharacteristic_iso (parameterCurveStructureMap f hf)
    ((Scheme.Modules.pullbackComp g (WeightedCompactification.projectiveMonomialMap a)).app
      (ProjectiveO1.lineBundle (R := ℂ) (σ := σ)).sheaf) 1
  change eulerCharacteristic (parameterCurveStructureMap f hf) 1
      ((WeightedCompactification.lineBundle (R := ℂ) a).pullback g).sheaf = _ at he
  rw [he]
  apply ambient_pullback_degree f hf a x z hz _ _ w hw hR powers hpowers pure hpure hbudget hfinite
  rw [← Category.assoc, hg]
  exact genericMonomialMap_comp_projectiveMonomialMap a z hz coordinate hcoordinate x
end PiExponent.WeightedProjectiveCurveDegree
end
end OAI
end

-- 739 · CurveNormalizedDegreeTransfer
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizedDegreeTransfer
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness CurveNormalizationModel
variable {B X : Scheme.{0}} {E : Type} [Field E] [Algebra ℂ E]
theorem curveDegree_eq_normalized
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ C.scheme) [IsFinite g]
    (hg : (g ≫ C.embedding ≫ p) = parameterCurveStructureMap f hf)
    (W : C.scheme.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)] (L : LineBundle B) :
    curveDegree p L C =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (L.pullback (g ≫ C.embedding)).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) := by
  have h := CurveNormalizationDegree.parameterCurve_pullback_euler_degree_of_ample
    (C.embedding ≫ p) (H.pullback C.embedding)
    (LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding)
    C.dimension.le f hf g hg W hW (L.pullback C.embedding)
  have he := eulerCharacteristic_iso (parameterCurveStructureMap f hf)
    ((Scheme.Modules.pullbackComp g C.embedding).app L.sheaf) 1
  change eulerCharacteristic (parameterCurveStructureMap f hf) 1
    ((L.pullback C.embedding).pullback g).sheaf = _ at he
  rw [he] at h
  exact h.symm
theorem curveDegree_pullback_eq_normalized
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ C.scheme) [IsFinite g]
    (hg : (g ≫ C.embedding ≫ p) = parameterCurveStructureMap f hf)
    (W : C.scheme.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)]
    (π : B ⟶ X) (L : LineBundle X) :
    curveDegree p (L.pullback π) C =
      eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (L.pullback (g ≫ C.embedding ≫ π)).sheaf -
        eulerCharacteristic (parameterCurveStructureMap f hf) 1
          (structureSheaf (parameterCurve f hf)) := by
  rw [curveDegree_eq_normalized p H hH C f hf g hg W hW]
  have he := eulerCharacteristic_iso (parameterCurveStructureMap f hf)
    ((Scheme.Modules.pullbackComp (g ≫ C.embedding) π).app L.sheaf) 1
  change eulerCharacteristic (parameterCurveStructureMap f hf) 1
    ((L.pullback π).pullback (g ≫ C.embedding)).sheaf = _ at he
  rw [he]
  simp only [Category.assoc, LineBundle.pullback]
theorem weighted_curveDegree
    {ι σ : Type} [Fintype ι] [Fintype σ]
    (a : σ → ι →₀ ℕ) (x : ι → E) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ j, a (coordinate j) = Finsupp.single j 1)
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B)
    (f : E) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]
    (g : parameterCurve f hf ⟶ C.scheme) [IsFinite g]
    (hg : (g ≫ C.embedding ≫ p) = parameterCurveStructureMap f hf)
    (W : C.scheme.Opens) (hW : W ≠ ⊥) [IsIso (g ∣_ W)]
    (π : B ⟶ Proj (WeightedCompactification.imageGrade (R := ℂ) a))
    (hcoord : (parameterCurveGenericPoint f hf ≫ (g ≫ C.embedding ≫ π)) =
      CurveMonomialMap.genericMonomialMap a z hz coordinate hcoordinate x)
    (w : ι → ℚ) (hw : ∀ j, 0 < w j) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ j, w j * (powers j : ℚ) = R)
    (pure : ι → σ) (hpure : ∀ j, a (pure j) = Finsupp.single j (powers j))
    (hbudget : ∀ s, (∑ j, w j * (a s j : ℚ)) ≤ R)
    (hfinite : ∀ q : E, Transcendental ℂ q →
      FiniteDimensional (IntermediateField.adjoin ℂ {q}) E) :
    (curveDegree p ((WeightedCompactification.lineBundle (R := ℂ) a).pullback π) C : ℝ) =
      (R : ℝ) * CurveContactSum.weightedDegree hfinite x w := by
  rw [curveDegree_pullback_eq_normalized p H hH C f hf g hg W hW]
  exact WeightedProjectiveCurveDegree.weighted_pullback_degree f hf a x z hz
    coordinate hcoordinate (g ≫ C.embedding ≫ π) hcoord w hw hR powers hpowers
    pure hpure hbudget hfinite
end PiExponent.CurveNormalizedDegreeTransfer
end
end OAI
end

-- 740 · AdmissibleBlowupMargin
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
open AdmissibleBlowupGeometry BlowupCurveMargin
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
public structure AffineCurveDegreeData (C : IntegralCurve (blowup d)) where
  E : Type
  [field : Field E]
  [algebra : Algebra ℂ E]
  [essFiniteType : Algebra.EssFiniteType ℂ E]
  y : E
  x : Fin d.m → E
  coordinates_generate : IntermediateField.adjoin ℂ
    (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤
  trdeg_one : Algebra.trdeg ℂ E = 1
  hyperplane_degree : (curveDegree (structureMap d) (A d) C : ℝ) =
    ((scale d).radius : ℝ) * poleDegree d y x trdeg_one
  exceptional_degree : (curveDegree (structureMap d) (J d) C : ℝ) =
    -((scale d).radius : ℝ) * contactSum d y x coordinates_generate trdeg_one
theorem uniform_margin_of_affine_curve_data
    (a : ℕ) (ha : 1 < a) (hample : (((A d).pow a).tensor (J d)).IsAmple)
    (hdata : ∀ C : IntegralCurve (blowup d),
      (¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) →
      Nonempty (AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (blowup d),
      marginCoefficient a d.sigma *
          (curveDegree (structureMap d) (((A d).pow a).tensor (J d)) C : ℝ) ≤
        (curveDegree (structureMap d) ((A d).tensor (J d)) C : ℝ) := by
  classical
  intro C
  by_cases hc : ∃ x : compactification d,
      Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)
  · obtain ⟨x,hx⟩ := hc
    exact margin_of_contracted (structureMap d) (projection d) (hyperplane d) (J d)
      a ha hample d.sigma d.sigma_pos C x hx
  · by_cases hm : ∃ c : C.scheme,
        (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange
    · obtain ⟨r⟩ := hdata C hc hm
      let := r.field
      let := r.algebra
      let := r.essFiniteType
      exact margin_of_actual_contact_degrees d (structureMap d) (A d) (J d)
        a ha hample C r.y r.x r.coordinates_generate r.trdeg_one
        (scale d).radius (by exact_mod_cast (scale d).radius_pos)
        r.hyperplane_degree r.exceptional_degree
    · exact margin_of_image_outside_chart (structureMap d) (centerIdeal d)
        (projection d) (A d) (J d) (exceptionalInclusion d) (exceptional_presents d)
        a ha hample d.sigma d.sigma_pos C (affineChart d).opensRange
        (centerIdeal_support_subset_chart d) (fun c hh => hm ⟨c,hh⟩)
theorem exists_positive_uniform_margin_of_affine_curve_data
    (a : ℕ) (ha : 1 < a) (hample : (((A d).pow a).tensor (J d)).IsAmple)
    (hdata : ∀ C : IntegralCurve (blowup d),
      (¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) →
      Nonempty (AffineCurveDegreeData d C)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : IntegralCurve (blowup d),
      ε * (curveDegree (structureMap d) (((A d).pow a).tensor (J d)) C : ℝ) ≤
        (curveDegree (structureMap d) ((A d).tensor (J d)) C : ℝ) :=
  ⟨marginCoefficient a d.sigma,marginCoefficient_pos ha d.sigma_pos,
    uniform_margin_of_affine_curve_data d a ha hample hdata⟩
end PiExponent.AdmissibleBlowupMargin
end
end OAI
end

-- 741 · BlowupPresentationRestriction
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
lemma presents_post_toSpec [IsAffine X] (J : LineBundle B)
    (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    PresentsPullbackIdeal (IdealPullback.specIdeal (I.ideal ⟨⊤,isAffineOpen_top X⟩))
      (π ≫ X.isoSpec.hom) J ι := by
  refine ⟨hJ.1,?_⟩
  intro U V e
  rw [InvertibleLocal.image_eq_comap I π J ι hJ U,
    ← IdealPullback.comap_ideal _ (π ≫ X.isoSpec.hom) U V e,
      Scheme.IdealSheafData.comap_comp]
  rw [show (IdealPullback.specIdeal (I.ideal ⟨⊤,isAffineOpen_top X⟩)).comap
    X.isoSpec.hom = I from IdealPullback.specIdeal_comap_toSpec I]
lemma presents_morphismRestrict (J : LineBundle B) (ι : J.sheaf ⟶ O B)
    (hJ : PresentsPullbackIdeal I π J ι) (U : X.affineOpens) :
    PresentsPullbackIdeal (I.comap U.1.ι) (π ∣_ U.1)
      (J.restrict (π ⁻¹ᵁ U.1).ι) (InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι) := by
  refine ⟨@InvertibleLocal.restrictedInclusion_mono _ _ J ι
    (π ⁻¹ᵁ U.1).ι inferInstance hJ.1, ?_⟩
  intro V W hVW
  change ((InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι).val.app
    (Opposite.op V.1)).hom.range = _
  rw [InvertibleLocal.restricted_image_on_chart J ι hJ (π ⁻¹ᵁ U.1).ι V U (by
    rintro _ ⟨x,hx,rfl⟩; exact x.property),
    ← Scheme.IdealSheafData.comap_comp,← morphismRestrict_ι π U.1,
      Scheme.IdealSheafData.comap_comp]
  exact IdealPullback.comap_ideal _ (π ∣_ U.1) V W hVW
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 742 · SectionDivision
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Frames
variable {X : Scheme.{0}}
lemma section_value_naturality {M : X.Modules} (s : O X ⟶ M)
    {U V : X.Opens} (h : V ≤ U) :
    M.presheaf.map (homOfLE h).op (s.app U (1 : Γ(X,U))) =
      s.app V (1 : Γ(X,V)) := by
  have ht := CategoryTheory.congr_fun (s.mapPresheaf.naturality (homOfLE h).op)
    (1 : Γ(X,U))
  change s.app V (X.presheaf.map (homOfLE h).op (1 : Γ(X,U))) =
    M.presheaf.map (homOfLE h).op (s.app U (1 : Γ(X,U))) at ht
  simpa only [map_one] using ht.symm
lemma section_eq_zero_of_top_value {M : X.Modules} (s : O X ⟶ M)
    (hs : s.app ⊤ (1 : Γ(X,⊤)) = 0) : s = 0 := by
  ext U a
  change Γ(X,U) at a
  change s.app U a = 0
  have h := s.app_smul (r := a) (x := (1 : Γ(X,U)))
  change s.app U (a*1 : Γ(X,U)) = a • s.app U (1 : Γ(X,U)) at h
  rw [mul_one] at h
  rw [h, ← section_value_naturality s (show U ≤ ⊤ from le_top), hs,map_zero,smul_zero]
lemma section_eq_zero_of_local_restrictions {M : X.Modules} (s : O X ⟶ M)
    (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ restrictSection U.ι s = 0) : s = 0 := by
  apply section_eq_zero_of_top_value
  let F : (X : TopCat).Sheaf AddCommGrpCat := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  apply TopCat.Presheaf.section_ext F ⊤ (s.app ⊤ (1 : Γ(X,⊤))) 0
  intro x hx
  obtain ⟨U,hxU,hU⟩ := hs x
  have hv : s.app U (1 : Γ(X,U)) = 0 := by
    have ht := congrArg (fun q : O U.toScheme ⟶ M.restrict U.ι =>
      q.app ⊤ (1 : Γ(U.toScheme,⊤))) hU
    change s.app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme,⊤))) = 0 at ht
    rw [map_one] at ht
    have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
      rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Opens.opensRange_ι]
    suffices h : ∀ V : X.Opens, V = U → s.app V (1 : Γ(X,V)) = 0 →
        s.app U (1 : Γ(X,U)) = 0 from h _ htop ht
    intro V he ht
    subst V
    exact ht
  change M.presheaf.germ ⊤ x hx (s.app ⊤ (1 : Γ(X,⊤))) =
    M.presheaf.germ ⊤ x hx 0
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (show U ≤ ⊤ from le_top)) x hxU]
  rw [section_value_naturality s, hv, map_zero, map_zero]
theorem global_division_of_local_lifts {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (s : O X ⟶ N)
    (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ t : O U.toScheme ⟶ M.restrict U.ι,
        (t ≫ (Scheme.Modules.restrictFunctor U.ι).map f) = restrictSection U.ι s) :
    ∃! t : O X ⟶ M, (t ≫ f) = s := by
  have hz : (s ≫ cokernel.π f) = 0 := by
    apply section_eq_zero_of_local_restrictions
    intro x
    obtain ⟨U,hx,t,ht⟩ := hs x
    refine ⟨U,hx,?_⟩
    have hc : restrictSection U.ι (s ≫ cokernel.π f) =
        restrictSection U.ι s ≫ (Scheme.Modules.restrictFunctor U.ι).map (cokernel.π f) := by
      simp only [restrictSection]
      erw [Functor.map_comp, Category.assoc]
    rw [hc, ← ht, Category.assoc, ← Functor.map_comp,cokernel.condition,Functor.map_zero,comp_zero]
  refine ⟨Abelian.monoLift _ s hz,Abelian.monoLift_comp _ s hz,?_⟩
  intro t ht
  apply (cancel_mono f).mp
  rw [ht,Abelian.monoLift_comp]
lemma framed_local_division {M N : X.Modules} (e : M ≅ O X) (d : N ≅ O X)
    (f : M ⟶ N) (s : O X ⟶ N)
    (hs : coefficient d s ∈ Ideal.span {endValue (e.inv ≫ f ≫ d.hom)}) :
    ∃ t : O X ⟶ M, (t ≫ f) = s := by
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hs
  refine ⟨scalarEnd r ≫ e.inv,?_⟩
  apply (cancel_mono d.hom).mp
  apply endValue_injective
  rw [Category.assoc,Category.assoc,endValue_comp,endValue_scalarEnd]
  change r * endValue (e.inv ≫ f ≫ d.hom) = coefficient d s
  rw [mul_comm,← hr]
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 743 · ReesRelativeSections
section
namespace OAI
noncomputable section
namespace PiExponentSeshadri.InvertibleLocal
open CategoryTheory AlgebraicGeometry Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y Z : Scheme.{0}}
lemma frame_ideal [IsAffine X] {I : X.IdealSheafData} {f : Y ⟶ X}
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (h : PresentsPullbackIdeal I f J ι)
    (j : Z ⟶ Y) [IsOpenImmersion j] [IsAffine Z]
    (e : J.sheaf.restrict j ≅ O Z) :
    ((I.comap f).comap j).ideal ⟨⊤,isAffineOpen_top Z⟩ =
      Ideal.span {endValue (e.inv ≫ restrictedInclusion J ι j)} := by
  change _ = Ideal.span {UnitEndomorphism.equation (e.inv ≫ restrictedInclusion J ι j) ⊤}
  rw [← UnitEndomorphism.image_principal _ ⊤, ← restricted_image J ι h j ⟨⊤, isAffineOpen_top Z⟩]
  ext r
  change (∃ s, (restrictedInclusion J ι j).val.app (op ⊤) s = r) ↔
    ∃ s, (restrictedInclusion J ι j).val.app (op ⊤) (e.inv.val.app (op ⊤) s) = r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e.hom.val.app (op ⊤) s, ?_⟩
    have ht : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s :=
      congrArg (fun k : J.sheaf.restrict j ⟶ J.sheaf.restrict j => k.val.app (op ⊤) s) e.hom_inv_id
    rw [ht]; exact hs
  · rintro ⟨s, hs⟩
    exact ⟨e.inv.val.app (op ⊤) s, hs⟩
end PiExponentSeshadri.InvertibleLocal
namespace PiExponentSeshadri.ReesGrading
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SpecMaps
private theorem mono_inv_comp {D : Type*} [Category D] {A B C : D}
    (e : A ≅ B) (f : A ⟶ C) (hf : Mono f) : Mono (e.inv ≫ f) := by
  let := hf
  infer_instance
private theorem map_comp_through {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {U V : D}
    (u : U ⟶ F.obj A) (s : A ⟶ B) (t : B ⟶ T) (v : F.obj T ⟶ V) :
    ((u ≫ F.map s) ≫ F.map t ≫ v) = (u ≫ F.map (s ≫ t)) ≫ v := by
  simp only [Functor.map_comp, Category.assoc]
variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ
theorem relative_generator_section (a : I) :
    ∃ s : O B ⟶ J.sheaf,
      (s ≫ ι) = scalarEnd ((coordinate f) a.val) := by
  let : Mono ι := hJ.1
  obtain ⟨s,hs,-⟩ := global_division_of_local_lifts ι
      (scalarEnd ((coordinate f) a.val)) (by
    intro x
    obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
    let r := endValue (e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι)
    have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
      rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
      exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
    have hmem : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
        (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) ∈ Ideal.span {r} := by
      rw [← hI]
      have he : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
          (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) =
          coordinate (U.1.ι ≫ f) a.val := by
        erw [coefficient, endValue_restrict, endValue_scalarEnd]
        rw [coordinate_comp]
        rfl
      rw [he]
      exact Ideal.mem_map_of_mem _ a.property
    obtain ⟨t,ht⟩ := framed_local_division e (Scheme.Modules.restrictUnitIso U.1.ι)
      ((Scheme.Modules.restrictFunctor U.1.ι).map ι)
      (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) hmem
    exact ⟨U.1,hx,t,ht⟩)
  exact ⟨s,hs⟩
theorem relative_generator_section_open (β : B ⟶ affineBlowup I) (hβ : (β ≫ projection I) = f) (a : I)
    (s : O B ⟶ J.sheaf)
    (hs : (s ≫ ι) = scalarEnd ((coordinate f) a.val)) :
    SectionOpens.isoOpen s = β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
  let : Mono ι := hJ.1
  ext x
  obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
  let g := e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι
  have hg : Mono g := mono_inv_comp e (InvertibleLocal.restrictedInclusion J ι U.1.ι)
    (@InvertibleLocal.restrictedInclusion_mono _ _ J ι U.1.ι inferInstance hJ.1)
  let r := endValue g
  have hr : IsRegular r := @UnitEndomorphism.equation_regular U.1.toScheme g hg ⊤
  have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
    rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
    exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
  let h := principalScheme I U.1.toScheme (coordinate (U.1.ι ≫ f)).hom r hI hr
  have hh : h = U.1.ι ≫ β := by
    apply invertible_unique I h (U.1.ι ≫ β) (U.1.ι ≫ f)
    · exact (principalScheme_projection I U.1.toScheme _ r hI hr).trans (factor _)
    · rw [Category.assoc,hβ]
    · exact InvertibleLocal.invertible_restrict _ _ ⟨J,ι,hJ⟩ U.1.ι
  have hscalar : coefficient e (restrictSection U.1.ι s) * r =
      coordinate (U.1.ι ≫ f) a.val := by
    have hcomp : ((restrictSection U.1.ι s ≫ e.hom) ≫ g) =
        restrictSection U.1.ι (scalarEnd ((coordinate f) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom := by
      dsimp [g,InvertibleLocal.restrictedInclusion]
      simp only [Category.assoc,Iso.hom_inv_id_assoc]
      rw [← hs]
      simp only [restrictSection]
      exact map_comp_through (Scheme.Modules.restrictFunctor U.1.ι)
        (Scheme.Modules.restrictUnitIso U.1.ι).inv s ι
        (Scheme.Modules.restrictUnitIso U.1.ι).hom
    have H := congrArg (endValue (X := U.1.toScheme)) hcomp
    rw [coordinate_comp]
    exact ((endValue_comp (restrictSection U.1.ι s ≫ e.hom) g).symm.trans H).trans
      ((endValue_restrict U.1.ι (scalarEnd ((coordinate f) a.val))).trans
        (congrArg U.1.ι.appTop (endValue_scalarEnd ((coordinate f) a.val))))
  have hc : coefficient e (restrictSection U.1.ι s) =
      BlowupLift.coefficient I (coordinate (U.1.ι ≫ f)).hom r hI a := by
    apply hr.left
    exact (mul_comm _ _).trans (hscalar.trans
      (BlowupLift.mul_coefficient I _ r hI a).symm)
  have hloc : U.1.ι ⁻¹ᵁ SectionOpens.isoOpen s =
      U.1.ι ⁻¹ᵁ β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
    rw [preimage_isoOpen s U.1.ι e,hc]
    have H := principalScheme_preimage I U.1.toScheme _ r hI hr a
    change h ⁻¹ᵁ _ = _ at H
    rw [hh] at H
    exact H.symm
  exact SetLike.ext_iff.mp hloc ⟨x,hx⟩
end
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ
theorem relative_affine_section_cover (hf : IsBlowup (IdealPullback.specIdeal I) f) :
    ∃ s : I → (O B ⟶ J.sheaf),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  classical
  let e : B ≅ affineBlowup I := hf.iso (rees_isBlowup I)
  let : IsIso e.hom := ⟨⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩
  choose s hs using relative_generator_section I f J ι hJ
  have ho a := relative_generator_section_open I f J ι hJ e.hom
    (hf.iso_hom_comp (rees_isBlowup I)) a (s a) (hs a)
  refine ⟨s,?_,fun a => ?_⟩
  · simp only [ho]
    exact e.hom.iSup_preimage_eq_top (iSup_generator_basicOpen I)
  · rw [ho]
    exact @IsAffineOpen.preimage_of_isIso B (affineBlowup I) _
      (Proj.isAffineOpen_basicOpen (piece I) (generator I a) (generator_mem I a)
        (by decide : 0 < (1:ℕ))) e.hom e.isIso_hom
end PiExponentSeshadri.ReesGrading
end
end OAI
end

-- 744 · BlowupAffineSections
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
theorem IsBlowup.affine_section_cover [IsAffine X] (hπ : IsBlowup I π)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ (α : Type) (s : α → (O B ⟶ J.sheaf)),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  let A := I.ideal ⟨⊤,isAffineOpen_top X⟩
  have hp := hπ.postIso X.isoSpec (IdealPullback.specIdeal A)
    (IdealPullback.specIdeal_comap_toSpec I)
  obtain ⟨s,hs,ha⟩ := ReesGrading.relative_affine_section_cover A
    (π ≫ X.isoSpec.hom) J ι (presents_post_toSpec J ι hJ) hp
  exact ⟨A,s,hs,ha⟩
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 745 · MixedSectionOpenExtension
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}
theorem LineBundle.mixed_section_open_extension [IsIntegral X] [CompactSpace X]
    (L M : LineBundle X) (s : O X ⟶ L.sheaf)
    (hne : (sectionOpen X s : Set X).Nonempty)
    (w : O (sectionOpen X s).toScheme ⟶ M.sheaf.restrict (sectionOpen X s).ι) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t = (sectionOpen X s).ι ''ᵁ isoOpen w := by
  let U := sectionOpen X s
  obtain ⟨N,hN⟩ := L.divisible_mixed_extension M s hne (openSectionEquiv M.sheaf U w)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht,hv⟩ := hN n hn
  have hi : IsIso (restrictSection U.ι (powerSection s (n+1))) :=
    isIso_restricted_section _ _ (L.sectionOpen_power s (by omega))
  have hpre : U.ι ⁻¹ᵁ isoOpen t = isoOpen w := by
    rw [← isoOpen_restrictSection]
    have hval := mixed_value_restrict U (powerSection s (n+1)) w t hv
    have hpost := isoOpen_postcomp (tensorSection (restrictSection U.ι (powerSection s (n+1))) w)
      (moduleTensorRestrict U (L.pow (n+1)).sheaf M.sheaf).symm
    have hopen := section_open ((L.pow (n+1)).restrict U.ι) (M.restrict U.ι)
      (restrictSection U.ι (powerSection s (n+1))) w
    refine (congrArg isoOpen hval).trans (hpost.trans (hopen.trans ?_))
    have he : isoOpen (restrictSection U.ι (powerSection s (n+1))) = ⊤ := by
      apply top_unique
      intro x _
      apply (mem_isoOpen_iff _ x).mpr
      exact ⟨⊤, trivial, by infer_instance⟩
    exact (congrArg (fun V : U.toScheme.Opens => V ⊓ isoOpen w) he).trans (top_inf_eq _)
  refine ⟨t,?_⟩
  change isoOpen t = _
  rw [← hpre,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  exact (inf_eq_right.mpr ht).symm
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 746 · RelativeAffineSectionAmple
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens PiExponentSeshadri.Projective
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
    erw [hw]; trivial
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
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 747 · BlowupAmpleTwist
section
namespace OAI
noncomputable section
namespace PiExponentSeshadri.Geometry
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens PiExponentSeshadri.Projective
variable {X : Scheme.{0}}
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
theorem IsBlowup.exists_ample_exceptional_power_gt_one
    [IsIntegral B] [CompactSpace B] [CompactSpace X]
    (hπ : IsBlowup I π) (L : LineBundle X) (hL : L.IsAmple)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ a : ℕ, 1 < a ∧ (((L.pullback π).pow a).tensor J).IsAmple := by
  obtain ⟨a,N,ha,h⟩ := hπ.eventual_ample_exceptional_twist L hL J ι hJ
  refine ⟨a*(N+2), ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right (N+2) (Nat.succ_le_of_lt ha)
    omega
  · apply PiExponent.AmpleIso.isAmple_of_sheaf_iso _ _ _ (h (N+1) (by omega))
    exact moduleTensorIso
      ((modulePowFunctor (N+2)).mapIso (PullbackTensor.powIso π L a) ≪≫
        linePowerMul (L.pullback π) a (N+2)) (Iso.refl _)
end PiExponentSeshadri.Geometry
namespace PiExponentSeshadri.BlowupGluing
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
theorem exists_ample_exceptional_power_gt_one (I : X.IdealSheafData)
    (hI : I.support ≠ ⊤) (L : LineBundle X) (hL : L.IsAmple) :
    ∃ a : ℕ, 1 < a ∧
      (((L.pullback (projection I)).pow a).tensor (exceptionalLineBundle I)).IsAmple := by
  let := scheme_isIntegral I hI
  let : CompactSpace (scheme I) := QuasiCompact.compactSpace_of_compactSpace (projection I)
  exact (isBlowup I).exists_ample_exceptional_power_gt_one L hL
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I)
end PiExponentSeshadri.BlowupGluing
end
end OAI
end

-- 748 · AdmissibleBlowupPolarization
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
theorem exists_ampleExponent : ∃ a : ℕ, 1 < a ∧ (((A d).pow a).tensor (J d)).IsAmple :=
  PiExponentSeshadri.BlowupGluing.exists_ample_exceptional_power_gt_one
    (centerIdeal d) (centerIdeal_support_ne_top d) (hyperplane d) (hyperplane_ample d)
public def ampleExponent : ℕ := (exists_ampleExponent d).choose
theorem ampleExponent_gt_one : 1 < ampleExponent d := (exists_ampleExponent d).choose_spec.1
public def H : LineBundle (blowup d) := ((A d).pow (ampleExponent d)).tensor (J d)
theorem H_ample : (H d).IsAmple := (exists_ampleExponent d).choose_spec.2
public def interpolationBundle : LineBundle (blowup d) := (A d).tensor (J d)
public def uniformMargin : ℝ := BlowupCurveMargin.marginCoefficient (ampleExponent d) d.sigma
theorem uniformMargin_pos : 0 < uniformMargin d :=
  BlowupCurveMargin.marginCoefficient_pos (ampleExponent_gt_one d) d.sigma_pos
theorem uniform_curve_margin_of_affine_curve_data
    (hdata : ∀ C : IntegralCurve (blowup d),
      (¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) →
      Nonempty (AdmissibleBlowupMargin.AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (blowup d),
      uniformMargin d * (curveDegree (structureMap d) (H d) C : ℝ) ≤
        (curveDegree (structureMap d) (interpolationBundle d) C : ℝ) :=
  AdmissibleBlowupMargin.uniform_margin_of_affine_curve_data d (ampleExponent d)
    (ampleExponent_gt_one d) (H_ample d) hdata
end PiExponent.AdmissibleBlowupGeometry
end
end OAI
end

-- 749 · CurveBlowupImageBase
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}
theorem integral_scheme_image (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] : IsIntegral f.image := by
  let hred (U : Y.affineOpens) : _root_.IsReduced (Γ(Y,U.1) ⧸ f.ker.ideal U) := by
    rw [Scheme.Hom.ker_apply]
    exact isReduced_of_injective (RingHom.kerLift (f.app U.1).hom)
      (RingHom.kerLift_injective (f.app U.1).hom)
  let : ∀ U, AlgebraicGeometry.IsReduced (f.ker.subschemeCover.openCover.X U) := by
    intro U
    change IsReduced (Spec (.of (Γ(Y,U.1) ⧸ f.ker.ideal U)))
    exact (affine_isReduced_iff _).mpr (hred U)
  let : IsReduced f.image := IsReduced.of_openCover f.image f.ker.subschemeCover.openCover
  have hi : IsIrreducible (Set.range f.toImage) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := X)).image f.toImage
        f.toImage.continuous.continuousOn
  let : IrreducibleSpace f.image := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set f.image)
    rw [← f.toImage.denseRange.closure_range]
    exact hi.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end PiExponentSeshadri.Geometry
namespace PiExponent.CurveBlowupImage
open PiExponentSeshadri.Geometry
variable {C X B : Scheme.{0}}
theorem toImage_isProper (f : C ⟶ X) [IsProper f] : IsProper f.toImage := by
  let : IsProper (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  exact IsProper.of_comp f.toImage f.imageι
theorem toImage_restrict_isIso (f : C ⟶ X) [IsProper f] [IsIntegral C]
    (U : X.Opens) [IsClosedImmersion (f ∣_ U)] :
    IsIso (f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) := by
  let := integral_scheme_image f
  let : IsClosedImmersion
      ((f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) ≫ (f.imageι ∣_ U)) := by
    rw [← morphismRestrict_comp]
    exact Eq.mpr (congrArg (fun k : C ⟶ X => IsClosedImmersion (k ∣_ U))
      f.toImage_imageι) (inferInstance : IsClosedImmersion (f ∣_ U))
  let := IsClosedImmersion.of_comp_isClosedImmersion
    (f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) (f.imageι ∣_ U)
  let : IsDominant (f.toImage ∣_ (f.imageι ⁻¹ᵁ U)) :=
    IsZariskiLocalAtTarget.restrict (inferInstance : IsDominant f.toImage) _
  exact isIso_of_isClosedImmersion_of_surjective _
theorem restricted_curve_isClosedImmersion (π : B ⟶ X)
    (C : NumericalAmpleness.IntegralCurve B) (U : X.Opens) [IsIso (π ∣_ U)] :
    IsClosedImmersion ((C.embedding ≫ π) ∣_ U) := by
  rw [morphismRestrict_comp]
  exact IsClosedImmersion.comp (C.embedding ∣_ π ⁻¹ᵁ U) (π ∣_ U)
theorem genericPoint_eq_of_isDominant (f : C ⟶ X)
    [IsIntegral C] [IsIntegral X] [IsDominant f] :
    f (genericPoint C) = genericPoint X := by
  apply IsGenericPoint.eq _ (genericPoint_spec X)
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec C).image f.continuous
theorem stalkMap_isIso_of_restrict (f : C ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] (x : C) (hx : f x ∈ U) : IsIso (f.stalkMap x) := by
  let q : (f ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  have hi : IsIso (((f ⁻¹ᵁ U).ι ≫ f).stalkMap q) := by
    rw [← morphismRestrict_ι]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at hi
  change IsIso (f.stalkMap x ≫ (f ⁻¹ᵁ U).ι.stalkMap q) at hi
  have hq : IsIso ((f ⁻¹ᵁ U).ι.stalkMap q) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp
      (inferInstance : IsOpenImmersion (f ⁻¹ᵁ U).ι)).2 q
  exact @IsIso.of_isIso_comp_right CommRingCat _ _ _ _
    (f.stalkMap x) ((f ⁻¹ᵁ U).ι.stalkMap q) hq hi
end PiExponent.CurveBlowupImage
end
end OAI
end

-- 750 · CurveImageOpenLocus
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace PiExponent.CurveBlowupImage
variable {C X : Scheme.{0}}
theorem nonconstant_of_closedImmersion_on_open (f : C ⟶ X)
    (hdim : topologicalKrullDim C = 1) (U : X.Opens)
    [IsClosedImmersion (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    ¬ ∃ x : X, Set.range f ⊆ {x} := by
  rintro ⟨x, hx⟩
  have he : ∀ c : C, f c = x := fun c => hx ⟨c, rfl⟩
  obtain ⟨q⟩ := hU
  have hxU : x ∈ U := (he q.1) ▸ q.2
  let : Subsingleton C := ⟨fun a b => by
    have ha : f a ∈ U := (he a).symm ▸ hxU
    have hb : f b ∈ U := (he b).symm ▸ hxU
    have hab : (f ∣_ U) (⟨a,ha⟩ : (f ⁻¹ᵁ U).toScheme) =
        (f ∣_ U) (⟨b,hb⟩ : (f ⁻¹ᵁ U).toScheme) := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe f U ⟨a, ha⟩).trans
        ((he a).trans ((he b).symm.trans (morphismRestrict_base_coe f U ⟨b, hb⟩).symm))
    exact congrArg Subtype.val ((f ∣_ U).isEmbedding.injective hab)⟩
  have hh := topologicalKrullDim_zero_of_discreteTopology C
  rw [hdim] at hh
  norm_num at hh
theorem exists_image_outside_closed_points [IsIntegral C] (f : C ⟶ X)
    (Z : Set X) (hZ : ∀ x ∈ Z, IsClosed ({x} : Set X))
    (hn : ¬ ∃ x : X, Set.range f ⊆ {x}) : ∃ c : C, f c ∉ Z := by
  by_contra h
  push Not at h
  have hc := hZ (f (genericPoint C)) (h (genericPoint C))
  apply hn
  refine ⟨f (genericPoint C), ?_⟩
  rintro _ ⟨c,rfl⟩
  have hh := ((genericPoint_spec C).specializes (Set.mem_univ c)).map f.continuous
  have hm := hh.mem_closure
  rwa [hc.closure_eq] at hm
end PiExponent.CurveBlowupImage
end
end OAI
end

-- 751 · CurveProperImageDimension
section
namespace OAI
noncomputable section
namespace PiExponent.CurveProperImageDimension
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
universe u
theorem genericPoint_map {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    (f : C ⟶ Y) [IsDominant f] : f (genericPoint C) = genericPoint Y := by
  have h : IsGenericPoint (f (genericPoint C)) (Set.univ : Set Y) := by
    simpa only [Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec C).image f.continuous
  exact h.eq (genericPoint_spec Y)
theorem target_nongeneric_isClosed {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    (f : C ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim C ≤ 1) (y : Y) (hy : y ≠ genericPoint Y) :
    IsClosed ({y} : Set Y) := by
  obtain ⟨c, rfl⟩ := f.surjective y
  have hc : c ≠ genericPoint C := by
    intro heq
    apply hy
    rw [heq, genericPoint_map f]
  simpa only [Set.image_singleton] using f.isClosedMap {c}
    (CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint C hdim c hc)
theorem dimension_eq_one_of_proper_dominant {C Y : Scheme.{u}}
    [IsIntegral C] [IsIntegral Y] [Nontrivial Y]
    (f : C ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim C ≤ 1) : topologicalKrullDim Y = 1 := by
  let : PartialOrder Y := specializationOrder Y
  change Order.krullDim (IrreducibleCloseds Y) = 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  have hle := (Order.krullDim_le_one_iff_forall_isMin (α := Y)).mpr (by
    intro y hy z hzy
    have hclosed := target_nongeneric_isClosed f hdim y hy
    have hz : z ∈ closure ({y} : Set Y) := specializes_iff_mem_closure.mp hzy
    rw [hclosed.closure_eq] at hz
    exact (show z = y from hz).symm.le)
  have hge := (Order.one_le_krullDim_iff (α := Y)).mpr (by
    obtain ⟨y, hy⟩ := exists_ne (⊤ : Y)
    exact ⟨y, ⊤, lt_top_iff_ne_top.mpr hy⟩)
  exact le_antisymm hle hge
theorem image_dimension_eq_one {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) [IsProper f] [IsIntegral f.image] [Nontrivial f.image]
    (hdim : topologicalKrullDim C = 1) : topologicalKrullDim f.image = 1 := by
  have : IsProper (f.toImage ≫ f.imageι) := by
    rw [Scheme.Hom.toImage_imageι]
    infer_instance
  let : IsProper f.toImage := IsProper.of_comp f.toImage f.imageι
  exact dimension_eq_one_of_proper_dominant f.toImage hdim.le
theorem image_nontrivial_of_nonconstant {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) (hnonconstant : ¬ ∃ x : X, Set.range f ⊆ {x}) : Nontrivial f.image := by
  classical
  by_contra h
  let : Subsingleton f.image := not_nontrivial_iff_subsingleton.mp h
  apply hnonconstant
  refine ⟨f (genericPoint C), ?_⟩
  rintro _ ⟨c, rfl⟩
  change f c = f (genericPoint C)
  have hc : f.toImage c = f.toImage (genericPoint C) := Subsingleton.elim _ _
  have he := congrArg f.imageι hc
  simpa only [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι] using he
theorem image_dimension_eq_one_of_nonconstant {C X : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ X) [IsProper f] [IsIntegral f.image]
    (hdim : topologicalKrullDim C = 1)
    (hnonconstant : ¬ ∃ x : X, Set.range f ⊆ {x}) : topologicalKrullDim f.image = 1 := by
  let : Nontrivial f.image := image_nontrivial_of_nonconstant f hnonconstant
  exact image_dimension_eq_one f hdim
end PiExponent.CurveProperImageDimension
end
end OAI
end

-- 752 · OpenIsoFunctionField
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace PiExponent.CurveBlowupImage
variable {C X : Scheme.{0}} [IsIntegral C] [IsIntegral X]
public def functionFieldMap (f : C ⟶ X) [IsDominant f] : X.functionField ⟶ C.functionField :=
  eqToHom (congrArg (fun x => X.presheaf.stalk x)
    (genericPoint_eq_of_isDominant f).symm) ≫ f.stalkMap (genericPoint C)
theorem functionFieldMap_isIso (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    IsIso (functionFieldMap f) := by
  have hx : f (genericPoint C) ∈ U := by
    apply ((genericPoint_spec C).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr
    obtain ⟨q⟩ := hU
    exact ⟨q.1, trivial, q.2⟩
  let := stalkMap_isIso_of_restrict f U (genericPoint C) hx
  unfold functionFieldMap
  infer_instance
public def functionFieldIso (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    X.functionField ≅ C.functionField :=
  letI := functionFieldMap_isIso f U hU
  asIso (functionFieldMap f)
private theorem eqToHom_fromSpecStalk_m752 (X : Scheme.{0}) {x y : X} (h : x = y) :
    (Spec.map (eqToHom (congrArg (fun z => X.presheaf.stalk z) h)) ≫
      X.fromSpecStalk x) = X.fromSpecStalk y := by
  subst y
  simp
theorem functionFieldMap_fromSpecStalk (f : C ⟶ X) [IsDominant f] :
    (Spec.map (functionFieldMap f) ≫ X.fromSpecStalk (genericPoint X)) =
      C.fromSpecStalk (genericPoint C) ≫ f := by
  unfold functionFieldMap
  rw [Spec.map_comp, Category.assoc,
    eqToHom_fromSpecStalk_m752 X (genericPoint_eq_of_isDominant f).symm]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk f
theorem functionFieldIso_fromSpecStalk (f : C ⟶ X) [IsDominant f]
    (U : X.Opens) [IsIso (f ∣_ U)] (hU : Nonempty (f ⁻¹ᵁ U)) :
    (Spec.map (functionFieldIso f U hU).hom ≫ X.fromSpecStalk (genericPoint X)) =
      C.fromSpecStalk (genericPoint C) ≫ f :=
  functionFieldMap_fromSpecStalk f
end PiExponent.CurveBlowupImage
end
end OAI
end

-- 753 · CurveBlowupImage
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace PiExponent.CurveBlowupImage
open PiExponentSeshadri.Geometry
variable {X B : Scheme.{0}}
public def imageCurve (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    NumericalAmpleness.IntegralCurve X :=
  let f := C.embedding ≫ π
  letI := integral_scheme_image f
  { scheme := f.image
    embedding := f.imageι
    closedImmersion := inferInstance
    integral := inferInstance
    dimension := CurveProperImageDimension.image_dimension_eq_one_of_nonconstant
      f C.dimension hn }
public def imageMap (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    C.scheme ⟶ (imageCurve π C hn).scheme := (C.embedding ≫ π).toImage
@[simp] theorem imageMap_comp (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    (imageMap π C hn ≫ (imageCurve π C hn).embedding) = C.embedding ≫ π :=
  (C.embedding ≫ π).toImage_imageι
public instance imageMap_isProper (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    IsProper (imageMap π C hn) := toImage_isProper _
public instance imageMap_isDominant (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    IsDominant (imageMap π C hn) := by
  change IsDominant (C.embedding ≫ π).toImage
  infer_instance
theorem imageMap_isFinite (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B) [NoetherianSpace C.scheme]
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x}) :
    IsFinite (imageMap π C hn) := by
  let : Nontrivial (imageCurve π C hn).scheme :=
    CurveProperImageDimension.image_nontrivial_of_nonconstant (C.embedding ≫ π) hn
  exact CurveMorphismFinite.isFinite_of_proper_dominant (imageMap π C hn) C.dimension.le
theorem imageMap_restrict_isIso (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) [IsIso (π ∣_ U)] :
    IsIso (imageMap π C hn ∣_ ((imageCurve π C hn).embedding ⁻¹ᵁ U)) := by
  let := restricted_curve_isClosedImmersion π C U
  exact toImage_restrict_isIso (C.embedding ≫ π) U
theorem imageMap_preimage_nonempty (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) (hU : ∃ c : C.scheme, (C.embedding ≫ π) c ∈ U) :
    Nonempty (imageMap π C hn ⁻¹ᵁ ((imageCurve π C hn).embedding ⁻¹ᵁ U)) := by
  obtain ⟨c, hc⟩ := hU
  refine ⟨⟨c, ?_⟩⟩
  change (imageCurve π C hn).embedding (imageMap π C hn c) ∈ U
  simpa only [← Scheme.Hom.comp_apply, imageMap_comp] using hc
public def imageFunctionFieldIso (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) [IsIso (π ∣_ U)]
    (hU : ∃ c : C.scheme, (C.embedding ≫ π) c ∈ U) :
    (imageCurve π C hn).scheme.functionField ≅ C.scheme.functionField :=
  letI := imageMap_restrict_isIso π C hn U
  functionFieldIso (imageMap π C hn) ((imageCurve π C hn).embedding ⁻¹ᵁ U)
    (imageMap_preimage_nonempty π C hn U hU)
theorem imageFunctionFieldIso_generic (π : B ⟶ X) [IsProper π]
    (C : NumericalAmpleness.IntegralCurve B)
    (hn : ¬ ∃ x : X, Set.range (C.embedding ≫ π) ⊆ {x})
    (U : X.Opens) [IsIso (π ∣_ U)]
    (hU : ∃ c : C.scheme, (C.embedding ≫ π) c ∈ U) :
    (Spec.map (imageFunctionFieldIso π C hn U hU).hom ≫
      (imageCurve π C hn).scheme.fromSpecStalk
        (genericPoint (imageCurve π C hn).scheme) ≫
      (imageCurve π C hn).embedding) =
    C.scheme.fromSpecStalk (genericPoint C.scheme) ≫ C.embedding ≫ π := by
  have h := functionFieldMap_fromSpecStalk (imageMap π C hn)
  change (Spec.map (functionFieldMap (imageMap π C hn)) ≫ _ ≫ _) = _
  rw [← Category.assoc, h, Category.assoc, imageMap_comp]
theorem blowup_restrict_isIso {I : X.IdealSheafData} {π : B ⟶ X}
    (hπ : IsBlowup I π) : IsIso (π ∣_ I.support.compl) := by
  apply (hπ.morphismRestrict I.support.compl).isIso_of_invertible
  have he : I.comap (Scheme.Opens.ι (X := X) I.support.compl) = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    change (x.val ∈ I.support ↔ False)
    exact iff_false_intro x.property
  rw [he]
  exact invertible_top _
end PiExponent.CurveBlowupImage
end
end OAI
end

-- 754 · AdmissibleCurveImage
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace PiExponent.AdmissibleCurveImage
open AdmissibleBlowupGeometry CurveBlowupImage
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
theorem center_point_isClosed (x : compactification d)
    (hx : x ∈ (centerIdeal d).support) : IsClosed ({x} : Set (compactification d)) := by
  change x ∈ ((centerIdeal d).support : Set (compactification d)) at hx
  rw [centerIdeal_support d] at hx
  obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hx
  let q := CompactLogJetIdeal.point (d.curveCenters j) ≫ affineChart d
  let : IsClosedImmersion q := CompactJetIdeal.section_isClosedImmersion
    (compactificationStructureMap d) q (by
      dsimp [q]
      rw [Category.assoc, affineChart_over, CompactLogJetIdeal.point_section])
  have he : Set.range q = {q z} := by
    ext x
    constructor
    · rintro ⟨z',rfl⟩
      exact congrArg q (Subsingleton.elim z' z)
    · rintro rfl
      exact ⟨z,rfl⟩
  rw [← he]
  exact q.isClosedEmbedding.isClosed_range
theorem meets_center_complement (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :
    ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (centerIdeal d).support.compl :=
  exists_image_outside_closed_points (C.embedding ≫ projection d)
    (centerIdeal d).support (center_point_isClosed d) hn
public instance projection_restrict_isIso :
    IsIso (projection d ∣_ (centerIdeal d).support.compl) :=
  blowup_restrict_isIso (isBlowup d)
public abbrev imageCurve (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :=
  CurveBlowupImage.imageCurve (projection d) C hn
public def functionFieldIso (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :
    (imageCurve d C hn).scheme.functionField ≅ C.scheme.functionField :=
  imageFunctionFieldIso (projection d) C hn (centerIdeal d).support.compl
    (meets_center_complement d C hn)
theorem functionFieldIso_generic (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}) :
    (Spec.map (functionFieldIso d C hn).hom ≫
      (imageCurve d C hn).scheme.fromSpecStalk (genericPoint (imageCurve d C hn).scheme) ≫
      (imageCurve d C hn).embedding) =
    C.scheme.fromSpecStalk (genericPoint C.scheme) ≫ C.embedding ≫ projection d :=
  imageFunctionFieldIso_generic (projection d) C hn (centerIdeal d).support.compl
    (meets_center_complement d C hn)
theorem image_meets_chart (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x})
    (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) :
    ∃ c : (imageCurve d C hn).scheme,
      (imageCurve d C hn).embedding c ∈ (affineChart d).opensRange := by
  obtain ⟨c,hc⟩ := hm
  refine ⟨CurveBlowupImage.imageMap (projection d) C hn c, ?_⟩
  simpa only [← Scheme.Hom.comp_apply, CurveBlowupImage.imageMap_comp] using hc
end PiExponent.AdmissibleCurveImage
end
end OAI
end

-- 755 · CurveImageAffineCoordinates
section
namespace OAI
noncomputable section
namespace PiExponent.CurveImageAffineCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C X : Scheme.{0}} [IsIntegral C]
variable {ι : Type}
theorem preimage_surjective {R S : CommRingCat}
    (q : Spec S ⟶ Spec R) [IsClosedImmersion q] :
    Function.Surjective (Spec.preimage q) := by
  have he : Spec.preimage q = (Scheme.ΓSpecIso R).inv ≫ q.appTop ≫
      (Scheme.ΓSpecIso S).hom := by
    have h : Spec.preimage q = (Scheme.ΓSpecIso R).inv ≫
        (Spec.map (Spec.preimage q)).appTop ≫ (Scheme.ΓSpecIso S).hom := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    simpa only [Spec.map_preimage] using h
  rw [he]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).surjective.comp
    ((q.app_surjective ⊤ (isAffineOpen_top _)).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).surjective)
public def presentation (p : C ⟶ Spec (.of ℂ)) (U : C.affineOpens)
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ)))
    (hq : (q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))) =
      U.2.fromSpec ≫ p) :
    letI := IntegralAffineOpenDimension.chartAlgebra p U
    MvPolynomial ι ℂ →ₐ[ℂ] Γ(C,U.1) := by
  letI := IntegralAffineOpenDimension.chartAlgebra p U
  refine ⟨(Spec.preimage q).hom,?_⟩
  intro c
  have h : (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ) ≫
      Spec.preimage q) = Spec.preimage (U.2.fromSpec ≫ p) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact hq
  exact congrArg (fun φ : CommRingCat.of ℂ ⟶ Γ(C,U.1) => φ c) h
public def coordinates (U : C.affineOpens) [Nonempty U.1]
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ))) : ι → C.functionField :=
  fun i => C.germToFunctionField U.1 ((Spec.preimage q) (MvPolynomial.X i))
theorem field_properties [Finite ι] (p : C ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p]
    (hdim : topologicalKrullDim C = 1) (U : C.affineOpens) [Nonempty U.1]
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ))) [IsClosedImmersion q]
    (hq : (q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))) =
      U.2.fromSpec ≫ p) :
    letI := IntegralAffineOpenDimension.functionFieldAlgebra p
    Algebra.EssFiniteType ℂ C.functionField ∧ Algebra.trdeg ℂ C.functionField = 1 ∧
      IntermediateField.adjoin ℂ (Set.range (coordinates U q)) = ⊤ := by
  let := IntegralAffineOpenDimension.chartAlgebra p U
  let := IntegralAffineOpenDimension.functionFieldAlgebra p
  let := IntegralAffineOpenDimension.chart_functionField_scalarTower p U
  let := functionField_isFractionRing_of_isAffineOpen C U.1 U.2
  have hdimA : ringKrullDim Γ(C,U.1) = 1 :=
    (IntegralAffineOpenDimension.affine_ring_dimension_eq p U).trans hdim
  exact CurveGeometricFunctionField.of_surjective_coordinates ℂ Γ(C,U.1) C.functionField
    (presentation p U q hq) (preimage_surjective q) hdimA
theorem coordinates_generic_map
    (p : C ⟶ Spec (.of ℂ)) (U : C.affineOpens) [Nonempty U.1]
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ)))
    (hq : (q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))) =
      U.2.fromSpec ≫ p)
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) (i : C ⟶ X)
    (hchart : (q ≫ j) = U.2.fromSpec ≫ i) :
    letI := IntegralAffineOpenDimension.functionFieldAlgebra p
    (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (coordinates U q)).toRingHom) ≫ j) =
      C.fromSpecStalk (genericPoint C) ≫ i := by
  let := IntegralAffineOpenDimension.chartAlgebra p U
  let := IntegralAffineOpenDimension.functionFieldAlgebra p
  let := IntegralAffineOpenDimension.chart_functionField_scalarTower p U
  have he : (MvPolynomial.aeval (coordinates U q)).toRingHom =
      (C.germToFunctionField U.1).hom.comp (Spec.preimage q).hom := by
    apply congrArg AlgHom.toRingHom
      (show MvPolynomial.aeval (coordinates U q) =
        (IsScalarTower.toAlgHom ℂ Γ(C,U.1) C.functionField).comp (presentation p U q hq) from ?_)
    apply MvPolynomial.algHom_ext
    intro a
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  rw [he, ← CommRingCat.hom_comp, CommRingCat.ofHom_hom, Spec.map_comp,
    Spec.map_preimage, Category.assoc, hchart, ← Category.assoc,
    IntegralAffineOpenDimension.germToFunctionField_fromSpec]
theorem transport_field_properties {F E : Type} [Field F] [Field E]
    [Algebra ℂ F] [Algebra ℂ E] [Algebra.EssFiniteType ℂ F]
    (e : F ≃ₐ[ℂ] E) (x : ι → F)
    (hd : Algebra.trdeg ℂ F = 1)
    (hx : IntermediateField.adjoin ℂ (Set.range x) = ⊤) :
    Algebra.EssFiniteType ℂ E ∧ Algebra.trdeg ℂ E = 1 ∧
      IntermediateField.adjoin ℂ (Set.range (e ∘ x)) = ⊤ := by
  refine ⟨Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective,
    e.trdeg_eq.symm.trans hd, ?_⟩
  rw [Set.range_comp]
  change IntermediateField.adjoin ℂ (e.toAlgHom '' Set.range x) = ⊤
  rw [← IntermediateField.adjoin_map ℂ (Set.range x) e.toAlgHom, hx,
    ← AlgHom.fieldRange_eq_map]
  exact e.fieldRange_eq_top
public def fieldAlgEquiv {D : Scheme.{0}} [IsIntegral D]
    (pC : C ⟶ Spec (.of ℂ)) (pD : D ⟶ Spec (.of ℂ))
    (e : C.functionField ≅ D.functionField)
    (he : (Spec.map e.hom ≫ C.fromSpecStalk (genericPoint C) ≫ pC) =
      D.fromSpecStalk (genericPoint D) ≫ pD) :
    letI := IntegralAffineOpenDimension.functionFieldAlgebra pC
    letI := IntegralAffineOpenDimension.functionFieldAlgebra pD
    C.functionField ≃ₐ[ℂ] D.functionField := by
  letI := IntegralAffineOpenDimension.functionFieldAlgebra pC
  letI := IntegralAffineOpenDimension.functionFieldAlgebra pD
  refine { e.commRingCatIsoToRingEquiv with commutes' := ?_ }
  intro c
  have h : (Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ pC) ≫ e.hom) =
      Spec.preimage (D.fromSpecStalk (genericPoint D) ≫ pD) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact he
  exact congrArg (fun φ : CommRingCat.of ℂ ⟶ D.functionField => φ c) h
end PiExponent.CurveImageAffineCoordinates
end
end OAI
end

-- 756 · CurveImageAffineChart
section
namespace OAI
noncomputable section
namespace PiExponent.CurveImageAffineCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C X : Scheme.{0}} {ι : Type}
public def affinePart (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] : C.affineOpens :=
  ⟨i ⁻¹ᵁ j.opensRange, (isAffineOpen_opensRange j).preimage i⟩
public def affinePresentation (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] :
    Spec Γ(C,(affinePart i j).1) ⟶ Spec (.of (MvPolynomial ι ℂ)) :=
  (affinePart i j).2.isoSpec.inv ≫ (i ∣_ j.opensRange) ≫ j.isoOpensRange.inv
public instance affinePresentation_isClosedImmersion (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] :
    IsClosedImmersion (affinePresentation i j) := by
  unfold affinePresentation
  have hcomp : IsClosedImmersion ((i ∣_ j.opensRange) ≫ j.isoOpensRange.inv) :=
    IsClosedImmersion.comp _ _
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance hcomp
theorem affinePresentation_comp (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j] :
    (affinePresentation i j ≫ j) = (affinePart i j).2.fromSpec ≫ i := by
  unfold affinePresentation IsAffineOpen.fromSpec
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => (affinePart i j).2.isoSpec.inv ≫ k)
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => (i ∣_ j.opensRange) ≫ k)
          (Scheme.Hom.isoOpensRange_inv_comp j)).trans
          (morphismRestrict_ι i j.opensRange)))).trans
      (Category.assoc _ _ _).symm)
theorem affinePresentation_over (p : X ⟶ Spec (.of ℂ))
    (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j]
    (hj : (j ≫ p) = Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))) :
    (affinePresentation i j ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))) =
      (affinePart i j).2.fromSpec ≫ i ≫ p := by
  rw [← hj, ← Category.assoc, affinePresentation_comp, Category.assoc]
theorem affinePart_nonempty (i : C ⟶ X) [IsClosedImmersion i]
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) [IsOpenImmersion j]
    (h : ∃ c : C, i c ∈ j.opensRange) : Nonempty (affinePart i j).1 := by
  obtain ⟨c,hc⟩ := h
  exact ⟨⟨c,hc⟩⟩
end PiExponent.CurveImageAffineCoordinates
end
end OAI
end

-- 757 · AdmissibleCurveCoordinates
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleCurveCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry
open CurveImageAffineCoordinates
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
variable (C : NumericalAmpleness.IntegralCurve (blowup d))
variable (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x})
public abbrev imageCurve := AdmissibleCurveImage.imageCurve d C hn
public abbrev sourceStructure := C.embedding ≫ structureMap d
public abbrev imageStructure := (imageCurve d C hn).embedding ≫ compactificationStructureMap d
public noncomputable abbrev sourceAlgebra : Algebra ℂ C.scheme.functionField :=
  IntegralAffineOpenDimension.functionFieldAlgebra (sourceStructure d C)
public noncomputable abbrev imageAlgebra :
    Algebra ℂ (imageCurve d C hn).scheme.functionField :=
  IntegralAffineOpenDimension.functionFieldAlgebra (imageStructure d C hn)
public def fieldEquiv :
    letI := imageAlgebra d C hn
    letI := sourceAlgebra d C
    (imageCurve d C hn).scheme.functionField ≃ₐ[ℂ] C.scheme.functionField :=
  fieldAlgEquiv (imageStructure d C hn) (sourceStructure d C)
    (AdmissibleCurveImage.functionFieldIso d C hn) (by
      simpa only [imageStructure, sourceStructure, structureMap, Category.assoc] using
        congrArg (fun f => f ≫ compactificationStructureMap d)
          (AdmissibleCurveImage.functionFieldIso_generic d C hn))
public abbrev chart := affinePart (imageCurve d C hn).embedding (affineChart d)
public abbrev chartPresentation := affinePresentation (imageCurve d C hn).embedding (affineChart d)
variable (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange)
include hm in
theorem chart_nonempty : Nonempty (chart d C hn).1 :=
  affinePart_nonempty _ _ (AdmissibleCurveImage.image_meets_chart d C hn hm)
public def imageCoordinates : Fin (d.m+1) → (imageCurve d C hn).scheme.functionField :=
  letI := chart_nonempty d C hn hm
  CurveImageAffineCoordinates.coordinates (chart d C hn) (chartPresentation d C hn)
public def coordinates : Fin (d.m+1) → C.scheme.functionField :=
  letI := imageAlgebra d C hn
  letI := sourceAlgebra d C
  fieldEquiv d C hn ∘ imageCoordinates d C hn hm
public def y : C.scheme.functionField := coordinates d C hn hm 0
public def x : Fin d.m → C.scheme.functionField := fun i => coordinates d C hn hm i.succ
@[simp] theorem full_coordinates :
    (Fin.cases (y d C hn hm) (x d C hn hm) : Fin (d.m+1) → C.scheme.functionField) =
      coordinates d C hn hm := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem field_properties :
    letI := sourceAlgebra d C
    Algebra.EssFiniteType ℂ C.scheme.functionField ∧
      Algebra.trdeg ℂ C.scheme.functionField = 1 ∧
      IntermediateField.adjoin ℂ (Set.range (coordinates d C hn hm)) = ⊤ := by
  let := sourceAlgebra d C
  let := imageAlgebra d C hn
  let := chart_nonempty d C hn hm
  obtain ⟨ht,hd,hg⟩ := CurveImageAffineCoordinates.field_properties
    (imageStructure d C hn) (imageCurve d C hn).dimension
    (chart d C hn) (chartPresentation d C hn)
    (affinePresentation_over (compactificationStructureMap d) _ _ (affineChart_over d))
  let := ht
  exact transport_field_properties (fieldEquiv d C hn)
    (imageCoordinates d C hn hm) hd hg
theorem coordinates_generic_map :
    letI := sourceAlgebra d C
    (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (coordinates d C hn hm)).toRingHom) ≫
      affineChart d) = C.scheme.fromSpecStalk (genericPoint C.scheme) ≫
        C.embedding ≫ projection d := by
  let := sourceAlgebra d C
  let := imageAlgebra d C hn
  let := chart_nonempty d C hn hm
  have himage := CurveImageAffineCoordinates.coordinates_generic_map
    (imageStructure d C hn) (chart d C hn) (chartPresentation d C hn)
    (affinePresentation_over (compactificationStructureMap d) _ _ (affineChart_over d))
    (affineChart d) (imageCurve d C hn).embedding (affinePresentation_comp _ _)
  have he : (MvPolynomial.aeval (R := ℂ) (coordinates d C hn hm)).toRingHom =
      (AdmissibleCurveImage.functionFieldIso d C hn).hom.hom.comp
        (MvPolynomial.aeval (R := ℂ) (imageCoordinates d C hn hm)).toRingHom := by
    apply congrArg AlgHom.toRingHom
      (show MvPolynomial.aeval (R := ℂ) (coordinates d C hn hm) =
        (fieldEquiv d C hn).toAlgHom.comp
          (MvPolynomial.aeval (R := ℂ) (imageCoordinates d C hn hm)) from ?_)
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  rw [he, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc]
  rw [show (Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := ℂ) (imageCoordinates d C hn hm)).toRingHom) ≫ affineChart d) =
      (imageCurve d C hn).scheme.fromSpecStalk (genericPoint (imageCurve d C hn).scheme) ≫
        (imageCurve d C hn).embedding from himage]
  exact AdmissibleCurveImage.functionFieldIso_generic d C hn
end PiExponent.AdmissibleCurveCoordinates
end
end OAI
end

-- 758 · AdmissibleCurveModel
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleCurveModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
public structure ModelData (C : NumericalAmpleness.IntegralCurve (blowup d)) where
  E : Type
  [field : Field E]
  [algebra : Algebra ℂ E]
  [essFiniteType : Algebra.EssFiniteType ℂ E]
  coordinates : Fin (d.m+1) → E
  coordinates_generate : IntermediateField.adjoin ℂ (Set.range coordinates) = ⊤
  trdeg_one : Algebra.trdeg ℂ E = 1
  parameter : E
  parameter_transcendental : Transcendental ℂ parameter
  [parameterFinite : FiniteDimensional (IntermediateField.adjoin ℂ {parameter}) E]
  normalization : parameterCurve parameter parameter_transcendental ⟶ C.scheme
  [normalizationFinite : IsFinite normalization]
  normalization_over : (normalization ≫ C.embedding ≫ structureMap d) =
    parameterCurveStructureMap parameter parameter_transcendental
  chart : C.scheme.Opens
  chart_nonempty : chart ≠ ⊥
  [chartIso : IsIso (normalization ∣_ chart)]
  generic_coordinates : (parameterCurveGenericPoint parameter parameter_transcendental ≫
      (normalization ≫ C.embedding ≫ projection d)) =
    CurveMonomialMap.genericMonomialMap (exponents d) (constantIndex d)
      ((scale d).exponents_constant d.curveDegreeWeights_pos) (coordinateIndex d)
      ((scale d).exponents_coordinate d.curveDegreeWeights_pos) coordinates
theorem existsModelData (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ t : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {t})
    (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) :
    Nonempty (ModelData d C) := by
  let := AdmissibleCurveCoordinates.sourceAlgebra d C
  have hp := AdmissibleCurveCoordinates.field_properties d C hn hm
  let := hp.1
  let z := AdmissibleCurveCoordinates.coordinates d C hn hm
  have hfinite := CurveParameterFinite.finite_over_every_parameter ℂ C.scheme.functionField hp.2.1
  obtain ⟨i,hi⟩ := CurveInequality.nonconstant_coordinates z hp.2.2 hp.2.1
  let f := z i
  have hf : Transcendental ℂ f := hi
  let := hfinite f hf
  obtain ⟨g,hg,hgeneric,hgfinite,W,hW,hWiso⟩ :=
    CurveNormalizationMorphism.exists_intrinsic_normalization_morphism
      (C.embedding ≫ structureMap d) C.dimension f hf
  let := hgfinite
  let := hWiso
  have hWne : W ≠ ⊥ := by
    intro he
    simp only [he, Opens.mem_bot] at hW
  have hc : (parameterCurveGenericPoint f hf ≫ (g ≫ C.embedding ≫ projection d)) =
      CurveMonomialMap.genericMonomialMap (exponents d) (constantIndex d)
        ((scale d).exponents_constant d.curveDegreeWeights_pos) (coordinateIndex d)
        ((scale d).exponents_coordinate d.curveDegreeWeights_pos) z := by
    change (parameterCurveGenericPoint f hf ≫ (g ≫ C.embedding ≫ projection d)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom) ≫ affineChart d
    rw [← Category.assoc, ← Category.assoc, hgeneric]
    exact (AdmissibleCurveCoordinates.coordinates_generic_map d C hn hm).symm
  exact ⟨{ E := C.scheme.functionField
           field := inferInstance
           algebra := inferInstance
           essFiniteType := hp.1
           coordinates := z
           coordinates_generate := hp.2.2
           trdeg_one := hp.2.1
           parameter := f
           parameter_transcendental := hf
           parameterFinite := inferInstance
           normalization := g
           normalizationFinite := hgfinite
           normalization_over := hg
           chart := W
           chart_nonempty := hWne
           chartIso := hWiso
           generic_coordinates := hc }⟩
end PiExponent.AdmissibleCurveModel
end
end OAI
end

-- 759 · AdmissibleCurveModelDegrees
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleCurveModel
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open AdmissibleBlowupGeometry CurveNormalizationModel
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
public def degreeData (C : NumericalAmpleness.IntegralCurve (blowup d))
    (r : ModelData d C) : AdmissibleBlowupMargin.AffineCurveDegreeData d C := by
  letI := r.field
  letI := r.algebra
  letI := r.essFiniteType
  letI := r.parameterFinite
  letI := r.normalizationFinite
  letI := r.chartIso
  let y := r.coordinates 0
  let x := fun i : Fin d.m => r.coordinates i.succ
  have htuple : (Fin.cases y x : Fin (d.m+1) → r.E) = r.coordinates := by
    funext i
    cases i using Fin.cases <;> rfl
  have hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → r.E)) = ⊤ := by
    rw [htuple]
    exact r.coordinates_generate
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ r.E r.trdeg_one
  have hA : (NumericalAmpleness.curveDegree (structureMap d) (A d) C : ℝ) =
      ((scale d).radius : ℝ) * BlowupCurveMargin.poleDegree d y x r.trdeg_one := by
    change _ = ((scale d).radius : ℝ) *
      CurveContactSum.weightedDegree hfinite (Fin.cases y x) d.curveDegreeWeights
    rw [htuple]
    exact CurveNormalizedDegreeTransfer.weighted_curveDegree
      (exponents d) r.coordinates (constantIndex d)
      ((scale d).exponents_constant d.curveDegreeWeights_pos)
      (coordinateIndex d) ((scale d).exponents_coordinate d.curveDegreeWeights_pos)
      (structureMap d) (H d) (H_ample d) C r.parameter r.parameter_transcendental
      r.normalization r.normalization_over r.chart r.chart_nonempty
      (projection d) r.generic_coordinates d.curveDegreeWeights d.curveDegreeWeights_pos
      (by exact_mod_cast (scale d).radius_pos) (scale d).degreePowers
      (scale d).degreePowers_eq (pureIndex d)
      ((scale d).exponents_pure d.curveDegreeWeights_pos)
      ((scale d).budget d.curveDegreeWeights_pos) hfinite
  have hgeneric : (parameterCurveGenericPoint r.parameter r.parameter_transcendental ≫
      (r.normalization ≫ C.embedding) ≫ projection d) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.cases y x)).toRingHom) ≫
        affineChart d := by
    have heval : (MvPolynomial.aeval r.coordinates).toRingHom =
        MvPolynomial.eval₂Hom (algebraMap ℂ r.E) r.coordinates := by
      apply RingHom.ext
      intro P
      exact MvPolynomial.aeval_def r.coordinates P
    rw [htuple, heval]
    simpa only [Category.assoc, CurveMonomialMap.genericMonomialMap, affineChart] using
      r.generic_coordinates
  have hJ : (NumericalAmpleness.curveDegree (structureMap d) (J d) C : ℝ) =
      -((scale d).radius : ℝ) * BlowupCurveMargin.contactSum d y x hgen r.trdeg_one := by
    have hd := CurveNormalizedDegreeTransfer.curveDegree_eq_normalized
      (structureMap d) (H d) (H_ample d) C r.parameter r.parameter_transcendental
      r.normalization r.normalization_over r.chart r.chart_nonempty (J d)
    have hn := ExceptionalCurveDegree.admissible_degree_eq_neg_contactSum
      d y x hgen r.trdeg_one r.parameter r.parameter_transcendental
      (r.normalization ≫ C.embedding) hgeneric
    exact (congrArg (fun n : ℤ => (n : ℝ)) hd).trans hn
  exact { E := r.E
          field := r.field
          algebra := r.algebra
          essFiniteType := r.essFiniteType
          y := y
          x := x
          coordinates_generate := hgen
          trdeg_one := r.trdeg_one
          hyperplane_degree := hA
          exceptional_degree := hJ }
end PiExponent.AdmissibleCurveModel
end
end OAI
end

-- 760 · AdmissibleCurveDegreeData
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
theorem affineCurveDegreeData (C : NumericalAmpleness.IntegralCurve (blowup d))
    (hn : ¬ ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x})
    (hm : ∃ c : C.scheme, (C.embedding ≫ projection d) c ∈ (affineChart d).opensRange) :
    Nonempty (AffineCurveDegreeData d C) := by
  obtain ⟨r⟩ := AdmissibleCurveModel.existsModelData d C hn hm
  exact ⟨AdmissibleCurveModel.degreeData d C r⟩
end PiExponent.AdmissibleBlowupMargin
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
theorem uniform_curve_margin :
    ∀ C : NumericalAmpleness.IntegralCurve (blowup d),
      uniformMargin d * (NumericalAmpleness.curveDegree (structureMap d) (H d) C : ℝ) ≤
        (NumericalAmpleness.curveDegree (structureMap d) (interpolationBundle d) C : ℝ) :=
  uniform_curve_margin_of_affine_curve_data d (AdmissibleBlowupMargin.affineCurveDegreeData d)
end PiExponent.AdmissibleBlowupGeometry
end
end OAI
end

-- 761 · AdmissibleBlowupAmple
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
theorem interpolationBundle_ample : (interpolationBundle d).IsAmple :=
  NumericalAmpleness.isAmple_of_uniform_curve_margin (structureMap d)
    (H d) (interpolationBundle d) (H_ample d) (uniformMargin d)
    (uniformMargin_pos d) (uniform_curve_margin d)
end PiExponent.AdmissibleBlowupGeometry
end
end OAI
end

-- 762 · GlobalBlowupJetSurjectivity
section
namespace OAI
namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
public def blowupBundle (I : X.IdealSheafData) (A : LineBundle X) :
    LineBundle (PiExponentSeshadri.BlowupGluing.scheme I) :=
  (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I).tensor
    (A.pullback (PiExponentSeshadri.BlowupGluing.projection I))
theorem eventual_blowup_jetRestriction_surjective_of_section_comparison
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A))
    {J : Type} (U : J → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤)
    (hcomparison : ∃ N, ∀ n, N ≤ n → Nonempty
      (CechH1Transfer.SectionComparison U
        (fun i => PiExponentSeshadri.BlowupGluing.projection I ⁻¹ᵁ U i)
        (twistedIdeal I A n)
        (modulePow (PiExponentSeshadri.BlowupGluing.scheme I) (blowupBundle I A).sheaf n))) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  exact eventual_jetRestriction_surjective_of_ample_comparison
    (PiExponentSeshadri.BlowupGluing.projection I)
    (PiExponentSeshadri.BlowupGluing.projection I ≫ p) I A (blowupBundle I A)
    hample U hU hcover hcomparison
end
end PiExponent.BlowupJetSurjectivity
end OAI
end

-- 763 · AdmissibleJetAmpleness
section
namespace OAI
namespace PiExponent.AdmissibleJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry PiExponent.BlowupJetSurjectivity
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
theorem blowupBundle_ample :
    (blowupBundle (centerIdeal d) (hyperplane d)).IsAmple := by
  apply PiExponent.AmpleIso.isAmple_of_sheaf_iso (interpolationBundle d)
    (blowupBundle (centerIdeal d) (hyperplane d))
    (moduleTensorComm (A d).sheaf (J d).sheaf)
  exact interpolationBundle_ample d
end
end PiExponent.AdmissibleJetSurjectivity
end OAI
end

-- 764 · ExceptionalPowerPresentation
section
namespace OAI
noncomputable section
namespace PiExponent.PresentedIdealIso
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule PiExponentSeshadri.Frames
open PiExponent.SectionImageIdeal
variable {X Y : Scheme.{0}}
theorem imageIdealSheaf_idealPowerInclusion
    (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y) (n : ℕ)
    [J.sheaf.IsQuasicoherent] [(J.pow n).sheaf.IsQuasicoherent] :
    imageIdealSheaf (idealPowerInclusion J ι n) = (imageIdealSheaf ι)^n := by
  classical
  have hlocal (y : Y) : ∃ U : Y.affineOpens, y ∈ U.1 ∧
      Nonempty (J.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) := by
    obtain ⟨V, hyV, ⟨e⟩⟩ := J.locallyRankOne y
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset hyV
    exact ⟨⟨U,hU⟩,hyU,⟨restrictOpenFrame hUV e⟩⟩
  choose U hy he using hlocal
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hy y⟩
  · intro y
    let e := Classical.choice (he y)
    rw [Scheme.IdealSheafData.ideal_pow]
    change (imageIdealSheaf (idealPowerInclusion J ι n)).ideal (U y) =
      ((imageIdealSheaf ι).ideal (U y))^n
    erw [imageIdealSheaf_on_frame (idealPowerInclusion J ι n) (U y)
        (idealPowerFrame J (U y).1 e n),
      imageIdealSheaf_on_frame ι (U y) e]
    exact idealPowerInclusion_ideal J ι (U y) e n
theorem idealPower_presents
    (I : X.IdealSheafData) (f : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
    (hJ : PresentsPullbackIdeal I f J ι) (n : ℕ) :
    PresentsPullbackIdeal (I^n) f (J.pow n) (idealPowerInclusion J ι n) := by
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation J
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation (J.pow n)
  let : J.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData J.sheaf).choose.isQuasicoherent
  let : (J.pow n).sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (J.pow n).sheaf).choose.isQuasicoherent
  let : Mono ι := hJ.1
  refine ⟨@idealPowerInclusion_mono Y J ι hJ.1 n, ?_⟩
  intro U V hUV
  have h := imageIdealSheaf_idealPowerInclusion J ι n
  rw [imageIdealSheaf_eq_comap I f J ι hJ,
    ← PiExponentSeshadri.IdealPullback.comap_pow] at h
  have hu := congrArg (fun K : Y.IdealSheafData => K.ideal U) h
  exact hu.trans (PiExponentSeshadri.IdealPullback.comap_ideal (I^n) f U V hUV)
public def powerIso
    (I : X.IdealSheafData) (f : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
    (hJ : PresentsPullbackIdeal I f J ι) (n : ℕ) :
    (J.pow n).sheaf ≅ closedModule ((I^n).comap f) :=
  @asIso Y.Modules _ _ _
    (toIdealModule (I^n) f (J.pow n) (idealPowerInclusion J ι n)
      (idealPower_presents I f J ι hJ n))
    (toIdealModule_isIso (I^n) f (J.pow n) (idealPowerInclusion J ι n)
      (idealPower_presents I f J ι hJ n))
@[simp] theorem powerIso_hom_inclusion
    (I : X.IdealSheafData) (f : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y)
    (hJ : PresentsPullbackIdeal I f J ι) (n : ℕ) :
    ((powerIso I f J ι hJ n).hom ≫ closedInclusion ((I^n).comap f)) =
      idealPowerInclusion J ι n :=
  toIdealModule_inclusion (I^n) f (J.pow n) (idealPowerInclusion J ι n)
    (idealPower_presents I f J ι hJ n)
end PiExponent.PresentedIdealIso
end
end OAI
end

-- 765 · IdealPullbackMap
section
namespace OAI
namespace PiExponent.GeometrySupport.IdealPullbackMap
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (J : Y.IdealSheafData) (hIJ : I ≤ J.map f)
include hIJ in
theorem comp_quotient_zero :
    ((closedInclusion I ≫ structureMap f) ≫
      (Scheme.Modules.pushforward f).map (structureMap J.subschemeι)) = 0 := by
  apply hom_ext_affine
  intro U
  ext x
  have hr : (closedInclusion I).app U.1 x ∈ I.ideal U := by
    rw [← closed_image I U]
    exact ⟨x, rfl⟩
  let r : Γ(X, U.1) := (closedInclusion I).app U.1 x
  have hz : r ∈ (J.subschemeι ≫ f).ker.ideal U := (hIJ U) hr
  rw [Scheme.Hom.ker_apply] at hz
  change (J.subschemeι ≫ f).app U.1 r = 0 at hz
  rw [Scheme.Hom.comp_app] at hz
  exact hz
public def map : closedModule I ⟶ (Scheme.Modules.pushforward f).obj (closedModule J) :=
  kernel.lift ((Scheme.Modules.pushforward f).map (structureMap J.subschemeι))
    (closedInclusion I ≫ structureMap f) (comp_quotient_zero f I J hIJ) ≫
      (PreservesKernel.iso (Scheme.Modules.pushforward f) (structureMap J.subschemeι)).inv
@[simp] theorem map_inclusion :
    (map f I J hIJ ≫ (Scheme.Modules.pushforward f).map (closedInclusion J)) =
      closedInclusion I ≫ structureMap f := by
  rw [map]
  erw [Category.assoc]
  have he : ((PreservesKernel.iso (Scheme.Modules.pushforward f)
      (structureMap J.subschemeι)).inv ≫
      (Scheme.Modules.pushforward f).map (closedInclusion J)) =
      kernel.ι ((Scheme.Modules.pushforward f).map (structureMap J.subschemeι)) :=
    PreservesKernel.iso_inv_ι _ _
  erw [he, kernel.lift_ι]
theorem map_app_inclusion (U : X.Opens) (s : Γ(closedModule I, U)) :
    (closedInclusion J).app (f ⁻¹ᵁ U) ((map f I J hIJ).app U s) =
      f.app U ((closedInclusion I).app U s) :=
  congrArg (fun g => g.app U s) (map_inclusion f I J hIJ)
public def comap : closedModule I ⟶ (Scheme.Modules.pushforward f).obj (closedModule (I.comap f)) :=
  map f I (I.comap f) (I.le_map_comap f)
@[simp] theorem comap_inclusion :
    (comap f I ≫ (Scheme.Modules.pushforward f).map (closedInclusion (I.comap f))) =
      closedInclusion I ≫ structureMap f := map_inclusion _ _ _ _
end
end PiExponent.GeometrySupport.IdealPullbackMap
end OAI
end

-- 766 · ExceptionalRecoveryMap
section
namespace OAI
namespace PiExponent.GeometrySupport.ExceptionalRecoveryMap
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)
public def ordinaryMap (n : ℕ) : closedModule (I^n) ⟶
    (Scheme.Modules.pushforward f).obj (modulePow Y E.sheaf n) :=
  IdealPullbackMap.comap f (I^n) ≫
    (Scheme.Modules.pushforward f).map (PresentedIdealIso.powerIso I f E ι hE n).inv
@[simp] theorem ordinaryMap_inclusion (n : ℕ) :
    (ordinaryMap f I E ι hE n ≫
      (Scheme.Modules.pushforward f).map (idealPowerInclusion E ι n)) =
    closedInclusion (I^n) ≫ structureMap f := by
  have he : ((PresentedIdealIso.powerIso I f E ι hE n).inv ≫
      idealPowerInclusion E ι n) = closedInclusion ((I^n).comap f) := by
    rw [← PresentedIdealIso.powerIso_hom_inclusion I f E ι hE n]
    exact Iso.inv_hom_id_assoc _ _
  rw [ordinaryMap, Category.assoc]
  erw [← Functor.map_comp, he]
  exact IdealPullbackMap.comap_inclusion f (I^n)
theorem ordinaryMap_app_inclusion (n : ℕ) (U : X.Opens) (s : Γ(closedModule (I^n), U)) :
    (idealPowerInclusion E ι n).app (f ⁻¹ᵁ U)
      ((ordinaryMap f I E ι hE n).app U s) =
    f.app U ((closedInclusion (I^n)).app U s) :=
  congrArg (fun g => g.app U s) (ordinaryMap_inclusion f I E ι hE n)
public def twistedMap (A : LineBundle X) (n : ℕ) :
    (moduleTwistFunctor A n).obj (closedModule (I^n)) ⟶
      (Scheme.Modules.pushforward f).obj ((E.tensor (A.pullback f)).pow n).sheaf :=
  (moduleTwistFunctor A n).map (ordinaryMap f I E ι hE n) ≫
    (ProjectionFormula.twistIso f (modulePow Y E.sheaf n) A n).inv ≫
      (Scheme.Modules.pushforward f).map
        ((moduleTwistPowerIso (A.pullback f) (modulePow Y E.sheaf n) n).hom ≫
          (lineTensorPow E (A.pullback f) n).inv)
end
end PiExponent.GeometrySupport.ExceptionalRecoveryMap
end OAI
end

-- 767 · TwistLocalSections
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X : Scheme.{0}}
theorem moduleTwist_app_bijective (L : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    {M N : X.Modules} (β : M ⟶ N) (n : ℕ)
    (h : Function.Bijective (β.app U)) :
    Function.Bijective (((moduleTwistFunctor L n).map β).app U) := by
  let E := SheafOfModules.evaluation U.toScheme.ringCatSheaf (op (⊤ : U.toScheme.Opens))
  have he := NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (moduleTwistRestrictFrame L U e n) E) β
  have hright : IsIso (((Scheme.Modules.restrictFunctor U.ι) ⋙ E).map β) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (β.app (U.ι ''ᵁ ⊤))
    exact U.ι_image_top.symm ▸ h
  have hleft := he.mpr hright
  have hb := ConcreteCategory.bijective_of_isIso
    ((((moduleTwistFunctor L n ⋙ Scheme.Modules.restrictFunctor U.ι) ⋙ E).map β))
  change Function.Bijective (((moduleTwistFunctor L n).map β).app (U.ι ''ᵁ ⊤)) at hb
  exact U.ι_image_top ▸ hb
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 768 · ExceptionalRecoveryTwist
section
namespace OAI
namespace PiExponent.GeometrySupport.ExceptionalRecoveryMap
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)
theorem twistedMap_app_bijective (A : LineBundle X) (n : ℕ) (U : X.Opens)
    (e : A.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (h : Function.Bijective ((ordinaryMap f I E ι hE n).app U)) :
    Function.Bijective ((twistedMap f I E ι hE A n).app U) := by
  let a := (ProjectionFormula.twistIso f (modulePow Y E.sheaf n) A n).symm ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (moduleTwistPowerIso (A.pullback f) (modulePow Y E.sheaf n) n ≪≫
        (lineTensorPow E (A.pullback f) n).symm)
  let : IsIso ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map a.hom) :=
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso a).isIso_hom
  have ha := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map a.hom)
  exact ha.comp (moduleTwist_app_bijective A U e (ordinaryMap f I E ι hE n) n h)
end
end PiExponent.GeometrySupport.ExceptionalRecoveryMap
end OAI
end

-- 769 · FiniteAffineFrames
section
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme.{0}}
theorem LineBundle.finite_affine_frame_cover [CompactSpace X] (L : LineBundle X) :
    ∃ k : ℕ, ∃ U : Fin k → X.affineOpens,
      (⨆ i, (U i).1) = ⊤ ∧
      ∀ i, Nonempty (L.sheaf.restrict (U i).1.ι ≅ structureSheaf (U i).1.toScheme) := by
  classical
  have hex (x : X) := common_affine_frames L L x
  choose V hx he _ using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((V x).1 : Set X)) (fun x => (V x).1.isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i => V (e i).val, ?_, fun i => he (e i).val⟩
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (show x ∈ Set.univ from trivial))
  obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨i, hi⟩, by simpa using hx⟩
end
end PiExponentSeshadri.Geometry
end OAI
end

-- 770 · PushforwardOpenSections
section
namespace OAI
namespace PiExponent.GeometrySupport.PushforwardOpenSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.ProjectiveChartSections
open CechOne CechHigher
private abbrev schemeFreeOpen_m770 (X : Scheme.{0}) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (β : M ⟶ (Scheme.Modules.pushforward f).obj N)
public def sectionMap (U : X.Opens) :
    (schemeFreeOpen_m770 X U ⟶ M) →+
      (schemeFreeOpen_m770 Y (f ⁻¹ᵁ U) ⟶ N) where
  toFun b := (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm
    (β.app U (freeOpenAddEquiv U M b))
  map_zero' := by
    change (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm
      ((β.app U).hom (freeOpenAddEquiv U M 0)) = 0
    rw [_root_.map_zero, _root_.map_zero]
    exact (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.map_zero
  map_add' b c := by
    change (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm
      ((β.app U).hom (freeOpenAddEquiv U M (b + c))) = _
    rw [_root_.map_add, _root_.map_add]
    exact (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.map_add _ _
@[simp] theorem sectionMap_value (U : X.Opens) (b : schemeFreeOpen_m770 X U ⟶ M) :
    freeOpenAddEquiv (f ⁻¹ᵁ U) N (sectionMap f β U b) =
      β.app U (freeOpenAddEquiv U M b) := AddEquiv.apply_symm_apply _ _
theorem sectionMap_bijective (U : X.Opens) (h : Function.Bijective (β.app U)) :
    Function.Bijective (sectionMap f β U) :=
  (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.bijective.comp
    (h.comp (freeOpenAddEquiv U M).bijective)
theorem sectionMap_injective (U : X.Opens) (h : Function.Injective (β.app U)) :
    Function.Injective (sectionMap f β U) :=
  (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.injective.comp
    (h.comp (freeOpenAddEquiv U M).injective)
theorem sectionMap_restrict {U V : X.Opens} (h : U ≤ V)
    (b : schemeFreeOpen_m770 X V ⟶ M) :
    sectionMap f β U (restrictHom X.ringCatSheaf h b) =
      restrictHom Y.ringCatSheaf (f.preimage_mono h) (sectionMap f β V b) := by
  apply (freeOpenAddEquiv (f ⁻¹ᵁ U) N).injective
  erw [sectionMap_value]
  change β.app U (freeOpenEquiv X.ringCatSheaf M U
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b)) =
    freeOpenEquiv Y.ringCatSheaf N (f ⁻¹ᵁ U)
      (freeOpenMap Y.ringCatSheaf (homOfLE (f.preimage_mono h)) ≫ sectionMap f β V b)
  have hleft := freeOpenEquiv_naturality X.ringCatSheaf M (homOfLE h) b
  have hright := freeOpenEquiv_naturality Y.ringCatSheaf N
    (homOfLE (f.preimage_mono h)) (sectionMap f β V b)
  have hn := PresheafOfModules.naturality_apply β.val (homOfLE h).op
    (freeOpenEquiv X.ringCatSheaf M V b)
  change β.app U (M.presheaf.map (homOfLE h).op _) =
    N.presheaf.map (homOfLE (f.preimage_mono h)).op
      (β.app V (freeOpenAddEquiv V M b)) at hn
  exact (congrArg (β.app U) hleft).trans
    (hn.trans ((congrArg (N.presheaf.map (homOfLE (f.preimage_mono h)).op)
      (sectionMap_value f β V b).symm).trans hright.symm))
public def restrictEquiv (N : Y.Modules) {U V : Y.Opens} (h : U ≤ V) (h' : V ≤ U) :
    (schemeFreeOpen_m770 Y V ⟶ N) ≃+ (schemeFreeOpen_m770 Y U ⟶ N) where
  toFun := restrictHom Y.ringCatSheaf h
  invFun := restrictHom Y.ringCatSheaf h'
  left_inv b := by erw [restrictHom_restrictHom, restrictHom_refl]
  right_inv b := by erw [restrictHom_restrictHom, restrictHom_refl]
  map_add' := restrictHom_add Y.ringCatSheaf h
end
end PiExponent.GeometrySupport.PushforwardOpenSections
end OAI
end

-- 771 · PushforwardSectionComparison
section
namespace OAI
namespace PiExponent.GeometrySupport.PushforwardOpenSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechOne CechHigher CechH1Transfer
private abbrev schemeFreeOpen_m771 (X : Scheme.{0}) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (β : M ⟶ (Scheme.Modules.pushforward f).obj N)
    {J : Type} (U : J → X.Opens)
theorem intersection_preimage {k : ℕ} (t : Fin k → J) :
    intersection (fun i => f ⁻¹ᵁ U i) t = f ⁻¹ᵁ intersection U t := by
  ext x
  simp [intersection, Opens.coe_iInf]
public def tupleSectionMap {k : ℕ} (t : Fin k → J) :
    (schemeFreeOpen_m771 X (intersection U t) ⟶ M) →+
      (schemeFreeOpen_m771 Y (intersection (fun i => f ⁻¹ᵁ U i) t) ⟶ N) :=
  (restrictEquiv N (le_of_eq (intersection_preimage f U t))
    (le_of_eq (intersection_preimage f U t).symm)).toAddMonoidHom.comp
      (sectionMap f β (intersection U t))
theorem tupleSectionMap_bijective {k : ℕ} (t : Fin k → J)
    (h : Function.Bijective (β.app (intersection U t))) :
    Function.Bijective (tupleSectionMap f β U t) :=
  (restrictEquiv N (le_of_eq (intersection_preimage f U t))
    (le_of_eq (intersection_preimage f U t).symm)).bijective.comp
      (sectionMap_bijective f β _ h)
theorem tupleSectionMap_injective {k : ℕ} (t : Fin k → J)
    (h : Function.Injective (β.app (intersection U t))) :
    Function.Injective (tupleSectionMap f β U t) :=
  (restrictEquiv N (le_of_eq (intersection_preimage f U t))
    (le_of_eq (intersection_preimage f U t).symm)).injective.comp
      (sectionMap_injective f β _ h)
theorem tupleSectionMap_face {k : ℕ} (t : Fin (k+2) → J) (j : Fin (k+2))
    (b : schemeFreeOpen_m771 X (intersection U (t ∘ j.succAbove)) ⟶ M) :
    tupleSectionMap f β U t (restrictHom X.ringCatSheaf (faceLE U t j) b) =
      restrictHom Y.ringCatSheaf (faceLE (fun i => f ⁻¹ᵁ U i) t j)
        (tupleSectionMap f β U (t ∘ j.succAbove) b) := by
  change restrictHom Y.ringCatSheaf _
      (sectionMap f β _ (restrictHom X.ringCatSheaf _ b)) =
    restrictHom Y.ringCatSheaf _
      (restrictHom Y.ringCatSheaf _ (sectionMap f β _ b))
  erw [sectionMap_restrict, restrictHom_restrictHom, restrictHom_restrictHom]
public def comparison
    (hvertex : ∀ t : Fin 1 → J, Function.Bijective (β.app (intersection U t)))
    (hpair : ∀ t : Fin 2 → J, Function.Injective (β.app (intersection U t))) :
    SectionComparison U (fun i => f ⁻¹ᵁ U i) M N where
  vertex t := AddEquiv.ofBijective (tupleSectionMap f β U t)
    (tupleSectionMap_bijective f β U t (hvertex t))
  pair t := tupleSectionMap f β U t
  triple t := tupleSectionMap f β U t
  pair_injective t := tupleSectionMap_injective f β U t (hpair t)
  pair_restrict t j b := tupleSectionMap_face f β U t j b
  triple_restrict t j b := tupleSectionMap_face f β U t j b
end
end PiExponent.GeometrySupport.PushforwardOpenSections
end OAI
end

-- 772 · FiniteReesComparison
section
namespace OAI
namespace PiExponent.GeometrySupport.ExceptionalRecoveryMap
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque
open CechHigher
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)
private theorem intersection_one {J : Type} (U : J → X.Opens) (t : Fin 1 → J) :
    intersection U t = U (t 0) := by
  apply le_antisymm (iInf_le _ 0)
  apply le_iInf
  intro i
  exact le_of_eq (congrArg (fun j => U (t j)) (Subsingleton.elim 0 i))
private theorem intersection_two {J : Type} (U : J → X.Opens) (t : Fin 2 → J) :
    intersection U t = U (t 0) ⊓ U (t 1) := by
  apply le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
  apply le_iInf
  intro i
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right
theorem eventual_comparison_of_affine_recovery [CompactSpace X] [X.IsSeparated]
    (A : LineBundle X)
    (hrecover : ∀ U : X.affineOpens, ∃ N, ∀ n, N ≤ n →
      Function.Bijective ((ordinaryMap f I E ι hE n).app U.1)) :
    ∃ k : ℕ, ∃ U : Fin k → X.affineOpens, (⨆ i, (U i).1) = ⊤ ∧
      ∃ N, ∀ n, N ≤ n → Nonempty
        (CechH1Transfer.SectionComparison (fun i => (U i).1)
          (fun i => f ⁻¹ᵁ (U i).1)
          ((moduleTwistFunctor A n).obj (closedModule (I^n)))
          ((E.tensor (A.pullback f)).pow n).sheaf) := by
  classical
  obtain ⟨k,U,hcover,hframe⟩ := A.finite_affine_frame_cover
  let V : Fin k → X.Opens := fun i => (U i).1
  have ha1 (t : Fin 1 → Fin k) : IsAffineOpen (intersection V t) :=
    (intersection_one V t).symm ▸ (U (t 0)).2
  have ha2 (t : Fin 2 → Fin k) : IsAffineOpen (intersection V t) :=
    (intersection_two V t).symm ▸ (U (t 0)).2.inf (U (t 1)).2
  choose Nv hv using fun t : Fin 1 → Fin k => hrecover ⟨intersection V t, ha1 t⟩
  choose Np hp using fun t : Fin 2 → Fin k => hrecover ⟨intersection V t, ha2 t⟩
  let Bv := Finset.univ.sup Nv
  let Bp := Finset.univ.sup Np
  refine ⟨k,U,hcover,Bv ⊔ Bp,?_⟩
  intro n hn
  let β := twistedMap f I E ι hE A n
  have hvn (t : Fin 1 → Fin k) : Function.Bijective (β.app (intersection V t)) := by
    exact twistedMap_app_bijective f I E ι hE A n (intersection V t)
      (restrictOpenFrame (iInf_le _ 0) (Classical.choice (hframe (t 0))))
      (hv t n ((Finset.le_sup (Finset.mem_univ t)).trans (le_sup_left.trans hn)))
  have hpn (t : Fin 2 → Fin k) : Function.Injective (β.app (intersection V t)) := by
    exact (twistedMap_app_bijective f I E ι hE A n (intersection V t)
      (restrictOpenFrame (iInf_le _ 0) (Classical.choice (hframe (t 0))))
      (hp t n ((Finset.le_sup (Finset.mem_univ t)).trans (le_sup_right.trans hn)))).injective
  exact ⟨PushforwardOpenSections.comparison f β V hvn hpn⟩
end
end PiExponent.GeometrySupport.ExceptionalRecoveryMap
end OAI
end

-- 773 · BlowupJetReesReduction
section
namespace OAI
namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
theorem eventual_blowup_jetRestriction_surjective_of_affine_recovery
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A))
    (hrecover : ∀ U : X.affineOpens, ∃ N, ∀ n, N ≤ n → Function.Bijective
      ((ExceptionalRecoveryMap.ordinaryMap (PiExponentSeshadri.BlowupGluing.projection I)
        I (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
        (PiExponentSeshadri.BlowupGluing.exceptionalInclusion I)
        (PiExponentSeshadri.BlowupGluing.exceptional_presents I) n).app U.1)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : X.IsSeparated := ⟨by
    have h : IsSeparated (p ≫ terminal.from (Spec (CommRingCat.of R))) := inferInstance
    simpa only [terminal.comp_from] using h⟩
  obtain ⟨k,U,hcover,N,hN⟩ :=
    ExceptionalRecoveryMap.eventual_comparison_of_affine_recovery
      (PiExponentSeshadri.BlowupGluing.projection I) I
      (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
      (PiExponentSeshadri.BlowupGluing.exceptionalInclusion I)
      (PiExponentSeshadri.BlowupGluing.exceptional_presents I) A hrecover
  exact eventual_blowup_jetRestriction_surjective_of_section_comparison
    p I A hample (fun i => (U i).1) (fun i => (U i).2) hcover ⟨N,hN⟩
end
end PiExponent.BlowupJetSurjectivity
end OAI
end

-- 774 · ExceptionalRepresentedValue
section
namespace OAI
namespace PiExponent.ExceptionalAffineChart
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.IdealPullback
variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}
variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (φ : R →+* A) (hf : (j ≫ f) = Spec.map (CommRingCat.ofHom φ))
  (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
  (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
  (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme)
theorem representedSectionsEquiv_apply (n : ℕ)
    (b : freeOpen Y.ringCatSheaf j.opensRange ⟶ (L.pow n).sheaf) :
    (representedSectionsEquiv I f j φ hf L ι hL e n b).val =
      functionsOnOpenEquiv j
        ((idealPowerInclusion L ι n).app j.opensRange
          (freeOpenEquiv Y.ringCatSheaf (L.pow n).sheaf j.opensRange b)) := by
  exact sectionsOnOpenEquiv_apply I f j φ hf L ι hL e n _
end
end PiExponent.ExceptionalAffineChart
end OAI
end

-- 775 · ExceptionalChartPullbackValue
section
namespace OAI
namespace PiExponent.ExceptionalAffineChart
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}
theorem functionsOnOpenEquiv_global
    (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (s : Γ(Y, ⊤)) :
    functionsOnOpenEquiv j (Y.presheaf.map (homOfLE le_top).op s) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom (j.appTop s) := by
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    (j.isoOpensRange.hom.appTop
      (j.opensRange.topIso.inv (Y.presheaf.map (homOfLE le_top).op s))) = _
  have ht : j.opensRange.topIso.inv (Y.presheaf.map (homOfLE le_top).op s) =
      j.opensRange.ι.appTop s := by
    change (Y.presheaf.map (homOfLE le_top).op ≫
      j.opensRange.topIso.inv) s = _
    simp only [Scheme.Opens.topIso_inv]
    erw [← Functor.map_comp, ← op_comp]
    rfl
  rw [ht]
  have hj := congrArg (fun f => f.appTop) j.isoOpensRange_hom_ι
  rw [Scheme.Hom.comp_appTop] at hj
  exact congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of A)).hom (f s)) hj
theorem functionsOnOpenEquiv_pullback
    (f : Y ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (φ : R →+* A) (hf : (j ≫ f) = Spec.map (CommRingCat.ofHom φ)) (r : R) :
    functionsOnOpenEquiv j (Y.presheaf.map (homOfLE le_top).op
      (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))) = φ r := by
  rw [functionsOnOpenEquiv_global]
  have h := congrArg (fun g => g.appTop) hf
  rw [Scheme.Hom.comp_appTop] at h
  have hv := congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    (g ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))) h
  refine hv.trans ?_
  have hn := CategoryTheory.congr_fun
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      ((Spec.map (CommRingCat.ofHom φ)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
    φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) at hn
  exact hn.trans (congrArg φ
    (CategoryTheory.congr_fun (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id r))
end
end PiExponent.ExceptionalAffineChart
end OAI
end

-- 776 · ExceptionalRepresentedOpaque
section
namespace OAI
namespace PiExponent.ExceptionalAffineChart
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.IdealPullback
private abbrev schemeFreeOpen_m776 (Y : Scheme) (U : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf U
variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}
variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (φ : R →+* A) (hf : (j ≫ f) = Spec.map (CommRingCat.ofHom φ))
  (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
  (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
  (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme)
theorem exists_representedSectionsOpaque (n : ℕ) :
    ∃ E : (schemeFreeOpen_m776 Y j.opensRange ⟶ (L.pow n).sheaf) ≃+
      ↥((I^n).map φ), E = representedSectionsEquiv I f j φ hf L ι hL e n :=
  ⟨_, rfl⟩
public def representedSectionsOpaque (n : ℕ) :
    (schemeFreeOpen_m776 Y j.opensRange ⟶ (L.pow n).sheaf) ≃+ ↥((I^n).map φ) :=
  (exists_representedSectionsOpaque I f j φ hf L ι hL e n).choose
theorem representedSectionsOpaque_eq (n : ℕ) :
    representedSectionsOpaque I f j φ hf L ι hL e n =
      representedSectionsEquiv I f j φ hf L ι hL e n :=
  (exists_representedSectionsOpaque I f j φ hf L ι hL e n).choose_spec
theorem representedSectionsOpaque_apply (n : ℕ)
    (b : schemeFreeOpen_m776 Y j.opensRange ⟶ (L.pow n).sheaf) :
    representedSectionsOpaque I f j φ hf L ι hL e n b =
      representedSectionsEquiv I f j φ hf L ι hL e n b :=
  congrArg (fun E => E b) (representedSectionsOpaque_eq I f j φ hf L ι hL e n)
end
end PiExponent.ExceptionalAffineChart
end OAI
end

-- 777 · ExceptionalRepresentedTypes
section
namespace OAI
namespace PiExponent.ExceptionalRepresentedTypes
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.IdealPullback
variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}
public def Frame (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (L : LineBundle Y) : Type :=
  L.sheaf.restrict (ExceptionalAffineChart.chartOpen j).1.ι ≅
    O (ExceptionalAffineChart.chartOpen j).1.toScheme
public def Sections (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (L : LineBundle Y) (n : ℕ) : Type :=
  freeOpen Y.ringCatSheaf j.opensRange ⟶ (L.pow n).sheaf
public instance (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (L : LineBundle Y) (n : ℕ) : AddCommGroup (Sections j L n) :=
  Preadditive.homGroup (C := Y.Modules)
    (freeOpen Y.ringCatSheaf j.opensRange) (L.pow n).sheaf
variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (φ : R →+* A) (hf : (j ≫ f) = Spec.map (CommRingCat.ofHom φ))
  (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
  (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
  (e : Frame j L)
public def representedSectionsTyped (n : ℕ) : Sections j L n ≃+ ↥((I^n).map φ) :=
  ExceptionalAffineChart.representedSectionsOpaque I f j φ hf L ι hL e n
theorem representedSectionsTyped_apply (n : ℕ) (b : Sections j L n) :
    representedSectionsTyped I f j φ hf L ι hL e n b =
      ExceptionalAffineChart.representedSectionsEquiv I f j φ hf L ι hL e n b :=
  ExceptionalAffineChart.representedSectionsOpaque_apply I f j φ hf L ι hL e n b
end
end PiExponent.ExceptionalRepresentedTypes
end OAI
end

-- 778 · ExceptionalTypedTransport
section
namespace OAI
namespace PiExponent.ExceptionalRepresentedTypes
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque
private abbrev schemeFreeOpen_m778 (Y : Scheme) (U : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf U
variable {A : Type} [CommRing A] {Y : Scheme}
variable (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (L : LineBundle Y)
theorem frame_nonempty_of_open {U : Y.Opens} (h : U = j.opensRange)
    (he : Nonempty (L.sheaf.restrict U.ι ≅ O U.toScheme)) :
    Nonempty (Frame j L) := by
  subst U
  exact he
public def transportSections (n : ℕ) {V : Y.Opens} (h : j.opensRange = V) :
    (schemeFreeOpen_m778 Y V ⟶ (L.pow n).sheaf) ≃+ Sections j L n where
  toFun b := freeOpenMap Y.ringCatSheaf (eqToHom h) ≫ b
  invFun b := freeOpenMap Y.ringCatSheaf (eqToHom h.symm) ≫ b
  left_inv b := by
    subst V
    simp [freeOpenMap]
    exact (Category.id_comp _).trans (Category.id_comp b)
  right_inv b := by
    subst V
    simp [freeOpenMap]
    exact (Category.id_comp _).trans (Category.id_comp b)
  map_add' b c := Preadditive.comp_add _ _ _ _ b c
theorem transportSections_apply (n : ℕ) {V : Y.Opens} (h : j.opensRange = V)
    (b : schemeFreeOpen_m778 Y V ⟶ (L.pow n).sheaf) :
    transportSections j L n h b = freeOpenMap Y.ringCatSheaf (eqToHom h) ≫ b := rfl
end
end PiExponent.ExceptionalRepresentedTypes
end OAI
end

-- 779 · ReesPolynomialPresentation
section
namespace OAI
namespace PiExponent.ReesPolynomialPresentation
noncomputable section
open scoped BigOperators
open Polynomial PiExponentSeshadri.ReesGrading
variable {R J : Type*} [CommRing R] (I : Ideal R) (a : J → I)
public def presentation : MvPolynomial J R →ₐ[R] reesAlgebra I :=
  MvPolynomial.aeval (fun j => generator I (a j))
@[simp] theorem presentation_X (j : J) : presentation I a (MvPolynomial.X j) = generator I (a j) :=
  MvPolynomial.aeval_X _ _
theorem presentation_monomial_mem (b : J →₀ ℕ) (r : R) :
    presentation I a (MvPolynomial.monomial b r) ∈ piece I b.degree := by
  classical
  rw [presentation, MvPolynomial.aeval_monomial]
  have hp : (∏ j ∈ b.support, generator I (a j) ^ b j) ∈ piece I b.degree := by
    have h := SetLike.prod_mem_graded (piece I) (fun j => b j)
      (fun j => generator I (a j) ^ b j) (F := b.support)
      (fun j _ => by simpa using SetLike.pow_mem_graded (b j) (generator_mem I (a j)))
    change (∏ j ∈ b.support, generator I (a j) ^ b j) ∈ piece I (∑ j ∈ b.support, b j)
    exact h
  have hr : algebraMap R (reesAlgebra I) r ∈ piece I 0 := by
    simp [mem_piece]
  simpa only [zero_add, Finsupp.prod] using SetLike.mul_mem_graded hr hp
theorem presentation_homogeneous_mem {n : ℕ} {p : MvPolynomial J R}
    (hp : p.IsHomogeneous n) : presentation I a p ∈ piece I n := by
  classical
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using (piece I n).zero_mem
  | add p q hp hq ihp ihq => simpa only [map_add] using (piece I n).add_mem ihp ihq
  | monomial b r hb =>
      have hb' : b.degree = n := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hb]
      simpa only [hb'] using presentation_monomial_mem I a b r
theorem evaluation_presentation (p : MvPolynomial J R) :
    evaluation I (presentation I a p) = MvPolynomial.eval (fun j => (a j).val) p := by
  have h : (evaluation I).comp (presentation I a).toRingHom =
      (MvPolynomial.eval₂Hom (RingHom.id R) (fun j => (a j).val)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [presentation, evaluation]
    · intro j
      simp [presentation, evaluation_generator]
  exact DFunLike.congr_fun h p
theorem homogeneous_piece_surjective
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (z : piece I n) :
    ∃ p : MvPolynomial J R, p.IsHomogeneous n ∧ presentation I a p = z.val := by
  have hz : (((z.val : reesAlgebra I) : R[X]).coeff n) ∈
      (Ideal.span (Set.range fun j => (a j).val)) ^ n := by
    rw [ha]
    exact z.val.property n
  obtain ⟨p, hp, heval⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous
    (fun j => (a j).val) _).mp hz
  refine ⟨p, hp, ?_⟩
  have hmem := presentation_homogeneous_mem I a hp
  apply Subtype.ext
  rw [(mem_piece I n _).mp hmem, (mem_piece I n _).mp z.property]
  congr 1
  have h := evaluation_presentation I a p
  rw [evaluation, RingHom.comp_apply, AlgHom.toRingHom_eq_coe] at h
  change Polynomial.eval 1 ((presentation I a p : reesAlgebra I) : R[X]) = _ at h
  rw [(mem_piece I n _).mp hmem] at h
  simpa only [Polynomial.eval_monomial, one_pow, mul_one] using h.trans heval
theorem presentation_surjective
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    Function.Surjective (presentation I a) := by
  classical
  intro z
  have hn (n : ℕ) := homogeneous_piece_surjective I a ha n (component I n z)
  choose p hp hpres using hn
  refine ⟨∑ n ∈ ((z : reesAlgebra I) : R[X]).support, p n, ?_⟩
  rw [map_sum]
  simp_rw [hpres]
  apply Subtype.ext
  change (reesAlgebra I).val (∑ n ∈ ((z : reesAlgebra I) : R[X]).support,
    (component I n z).val) = (z : R[X])
  rw [map_sum]
  exact ((z : R[X]).as_sum_support).symm
public noncomputable abbrev presentationAlgebra : Algebra (MvPolynomial J R) (reesAlgebra I) :=
  (presentation I a).toRingHom.toAlgebra
theorem finite_presented_module
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    Module.Finite (MvPolynomial J R) (reesAlgebra I) := by
  let := presentationAlgebra I a
  exact Module.Finite.of_surjective
    (Algebra.linearMap (MvPolynomial J R) (reesAlgebra I)) (presentation_surjective I a ha)
theorem exists_finite_presentation [IsNoetherianRing R] :
    ∃ (s : Finset R) (a : s → I),
      (∀ j : s, (a j).val = j.val) ∧
      Ideal.span (Set.range fun j => (a j).val) = I ∧
      Function.Surjective (presentation I a) ∧
      ∀ n (z : piece I n), ∃ p : MvPolynomial s R,
        p.IsHomogeneous n ∧ presentation I a p = z.val := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let a : s → I := fun j => ⟨j.val, by
    rw [← hs]
    exact Submodule.subset_span j.property⟩
  have ha : Ideal.span (Set.range fun j => (a j).val) = I := by
    simpa only [a, Subtype.range_coe_subtype, Finset.setOfPred_mem] using hs
  exact ⟨s, a, fun _ => rfl, ha, presentation_surjective I a ha,
    homogeneous_piece_surjective I a ha⟩
end
end PiExponent.ReesPolynomialPresentation
end OAI
end

-- 780 · ReesFiniteCover
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace PiExponent.ReesFiniteCover
open PiExponentSeshadri.ReesGrading
variable {R J : Type} [CommRing R] (I : Ideal R) (a : J → I)
variable (ha : Ideal.span (Set.range fun j => (a j).val) = I)
noncomputable local instance chartOpenImmersion (j : J) : IsOpenImmersion ((chartCover I).f (a j)) :=
  (chartCover I).map_prop (a j)
include ha
theorem adjoin_eq_top : Algebra.adjoin R (Set.range fun j => generator I (a j)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  apply top_unique
  intro z hz
  exact ReesPolynomialPresentation.presentation_surjective I a ha z
theorem adjoin_zero_eq_top :
    Algebra.adjoin (piece I 0) (Set.range fun j => generator I (a j)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  have hh : z ∈ Algebra.adjoin R (Set.range fun j => generator I (a j)) := by
    rw [adjoin_eq_top I a ha]
    trivial
  induction hh using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    exact (Algebra.adjoin (piece I 0) (Set.range fun j => generator I (a j))).algebraMap_mem
      (zeroEquiv I r)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy
theorem iSup_generator_basicOpen :
    (⨆ j, Proj.basicOpen (piece I) (generator I (a j))) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (piece I) (fun j => generator I (a j))
    (fun j => ⟨1, generator_mem I (a j)⟩) (adjoin_zero_eq_top I a ha)
theorem iSup_generator_opensRange :
    (⨆ j, ((chartCover I).f (a j)).opensRange) = ⊤ := by
  have h j : ((chartCover I).f (a j)).opensRange =
      Proj.basicOpen (piece I) (generator I (a j)) :=
    Proj.opensRange_awayι (piece I) _ (generator_mem I (a j)) (by decide)
  simp_rw [h]
  exact iSup_generator_basicOpen I a ha
public def cover : (affineBlowup I).AffineOpenCover where
  I₀ := J
  X j := CommRingCat.of (chart I (a j))
  f j := (chartCover I).f (a j)
  map_prop j := (chartCover I).map_prop (a j)
  idx x := (Opens.mem_iSup.mp ((iSup_generator_opensRange I a ha).ge (Set.mem_univ x))).choose
  covers x :=
    (Opens.mem_iSup.mp ((iSup_generator_opensRange I a ha).ge (Set.mem_univ x))).choose_spec
end PiExponent.ReesFiniteCover
end
end OAI
end

-- 781 · ReesExceptionalSheaf
section
namespace OAI
namespace PiExponentSeshadri.ReesGrading
noncomputable section
variable {R : Type} [CommRing R] (I : Ideal R)
theorem exceptionalLineBundle_sheaf_eq :
    (exceptionalLineBundle I).sheaf = IdealModule.closedModule (exceptionalIdeal I) := rfl
end
end PiExponentSeshadri.ReesGrading
end OAI
end

-- 782 · GradedLocalizationExact
section
namespace OAI
namespace PiExponent.GradedLocalizationExact
noncomputable section
variable {R M N P σR σM σN σP : Type*}
  [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [SetLike σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  [SetLike σN N] [AddSubgroupClass σN N]
  [SetLike σP P] [AddSubgroupClass σP P]
public def powerDenominator (a : R) (n : ℕ) : Submonoid.powers a :=
  ⟨a ^ n, ⟨n, rfl⟩⟩
@[simp] theorem powerDenominator_val (a : R) (n : ℕ) :
    (powerDenominator a n : R) = a ^ n := rfl
@[simp] theorem powerDenominator_zero (a : R) : powerDenominator a 0 = 1 := by
  apply Subtype.ext
  simp [powerDenominator]
theorem powerDenominator_add (a : R) (n k : ℕ) :
    powerDenominator a (n + k) = powerDenominator a n * powerDenominator a k := by
  apply Subtype.ext
  exact pow_add a n k
public def fraction (a : R) (m : M) (n : ℕ) : LocalizedModule (Submonoid.powers a) M :=
  LocalizedModule.mk m (powerDenominator a n)
@[simp] theorem fraction_zero (a : R) (n : ℕ) : fraction a (0 : M) n = 0 :=
  LocalizedModule.zero_mk _
@[simp] theorem fraction_neg (a : R) (m : M) (n : ℕ) :
    fraction a (-m) n = -fraction a m n := LocalizedModule.mk_neg
theorem fraction_add (a : R) (m m' : M) (n k : ℕ) :
    fraction a m n + fraction a m' k =
      fraction a (a ^ k • m + a ^ n • m') (n + k) := by
  simp only [fraction, powerDenominator_add, LocalizedModule.mk_add_mk,
    Submonoid.smul_def, powerDenominator_val]
theorem fraction_cancel (a : R) (m : M) (n k : ℕ) :
    fraction a (a ^ k • m) (n + k) = fraction a m n := by
  simpa only [fraction, powerDenominator_add, Submonoid.smul_def,
    powerDenominator_val] using
    LocalizedModule.mk_cancel_common_right (powerDenominator a n) (powerDenominator a k) m
theorem fraction_eq_zero (a : R) (m : M) (n : ℕ) :
    fraction a m n = 0 ↔ ∃ k : ℕ, a ^ k • m = 0 := by
  rw [← fraction_zero a 0, fraction, fraction, LocalizedModule.mk_eq]
  simp only [powerDenominator_zero, one_smul, smul_zero]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := s.property
    refine ⟨k, ?_⟩
    simpa only [Submonoid.smul_def, ← hk] using hs
  · rintro ⟨k, hk⟩
    exact ⟨powerDenominator a k, hk⟩
variable (𝒜 : ℤ → σR) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓜]
  (a : R) (e : ℤ) (ha : a ∈ 𝒜 e)
omit [AddSubgroupClass σM M] in
include ha in
theorem power_smul_mem {d : ℤ} {m : M} (hm : m ∈ 𝓜 d) (n : ℕ) :
    a ^ n • m ∈ 𝓜 (d + (n : ℤ) * e) := by
  have h := SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded n ha) hm
  simpa only [nsmul_eq_mul, vadd_eq_add, add_comm] using h
public def degreePiece (d : ℤ) : AddSubgroup (LocalizedModule (Submonoid.powers a) M) where
  carrier := {z | ∃ (n : ℕ) (m : M), m ∈ 𝓜 (d + (n : ℤ) * e) ∧ z = fraction a m n}
  zero_mem' := ⟨0, 0, zero_mem _, (fraction_zero a 0).symm⟩
  add_mem' := by
    rintro z z' ⟨n, m, hm, rfl⟩ ⟨k, m', hm', rfl⟩
    refine ⟨n + k, a ^ k • m + a ^ n • m', ?_, fraction_add a m m' n k⟩
    apply add_mem
    · have h := power_smul_mem 𝒜 𝓜 a e ha hm k
      convert h using 1
      push_cast
      ring_nf
    · have h := power_smul_mem 𝒜 𝓜 a e ha hm' n
      convert h using 1
      push_cast
      ring_nf
  neg_mem' := by
    rintro z ⟨n, m, hm, rfl⟩
    exact ⟨n, -m, neg_mem hm, (fraction_neg a m n).symm⟩
@[simp] theorem mem_degreePiece (d : ℤ) (z : LocalizedModule (Submonoid.powers a) M) :
    z ∈ degreePiece 𝒜 𝓜 a e ha d ↔
      ∃ (n : ℕ) (m : M), m ∈ 𝓜 (d + (n : ℤ) * e) ∧ z = fraction a m n := Iff.rfl
public def localizedMap (f : M →ₗ[R] N) :
    LocalizedModule (Submonoid.powers a) M →ₗ[R] LocalizedModule (Submonoid.powers a) N :=
  IsLocalizedModule.map (Submonoid.powers a) (LocalizedModule.mkLinearMap _ M)
    (LocalizedModule.mkLinearMap _ N) f
@[simp] theorem localizedMap_fraction (f : M →ₗ[R] N) (m : M) (n : ℕ) :
    localizedMap a f (fraction a m n) = fraction a (f m) n :=
  IsLocalizedModule.map_LocalizedModules _ f m _
variable (𝓝 : ℤ → σN) [SetLike.GradedSMul 𝒜 𝓝]
public def pieceMap (d : ℤ) (f : M →ₗ[R] N)
    (hf : ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i) :
    degreePiece 𝒜 𝓜 a e ha d →+ degreePiece 𝒜 𝓝 a e ha d where
  toFun z := ⟨localizedMap a f z.val, by
    obtain ⟨n, m, hm, hz⟩ := z.property
    refine ⟨n, f m, hf _ _ hm, ?_⟩
    rw [hz, localizedMap_fraction]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' z z' := Subtype.ext (map_add _ _ _)
@[simp] theorem pieceMap_coe (d : ℤ) (f : M →ₗ[R] N)
    (hf : ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i)
    (z : degreePiece 𝒜 𝓜 a e ha d) :
    (pieceMap 𝒜 𝓜 a e ha 𝓝 d f hf z).val = localizedMap a f z.val := rfl
section Decomposition
variable [DirectSum.Decomposition 𝓜] [DirectSum.Decomposition 𝓝]
theorem preserves_of_compatible (f : M →ₗ[R] N)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N)) :
    ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i := by
  intro i m hm
  have h := hf i m
  rw [DirectSum.decompose_of_mem_same 𝓜 hm] at h
  exact h.symm ▸ (DirectSum.decompose 𝓝 (f m) i).property
theorem homogeneous_preimage (f : M →ₗ[R] N)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N))
    {d : ℤ} {y : N} (hy : y ∈ 𝓝 d) (hrange : y ∈ LinearMap.range f) :
    ∃ x : M, x ∈ 𝓜 d ∧ f x = y := by
  obtain ⟨x, hx⟩ := hrange
  refine ⟨DirectSum.decompose 𝓜 x d, (DirectSum.decompose 𝓜 x d).property, ?_⟩
  rw [hf, hx, DirectSum.decompose_of_mem_same 𝓝 hy]
theorem pieceMap_surjective (d : ℤ) (f : M →ₗ[R] N)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N)) (hsurj : Function.Surjective f) :
    Function.Surjective
      (pieceMap 𝒜 𝓜 a e ha 𝓝 d f (preserves_of_compatible 𝓜 𝓝 f hf)) := by
  intro z
  obtain ⟨n, y, hy, hz⟩ := z.property
  obtain ⟨x, hx, hxy⟩ := homogeneous_preimage 𝓜 𝓝 f hf hy (hsurj y)
  refine ⟨⟨fraction a x n, n, x, hx, rfl⟩, ?_⟩
  apply Subtype.ext
  change localizedMap a f (fraction a x n) = z.val
  rw [localizedMap_fraction, hxy, ← hz]
variable (𝓟 : ℤ → σP) [SetLike.GradedSMul 𝒜 𝓟] [DirectSum.Decomposition 𝓟]
theorem pieceMap_exact (d : ℤ) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ i x, f (DirectSum.decompose 𝓜 x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N))
    (hg : ∀ i x, g (DirectSum.decompose 𝓝 x i : N) =
      (DirectSum.decompose 𝓟 (g x) i : P))
    (hex : Function.Exact f g) :
    Function.Exact
      (pieceMap 𝒜 𝓜 a e ha 𝓝 d f (preserves_of_compatible 𝓜 𝓝 f hf))
      (pieceMap 𝒜 𝓝 a e ha 𝓟 d g (preserves_of_compatible 𝓝 𝓟 g hg)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨n, y, hy, hzy⟩ := z.property
    have hzero : localizedMap a g z.val = 0 := congrArg Subtype.val hz
    rw [hzy, localizedMap_fraction, fraction_eq_zero] at hzero
    obtain ⟨k, hk⟩ := hzero
    have hclear : g (a ^ k • y) = 0 := by rw [map_smul, hk]
    have hy' : a ^ k • y ∈ 𝓝 (d + ((n + k : ℕ) : ℤ) * e) := by
      have h := power_smul_mem 𝒜 𝓝 a e ha hy k
      convert h using 1
      push_cast
      ring_nf
    obtain ⟨x, hx, hxy⟩ := homogeneous_preimage 𝓜 𝓝 f hf hy' ((hex _).mp hclear)
    refine ⟨⟨fraction a x (n + k), n + k, x, hx, rfl⟩, ?_⟩
    apply Subtype.ext
    change localizedMap a f (fraction a x (n + k)) = z.val
    rw [localizedMap_fraction, hxy, fraction_cancel, ← hzy]
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    obtain ⟨n, y, hy, hxy⟩ := x.property
    change localizedMap a g (localizedMap a f x.val) = 0
    rw [hxy, localizedMap_fraction, localizedMap_fraction,
      hex.apply_apply_eq_zero, fraction_zero]
end Decomposition
section FinitePresentation
variable [AddSubgroupClass σR R] [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition 𝓜]
  [IsNoetherianRing R] [Module.Finite R M]
theorem exists_exact_localized_free_presentation :
    ∃ (n₀ n₁ : ℕ) (w₀ : Fin n₀ → ℤ) (w₁ : Fin n₁ → ℤ)
      (f₀ : (Fin n₀ → R) →ₗ[R] M)
      (f₁ : (Fin n₁ → R) →ₗ[R] (Fin n₀ → R)),
      ∃ (hf₀ : ∀ i x,
        f₀ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) x i : Fin n₀ → R) =
          (DirectSum.decompose 𝓜 (f₀ x) i : M))
        (hf₁ : ∀ i x,
          f₁ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₁) x i : Fin n₁ → R) =
            (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) (f₁ x) i : Fin n₀ → R)),
        Function.Surjective f₀ ∧ LinearMap.range f₁ = f₀.ker ∧
        ∀ d : ℤ,
          Function.Surjective
            (pieceMap 𝒜 (ShiftedFreeGrading.piece 𝒜 w₀) a e ha 𝓜 d f₀
              (preserves_of_compatible (ShiftedFreeGrading.piece 𝒜 w₀) 𝓜 f₀ hf₀)) ∧
          Function.Exact
            (pieceMap 𝒜 (ShiftedFreeGrading.piece 𝒜 w₁) a e ha
              (ShiftedFreeGrading.piece 𝒜 w₀) d f₁
              (preserves_of_compatible (ShiftedFreeGrading.piece 𝒜 w₁)
                (ShiftedFreeGrading.piece 𝒜 w₀) f₁ hf₁))
            (pieceMap 𝒜 (ShiftedFreeGrading.piece 𝒜 w₀) a e ha 𝓜 d f₀
              (preserves_of_compatible (ShiftedFreeGrading.piece 𝒜 w₀) 𝓜 f₀ hf₀)) := by
  obtain ⟨n₀, n₁, w₀, w₁, f₀, f₁, hsurj, hex, hf₀, hf₁⟩ :=
    GradedSerre.exists_graded_free_presentation 𝒜 𝓜
  refine ⟨n₀, n₁, w₀, w₁, f₀, f₁, hf₀, hf₁, hsurj, hex, ?_⟩
  intro d
  refine ⟨pieceMap_surjective 𝒜 (ShiftedFreeGrading.piece 𝒜 w₀) a e ha 𝓜 d f₀ hf₀ hsurj,
    pieceMap_exact 𝒜 (ShiftedFreeGrading.piece 𝒜 w₁) a e ha
      (ShiftedFreeGrading.piece 𝒜 w₀) 𝓜 d f₁ f₀ hf₁ hf₀ ?_⟩
  exact LinearMap.exact_iff.mpr hex.symm
end FinitePresentation
end
end PiExponent.GradedLocalizationExact
end OAI
end


-- 783 · GradedCech
section
namespace OAI
namespace PiExponent.GradedCech
noncomputable section
open scoped BigOperators
open GradedLocalizationExact
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
theorem divisor_isUnit (a c : R) (hac : a ∣ c) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers c) M)) a) := by
  obtain ⟨b, rfl⟩ := hac
  have h := IsLocalizedModule.Away.isUnit_algebraMap
    (LocalizedModule.mkLinearMap (Submonoid.powers (a * b)) M) (a * b)
  rw [map_mul] at h
  exact (((Commute.all a b).map (algebraMap R
    (Module.End R (LocalizedModule (Submonoid.powers (a * b)) M)))).isUnit_mul_iff.mp h).1
theorem divisor_powers_isUnit (a c : R) (hac : a ∣ c) (s : Submonoid.powers a) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers c) M)) s) := by
  obtain ⟨n, hn⟩ := s.property
  rw [← hn, map_pow]
  exact (divisor_isUnit (M := M) a c hac).pow n
public def restriction (a c : R) (hac : a ∣ c) :
    LocalizedModule (Submonoid.powers a) M →ₗ[R]
      LocalizedModule (Submonoid.powers c) M :=
  LocalizedModule.lift (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers c) M)
    (divisor_powers_isUnit a c hac)
@[simp] theorem restriction_mk_one (a c : R) (hac : a ∣ c) (m : M) :
    restriction a c hac (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
  exact LocalizedModule.lift_mk_one _ _ _ m
@[simp] theorem restriction_fraction_zero (a c : R) (hac : a ∣ c) (m : M) :
    restriction a c hac (fraction a m 0) = fraction c m 0 := by
  simpa only [fraction, powerDenominator_zero] using restriction_mk_one a c hac m
theorem power_smul_fraction (a : R) (m : M) (n : ℕ) :
    a ^ n • fraction a m n = fraction a m 0 := by
  simp only [fraction, powerDenominator_zero, LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel (powerDenominator a n) m
theorem restriction_fraction (a b : R) (m : M) (n : ℕ) :
    restriction a (a * b) (dvd_mul_right a b) (fraction a m n) =
      fraction (a * b) (b ^ n • m) n := by
  have hu := (divisor_isUnit (M := M) a (a * b) (dvd_mul_right a b)).pow n
  rw [← map_pow] at hu
  apply ((Module.End.isUnit_iff _).mp hu).injective
  change a ^ n • restriction a (a * b) (dvd_mul_right a b) (fraction a m n) =
    a ^ n • fraction (a * b) (b ^ n • m) n
  rw [← map_smul, power_smul_fraction, restriction_fraction_zero]
  change fraction (a * b) m 0 =
    a ^ n • LocalizedModule.mk (b ^ n • m) (powerDenominator (a * b) n)
  rw [LocalizedModule.smul'_mk, smul_smul, ← mul_pow]
  simpa only [fraction, LocalizedModule.smul'_mk] using
    (power_smul_fraction (a * b) m n).symm
theorem restriction_refl (a : R) : restriction (M := M) a a dvd_rfl = LinearMap.id := by
  apply IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (divisor_powers_isUnit a a dvd_rfl)
  apply LinearMap.ext
  intro m
  exact restriction_mk_one a a dvd_rfl m
theorem restriction_comp (a b c : R) (hab : a ∣ b) (hbc : b ∣ c) :
    (restriction b c hbc).comp (restriction (M := M) a b hab) =
      restriction a c (hab.trans hbc) := by
  apply IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (divisor_powers_isUnit a c (hab.trans hbc))
  apply LinearMap.ext
  intro m
  simp only [LinearMap.comp_apply, LocalizedModule.mkLinearMap_apply, restriction_mk_one]
theorem restriction_localizedMap {N : Type*} [AddCommGroup N] [Module R N]
    (a c : R) (hac : a ∣ c) (f : M →ₗ[R] N) :
    (localizedMap c f).comp (restriction (M := M) a c hac) =
      (restriction (M := N) a c hac).comp (localizedMap a f) := by
  apply IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (divisor_powers_isUnit (M := N) a c hac)
  apply LinearMap.ext
  intro m
  simp only [LinearMap.comp_apply, LocalizedModule.mkLinearMap_apply]
  rw [show LocalizedModule.mk m (1 : Submonoid.powers a) = fraction a m 0 by
    simp only [fraction, powerDenominator_zero]]
  rw [restriction_fraction_zero, localizedMap_fraction,
    localizedMap_fraction, restriction_fraction_zero]
variable {σR σM : Type*} [SetLike σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σR) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓜]
public def degreeRestriction (a c : R) (ea ec : ℤ)
    (ha : a ∈ 𝒜 ea) (hc : c ∈ 𝒜 ec)
    (hfactor : ∃ b : R, b ∈ 𝒜 (ec - ea) ∧ c = a * b) (d : ℤ) :
    degreePiece 𝒜 𝓜 a ea ha d →+ degreePiece 𝒜 𝓜 c ec hc d where
  toFun z := ⟨restriction a c (by obtain ⟨b, _, hb⟩ := hfactor; exact ⟨b, hb⟩) z.val, by
    obtain ⟨n, m, hm, hz⟩ := z.property
    obtain ⟨b, hb, rfl⟩ := hfactor
    refine ⟨n, b ^ n • m, ?_, ?_⟩
    · have h := power_smul_mem 𝒜 𝓜 b (ec - ea) hb hm n
      convert h using 1
      ring_nf
    · rw [hz]
      exact restriction_fraction a b m n⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' z z' := Subtype.ext (map_add _ _ _)
@[simp] theorem degreeRestriction_coe (a c : R) (ea ec : ℤ)
    (ha : a ∈ 𝒜 ea) (hc : c ∈ 𝒜 ec)
    (hfactor : ∃ b : R, b ∈ 𝒜 (ec - ea) ∧ c = a * b) (d : ℤ)
    (z : degreePiece 𝒜 𝓜 a ea ha d) :
    (degreeRestriction 𝒜 𝓜 a c ea ec ha hc hfactor d z).val =
      restriction a c (by obtain ⟨b, _, hb⟩ := hfactor; exact ⟨b, hb⟩) z.val := rfl
section Cover
variable {J : Type*} [DecidableEq J] (x : J → R) (hx : ∀ j, x j ∈ 𝒜 1)
public def coverProduct (s : Finset J) : R := ∏ j ∈ s, x j
include hx in
theorem coverProduct_mem (s : Finset J) : coverProduct x s ∈ 𝒜 (s.card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simpa [coverProduct] using (SetLike.one_mem_graded 𝒜)
  | @insert j s hj hs =>
      have h := SetLike.GradedMul.mul_mem (hx j) hs
      simpa [coverProduct, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
        Nat.cast_add, add_comm] using h
include hx in
theorem coverProduct_factor {s t : Finset J} (hst : s ⊆ t) :
    ∃ b : R, b ∈ 𝒜 ((t.card : ℤ) - (s.card : ℤ)) ∧
      coverProduct x t = coverProduct x s * b := by
  refine ⟨coverProduct x (t \ s), ?_, ?_⟩
  · have h := coverProduct_mem 𝒜 x hx (t \ s)
    rwa [Finset.card_sdiff_of_subset hst, Nat.cast_sub (Finset.card_le_card hst)] at h
  · exact (Finset.prod_sdiff hst).symm.trans (mul_comm _ _)
include hx in
theorem coverProduct_dvd {s t : Finset J} (hst : s ⊆ t) :
    coverProduct x s ∣ coverProduct x t := by
  obtain ⟨b, _, hb⟩ := coverProduct_factor 𝒜 x hx hst
  exact ⟨b, hb⟩
public abbrev IntersectionPiece (s : Finset J) (d : ℤ) :=
  degreePiece 𝒜 𝓜 (coverProduct x s) (s.card : ℤ) (coverProduct_mem 𝒜 x hx s) d
public def setRestriction {s t : Finset J} (hst : s ⊆ t) (d : ℤ) :
    IntersectionPiece 𝒜 𝓜 x hx s d →+ IntersectionPiece 𝒜 𝓜 x hx t d :=
  degreeRestriction 𝒜 𝓜 _ _ _ _ (coverProduct_mem 𝒜 x hx s)
    (coverProduct_mem 𝒜 x hx t) (coverProduct_factor 𝒜 x hx hst) d
@[simp] theorem setRestriction_coe {s t : Finset J} (hst : s ⊆ t) (d : ℤ)
    (z : IntersectionPiece 𝒜 𝓜 x hx s d) :
    (setRestriction 𝒜 𝓜 x hx hst d z).val =
      restriction (coverProduct x s) (coverProduct x t) (coverProduct_dvd 𝒜 x hx hst) z.val := rfl
@[simp] theorem setRestriction_refl (s : Finset J) (d : ℤ)
    (z : IntersectionPiece 𝒜 𝓜 x hx s d) : setRestriction 𝒜 𝓜 x hx (s := s) le_rfl d z = z := by
  apply Subtype.ext
  rw [setRestriction_coe, restriction_refl]
  rfl
theorem setRestriction_comp {s t u : Finset J} (hst : s ⊆ t) (htu : t ⊆ u)
    (d : ℤ) (z : IntersectionPiece 𝒜 𝓜 x hx s d) :
    setRestriction 𝒜 𝓜 x hx htu d (setRestriction 𝒜 𝓜 x hx hst d z) =
      setRestriction 𝒜 𝓜 x hx (hst.trans htu) d z := by
  apply Subtype.ext
  simp only [setRestriction_coe]
  exact DFunLike.congr_fun (restriction_comp (coverProduct x s) (coverProduct x t)
    (coverProduct x u) (coverProduct_dvd 𝒜 x hx hst) (coverProduct_dvd 𝒜 x hx htu)) z.val
public def tupleSet {n : ℕ} (t : Fin n → J) : Finset J := Finset.univ.image t
theorem tupleSet_comp_subset {m n : ℕ} (t : Fin n → J) (f : Fin m → Fin n) :
    tupleSet (t ∘ f) ⊆ tupleSet t := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨f i, Finset.mem_univ _, rfl⟩
public abbrev Cochain (d : ℤ) (q : ℕ) :=
  ∀ t : Fin (q + 1) → J, IntersectionPiece 𝒜 𝓜 x hx (tupleSet t) d
public def differential (d : ℤ) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    Cochain 𝒜 𝓜 x hx d (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    setRestriction 𝒜 𝓜 x hx (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove))
@[simp] theorem differential_zero (d : ℤ) {q : ℕ} :
    differential 𝒜 𝓜 x hx d (0 : Cochain 𝒜 𝓜 x hx d q) = 0 := by
  funext t
  simp only [differential, Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
theorem differential_sub (d : ℤ) {q : ℕ} (c b : Cochain 𝒜 𝓜 x hx d q) :
    differential 𝒜 𝓜 x hx d (c - b) = differential 𝒜 𝓜 x hx d c - differential 𝒜 𝓜 x hx d b := by
  funext t
  simp only [differential, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
theorem tupleSet_subset {L : Type*} (s : Finset J) (f : L → J)
    (hf : ∀ l, f l ∈ s) {n : ℕ} (t : Fin n → L) : tupleSet (f ∘ t) ⊆ s := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact hf (t i)
public def evaluate (d : ℤ) {L : Type*} (s : Finset J) (f : L → J)
    (hf : ∀ l, f l ∈ s) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    ProjectiveMonomialCechHigher.Cochain L (IntersectionPiece 𝒜 𝓜 x hx s d) q :=
  fun t => setRestriction 𝒜 𝓜 x hx (tupleSet_subset s f hf t) d (c (f ∘ t))
theorem evaluate_differential (d : ℤ) {L : Type*} (s : Finset J) (f : L → J)
    (hf : ∀ l, f l ∈ s) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    evaluate 𝒜 𝓜 x hx d s f hf (differential 𝒜 𝓜 x hx d c) =
      ProjectiveMonomialCechHigher.differential (evaluate 𝒜 𝓜 x hx d s f hf c) := by
  funext t
  simp only [evaluate, differential, ProjectiveMonomialCechHigher.differential,
    map_sum, map_zsmul, setRestriction_comp]
  rfl
theorem differential_squared (d : ℤ) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    differential 𝒜 𝓜 x hx d (differential 𝒜 𝓜 x hx d c) = 0 := by
  funext t
  have ht : ∀ i, t i ∈ tupleSet t := fun i =>
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have h := congrFun (ProjectiveMonomialCechHigher.differential_squared
    (evaluate 𝒜 𝓜 x hx d (tupleSet t) t ht c)) id
  rw [← evaluate_differential, ← evaluate_differential] at h
  change setRestriction 𝒜 𝓜 x hx le_rfl d
    (differential 𝒜 𝓜 x hx d (differential 𝒜 𝓜 x hx d c) t) = 0 at h
  simpa only [setRestriction_refl, Pi.zero_apply] using h
public def differentialHom (d : ℤ) (q : ℕ) :
    Cochain 𝒜 𝓜 x hx d q →+ Cochain 𝒜 𝓜 x hx d (q + 1) where
  toFun := differential 𝒜 𝓜 x hx d
  map_zero' := differential_zero 𝒜 𝓜 x hx d
  map_add' c b := by
    funext t
    simp only [differential, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
public def augmentation (d : ℤ) : 𝓜 d →+ Cochain 𝒜 𝓜 x hx d 0 where
  toFun m t := ⟨fraction (coverProduct x (tupleSet t)) (m : M) 0,
    0, m, by simpa only [Nat.cast_zero, zero_mul, add_zero] using m.property, rfl⟩
  map_zero' := by
    funext t
    exact Subtype.ext (fraction_zero _ _)
  map_add' m n := by
    funext t
    apply Subtype.ext
    simpa only [fraction, powerDenominator_zero, Pi.add_apply, AddMemClass.coe_add,
      LocalizedModule.mkLinearMap_apply] using
      (LocalizedModule.mkLinearMap (Submonoid.powers (coverProduct x (tupleSet t))) M).map_add
        (m : M) (n : M)
@[simp] theorem augmentation_coe (d : ℤ) (m : 𝓜 d) (t : Fin 1 → J) :
    (augmentation 𝒜 𝓜 x hx d m t).val = fraction (coverProduct x (tupleSet t)) (m : M) 0 := rfl
theorem differential_augmentation (d : ℤ) (m : 𝓜 d) :
    differential 𝒜 𝓜 x hx d (augmentation 𝒜 𝓜 x hx d m) = 0 := by
  funext t
  apply Subtype.ext
  simp [differential, Fin.sum_univ_succ, setRestriction_coe,
    augmentation_coe, restriction_fraction_zero]
  change restriction _ _ _ (fraction _ (m : M) 0) + -fraction _ (m : M) 0 = 0
  rw [restriction_fraction_zero, add_neg_cancel]
section Maps
variable {N σN : Type*} [AddCommGroup N] [Module R N]
  [SetLike σN N] [AddSubgroupClass σN N]
  (𝓝 : ℤ → σN) [SetLike.GradedSMul 𝒜 𝓝]
  (f : M →ₗ[R] N) (hf : ∀ i m, m ∈ 𝓜 i → f m ∈ 𝓝 i)
theorem pieceMap_setRestriction {s t : Finset J} (hst : s ⊆ t) (d : ℤ)
    (z : IntersectionPiece 𝒜 𝓜 x hx s d) :
    pieceMap 𝒜 𝓜 (coverProduct x t) _ (coverProduct_mem 𝒜 x hx t) 𝓝 d f hf
        (setRestriction 𝒜 𝓜 x hx hst d z) =
      setRestriction 𝒜 𝓝 x hx hst d
        (pieceMap 𝒜 𝓜 (coverProduct x s) _ (coverProduct_mem 𝒜 x hx s) 𝓝 d f hf z) := by
  apply Subtype.ext
  simp only [pieceMap_coe, setRestriction_coe]
  exact DFunLike.congr_fun (restriction_localizedMap (coverProduct x s) (coverProduct x t)
    (coverProduct_dvd 𝒜 x hx hst) f) z.val
public def cochainMap (d : ℤ) (q : ℕ) : Cochain 𝒜 𝓜 x hx d q →+ Cochain 𝒜 𝓝 x hx d q where
  toFun c t := pieceMap 𝒜 𝓜 (coverProduct x (tupleSet t)) _
    (coverProduct_mem 𝒜 x hx (tupleSet t)) 𝓝 d f hf (c t)
  map_zero' := by funext t; exact map_zero _
  map_add' c b := by funext t; exact map_add _ _ _
theorem cochainMap_differential (d : ℤ) {q : ℕ} (c : Cochain 𝒜 𝓜 x hx d q) :
    cochainMap 𝒜 𝓜 x hx 𝓝 f hf d (q + 1) (differential 𝒜 𝓜 x hx d c) =
      differential 𝒜 𝓝 x hx d (cochainMap 𝒜 𝓜 x hx 𝓝 f hf d q c) := by
  funext t
  simp only [cochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, differential,
    map_sum, map_zsmul, pieceMap_setRestriction]
theorem cochainMap_injective (d : ℤ) (q : ℕ) (hinj : Function.Injective f) :
    Function.Injective (cochainMap 𝒜 𝓜 x hx 𝓝 f hf d q) := by
  intro c b h
  funext t
  apply Subtype.ext
  have ht := congrArg Subtype.val (congrFun h t)
  exact (IsLocalizedModule.map_injective (Submonoid.powers (coverProduct x (tupleSet t)))
    (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) f hinj) ht
public def globalPieceMap (d : ℤ) : 𝓜 d →+ 𝓝 d where
  toFun m := ⟨f m, hf d m m.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
theorem augmentation_natural (d : ℤ) (m : 𝓜 d) :
    cochainMap 𝒜 𝓜 x hx 𝓝 f hf d 0 (augmentation 𝒜 𝓜 x hx d m) =
      augmentation 𝒜 𝓝 x hx d (globalPieceMap 𝓜 𝓝 f hf d m) := by
  funext t
  apply Subtype.ext
  change localizedMap (coverProduct x (tupleSet t)) f
      (fraction (coverProduct x (tupleSet t)) (m : M) 0) =
    fraction (coverProduct x (tupleSet t)) (f m) 0
  exact localizedMap_fraction _ f m 0
end Maps
section Exactness
variable {N P σN σP : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
  [SetLike σN N] [AddSubgroupClass σN N]
  [SetLike σP P] [AddSubgroupClass σP P]
  (𝓝 : ℤ → σN) (𝓟 : ℤ → σP)
  [SetLike.GradedSMul 𝒜 𝓝] [SetLike.GradedSMul 𝒜 𝓟]
  [DirectSum.Decomposition 𝓜] [DirectSum.Decomposition 𝓝] [DirectSum.Decomposition 𝓟]
theorem cochainMap_surjective (d : ℤ) (q : ℕ) (f : M →ₗ[R] N)
    (hf : ∀ i z, f (DirectSum.decompose 𝓜 z i : M) =
      (DirectSum.decompose 𝓝 (f z) i : N)) (hsurj : Function.Surjective f) :
    Function.Surjective (cochainMap 𝒜 𝓜 x hx 𝓝 f
      (preserves_of_compatible 𝓜 𝓝 f hf) d q) := by
  intro c
  have ht (t : Fin (q + 1) → J) := pieceMap_surjective 𝒜 𝓜
    (coverProduct x (tupleSet t)) _ (coverProduct_mem 𝒜 x hx (tupleSet t))
    𝓝 d f hf hsurj (c t)
  choose b hb using ht
  exact ⟨b, funext hb⟩
theorem cochainMap_exact (d : ℤ) (q : ℕ) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ i z, f (DirectSum.decompose 𝓜 z i : M) =
      (DirectSum.decompose 𝓝 (f z) i : N))
    (hg : ∀ i z, g (DirectSum.decompose 𝓝 z i : N) =
      (DirectSum.decompose 𝓟 (g z) i : P)) (hex : Function.Exact f g) :
    Function.Exact
      (cochainMap 𝒜 𝓜 x hx 𝓝 f (preserves_of_compatible 𝓜 𝓝 f hf) d q)
      (cochainMap 𝒜 𝓝 x hx 𝓟 g (preserves_of_compatible 𝓝 𝓟 g hg) d q) := by
  intro c
  have hlocal (t : Fin (q + 1) → J) := pieceMap_exact 𝒜 𝓜
    (coverProduct x (tupleSet t)) _ (coverProduct_mem 𝒜 x hx (tupleSet t))
    𝓝 𝓟 d f g hf hg hex
  constructor
  · intro hc
    have ht (t : Fin (q + 1) → J) := (hlocal t (c t)).mp (congrFun hc t)
    choose b hb using ht
    exact ⟨b, funext hb⟩
  · rintro ⟨b, rfl⟩
    funext t
    exact (hlocal t).apply_apply_eq_zero (b t)
end Exactness
end Cover
end
end PiExponent.GradedCech
end OAI
end

-- 784 · GradedPolynomialLaurent
section
namespace OAI
namespace PiExponent.GradedPolynomialLaurent
noncomputable section
open scoped BigOperators
open PiExponent.GradedCech PiExponent.GradedLocalizationExact PiExponent.ProjectiveMonomialCech
open scoped Classical
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {J R : Type*} [CommRing R]
public abbrev GroupAlgebra := AddMonoidAlgebra R (J → ℤ)
public def natExponentHom : (J →₀ ℕ) →+ (J → ℤ) where
  toFun b j := b j
  map_zero' := by ext j; simp
  map_add' := by intro a b; ext j; simp
public def polynomialToGroupAlgebra : MvPolynomial J R →+* GroupAlgebra (J := J) (R := R) :=
  AddMonoidAlgebra.mapDomainRingHom R natExponentHom
theorem polynomialToGroupAlgebra_injective :
    Function.Injective (polynomialToGroupAlgebra (J := J) (R := R)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b hab
  ext j
  exact Int.natCast_inj.mp (congrFun hab j)
public def product (s : Finset J) : MvPolynomial J R := ∏ j ∈ s, MvPolynomial.X j
public def productExponent (s : Finset J) : J → ℤ := ∑ j ∈ s, natExponentHom (Finsupp.single j 1)
theorem single_isUnit (a : J → ℤ) :
    IsUnit (AddMonoidAlgebra.single a (1 : R) : GroupAlgebra (J := J) (R := R)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨AddMonoidAlgebra.single (-a) 1, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single]
  simp only [add_neg_cancel, one_mul]
  rfl
@[simp] theorem polynomialToGroupAlgebra_X (j : J) :
    polynomialToGroupAlgebra (R := R) (MvPolynomial.X j) =
      AddMonoidAlgebra.single (natExponentHom (Finsupp.single j 1)) 1 := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  exact AddMonoidAlgebra.mapDomain_single
@[simp] theorem polynomialToGroupAlgebra_product (s : Finset J) :
    polynomialToGroupAlgebra (R := R) (product s) =
      AddMonoidAlgebra.single (productExponent s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [product, productExponent, Finset.prod_empty, Finset.sum_empty, map_one]
      rfl
  | @insert j s hj ih =>
      simp only [product, Finset.prod_insert hj, map_mul] at *
      rw [polynomialToGroupAlgebra_X, ih, AddMonoidAlgebra.single_mul_single]
      simp [productExponent, hj]
theorem product_isUnit (s : Finset J) :
    IsUnit (polynomialToGroupAlgebra (R := R) (product s)) := by
  rw [polynomialToGroupAlgebra_product]
  exact single_isUnit _
public def ringLocalizationMap (s : Finset J) :
    Localization.Away (product (R := R) s) →+* GroupAlgebra (J := J) (R := R) :=
  Localization.awayLift polynomialToGroupAlgebra (product s) (product_isUnit s)
@[simp] theorem ringLocalizationMap_base (s : Finset J) (p : MvPolynomial J R) :
    ringLocalizationMap s (algebraMap _ _ p) = polynomialToGroupAlgebra p :=
  IsLocalization.Away.lift_eq (product s) (product_isUnit s) p
theorem ringLocalizationMap_injective (s : Finset J) :
    Function.Injective (ringLocalizationMap (R := R) s) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (product (R := R) s)) (ringLocalizationMap s)).mpr
  intro p q
  constructor
  · exact congrArg _
  · intro h
    rw [ringLocalizationMap_base, ringLocalizationMap_base] at h
    exact congrArg _ (polynomialToGroupAlgebra_injective h)
public def moduleRingEquiv (s : Finset J) :
    LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R) ≃ₗ[MvPolynomial J R]
      Localization.Away (product (R := R) s) :=
  IsLocalizedModule.iso _ (Algebra.linearMap _ _)
@[simp] theorem moduleRingEquiv_fraction (s : Finset J) (p : MvPolynomial J R) (n : ℕ) :
    moduleRingEquiv s (fraction (product s) p n) = Localization.mk p (powerDenominator (product s) n) := by
  change IsLocalizedModule.mk' (Algebra.linearMap (MvPolynomial J R)
    (Localization.Away (product (R := R) s))) p (powerDenominator (product s) n) = _
  rw [← IsLocalization.mk'_eq_mk', Localization.mk_eq_mk']
public def moduleToGroupAlgebra (s : Finset J) :
    LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R) →+
      GroupAlgebra (J := J) (R := R) :=
  (ringLocalizationMap s).toAddMonoidHom.comp (moduleRingEquiv s).toAddMonoidHom
theorem moduleToGroupAlgebra_injective (s : Finset J) :
    Function.Injective (moduleToGroupAlgebra (R := R) s) :=
  (ringLocalizationMap_injective s).comp (moduleRingEquiv s).injective
@[simp] theorem moduleToGroupAlgebra_fraction (s : Finset J) (p : MvPolynomial J R) (n : ℕ) :
    moduleToGroupAlgebra s (fraction (product s) p n) =
      polynomialToGroupAlgebra p * AddMonoidAlgebra.single (-(n • productExponent s)) 1 := by
  have hinv : polynomialToGroupAlgebra (R := R) (product s) *
      AddMonoidAlgebra.single (-productExponent s) 1 = 1 := by
    rw [polynomialToGroupAlgebra_product, AddMonoidAlgebra.single_mul_single]
    simp only [add_neg_cancel, one_mul]
    rfl
  change ringLocalizationMap s (moduleRingEquiv s (fraction _ p n)) = _
  rw [moduleRingEquiv_fraction]
  change Localization.awayLift polynomialToGroupAlgebra (product s)
    (isUnit_iff_exists_inv.mpr ⟨_, hinv⟩) _ = _
  unfold powerDenominator
  rw [Localization.awayLift_mk polynomialToGroupAlgebra (product s) p
    (AddMonoidAlgebra.single (-productExponent s) 1) hinv n]
  simp only [AddMonoidAlgebra.single_pow, one_pow, smul_neg]
@[simp] theorem productExponent_apply (s : Finset J) (j : J) :
    productExponent s j = if j ∈ s then 1 else 0 := by
  classical
  simp [productExponent, Finset.sum_apply, natExponentHom, Finsupp.single_apply]
variable [Fintype J]
@[simp] theorem sum_productExponent (s : Finset J) : ∑ j, productExponent s j = (s.card : ℤ) := by
  classical
  simp [productExponent_apply]
omit [Fintype J] in
theorem natExponentHom_injective : Function.Injective (natExponentHom (J := J)) := by
  intro a b hab
  ext j
  exact Int.natCast_inj.mp (congrFun hab j)
omit [Fintype J] in
@[simp] theorem polynomialToGroupAlgebra_coefficient (p : MvPolynomial J R) (b : J →₀ ℕ) :
    (polynomialToGroupAlgebra p).coeff (natExponentHom b) = p.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_add, hp, hq]
  | monomial d r =>
    change (AddMonoidAlgebra.mapDomain natExponentHom (AddMonoidAlgebra.single d r)).coeff
      (natExponentHom b) = MvPolynomial.coeff b (MvPolynomial.monomial d r)
    simp only [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, MvPolynomial.coeff_monomial, natExponentHom_injective.eq_iff]
theorem polynomialToGroupAlgebra_support {d : ℤ} (p : MvPolynomial J R)
    (hp : p.IsWeightedHomogeneous (1 : J → ℤ) d) (a : J → ℤ)
    (ha : (polynomialToGroupAlgebra p).coeff a ≠ 0) :
    (∑ j, a j = d) ∧ ∀ j, 0 ≤ a j := by
  obtain ⟨b, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero ha
  rw [polynomialToGroupAlgebra_coefficient] at ha
  constructor
  · simpa only [Finsupp.weight_eq_sum, Pi.one_apply, nsmul_eq_mul, mul_one,
      natExponentHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hp ha
  · intro j
    exact Int.natCast_nonneg _
omit [Fintype J] in
@[simp] theorem moduleToGroupAlgebra_fraction_coefficient
    (s : Finset J) (p : MvPolynomial J R) (n : ℕ) (a : J → ℤ) :
    (moduleToGroupAlgebra s (fraction (product s) p n)).coeff a =
      (polynomialToGroupAlgebra p).coeff (a + n • productExponent s) := by
  rw [moduleToGroupAlgebra_fraction]
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, mul_one]
public abbrev grading : ℤ → Submodule R (MvPolynomial J R) :=
  MvPolynomial.weightedHomogeneousSubmodule R (1 : J → ℤ)
omit [Fintype J] in
theorem variable_mem (j : J) : MvPolynomial.X j ∈ grading (R := R) (J := J) 1 :=
  MvPolynomial.isWeightedHomogeneous_X R (1 : J → ℤ) j
omit [Fintype J] in
theorem product_mem (s : Finset J) : product (R := R) s ∈ grading (R := R) (s.card : ℤ) := by
  classical
  exact coverProduct_mem grading MvPolynomial.X variable_mem s
public abbrev Piece (s : Finset J) (d : ℤ) :=
  degreePiece (grading (J := J) (R := R)) (grading (J := J) (R := R)) (product (R := R) s) (s.card : ℤ) (product_mem (R := R) s) d
theorem piece_support (s : Finset J) (d : ℤ) (z : Piece (R := R) s d)
    (a : J → ℤ) (ha : (moduleToGroupAlgebra s z.val).coeff a ≠ 0) :
    (∑ j, a j = d) ∧ ∀ j, j ∉ s → 0 ≤ a j := by
  obtain ⟨n, p, hp, hz⟩ := z.property
  rw [hz, moduleToGroupAlgebra_fraction_coefficient] at ha
  obtain ⟨hd, hn⟩ := polynomialToGroupAlgebra_support p hp _ ha
  constructor
  · simp only [Pi.add_apply, Finset.sum_add_distrib,
      sum_productExponent, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, ← Finset.mul_sum] at hd
    omega
  · intro j hj
    simpa only [Pi.add_apply, Pi.smul_apply, productExponent_apply, if_neg hj,
      smul_zero, add_zero] using hn j
public def pieceToLaurent (s : Finset J) (d : ℤ) : Piece (R := R) s d →+ Laurent J R d :=
  (Finsupp.subtypeDomainAddMonoidHom (p := fun a : J → ℤ => ∑ j, a j = d)).comp
    ((AddMonoidAlgebra.coeffAddEquiv).toAddMonoidHom.comp
      ((moduleToGroupAlgebra s).comp (degreePiece grading grading (product s)
        s.card (product_mem s) d).subtype))
@[simp] theorem pieceToLaurent_coefficient (s : Finset J) (d : ℤ)
    (z : Piece (R := R) s d) (a : Monomial J d) :
    pieceToLaurent s d z a = (moduleToGroupAlgebra s z.val).coeff a.val := rfl
theorem pieceToLaurent_regular (s : Finset J) (d : ℤ) (z : Piece (R := R) s d) :
    RegularOn (s : Set J) (pieceToLaurent s d z) := by
  intro a ha j hj
  by_contra hjs
  exact (not_lt_of_ge ((piece_support s d z a.val ha).2 j hjs)) hj
theorem pieceToLaurent_injective (s : Finset J) (d : ℤ) :
    Function.Injective (pieceToLaurent (R := R) s d) := by
  intro z w h
  apply Subtype.ext
  apply moduleToGroupAlgebra_injective s
  ext a
  by_cases ha : ∑ j, a j = d
  · exact congrArg (fun l : Laurent J R d => l ⟨a, ha⟩) h
  · have hz : (moduleToGroupAlgebra s z.val).coeff a = 0 := by
      by_contra hz
      exact ha (piece_support s d z a hz).1
    have hw : (moduleToGroupAlgebra s w.val).coeff a = 0 := by
      by_contra hw
      exact ha (piece_support s d w a hw).1
    rw [hz, hw]
theorem exists_cleared_exponent (s : Finset J) (a : J → ℤ)
    (ha : ∀ j, j ∉ s → 0 ≤ a j) :
    ∃ (n : ℕ) (b : J →₀ ℕ), natExponentHom b = a + n • productExponent s := by
  classical
  let n : ℕ := ∑ j, (-a j).toNat
  have hnn : ∀ j, 0 ≤ a j + (n : ℤ) := by
    intro j
    have hn : (-a j).toNat ≤ n :=
      Finset.single_le_sum (fun k _ => Nat.zero_le ((-a k).toNat)) (Finset.mem_univ j)
    have hn' : ((-a j).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  have hnonneg : ∀ j, 0 ≤ (a + n • productExponent s) j := by
    intro j
    by_cases hj : j ∈ s
    · simpa [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, productExponent_apply, hj] using hnn j
    · simpa only [Pi.add_apply, Pi.smul_apply, productExponent_apply, if_neg hj,
        smul_zero, add_zero] using ha j hj
  refine ⟨n, Finsupp.equivFunOnFinite.symm (fun j => ((a + n • productExponent s) j).toNat), ?_⟩
  funext j
  exact Int.toNat_of_nonneg (hnonneg j)
theorem single_in_piece_range (s : Finset J) (d : ℤ) (a : Monomial J d) (r : R)
    (ha : ∀ j, j ∉ s → 0 ≤ a.val j) :
    ∃ z : Piece (R := R) s d, pieceToLaurent s d z = Finsupp.single a r := by
  classical
  obtain ⟨n, b, hb⟩ := exists_cleared_exponent s a.val ha
  have hdeg : Finsupp.weight (1 : J → ℤ) b = d + (n : ℤ) * (s.card : ℤ) := by
    simp only [Finsupp.weight_eq_sum, Pi.one_apply, nsmul_eq_mul, mul_one]
    change (∑ j, natExponentHom b j) = _
    rw [hb]
    simp only [Pi.add_apply, Finset.sum_add_distrib,
      sum_productExponent, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, ← Finset.mul_sum, a.property]
  let z : Piece (R := R) s d := ⟨fraction (product s) (MvPolynomial.monomial b r) n,
    n, MvPolynomial.monomial b r, MvPolynomial.isWeightedHomogeneous_monomial _ b r hdeg, rfl⟩
  have hz : moduleToGroupAlgebra s z.val = AddMonoidAlgebra.single a.val r := by
    change moduleToGroupAlgebra s (fraction (product s) (MvPolynomial.monomial b r) n) = _
    rw [moduleToGroupAlgebra_fraction]
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single b r) * _ = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, hb]
    simp
  refine ⟨z, ?_⟩
  ext a'
  rw [pieceToLaurent_coefficient, hz]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1
  exact propext Subtype.val_inj
theorem pieceToLaurent_surjective_regular (s : Finset J) (d : ℤ) (p : Laurent J R d)
    (hp : RegularOn (s : Set J) p) :
    ∃ z : Piece (R := R) s d, pieceToLaurent s d z = p := by
  classical
  have hs : ∀ a ∈ p.support, ∃ z : Piece (R := R) s d,
      pieceToLaurent s d z = Finsupp.single a (p a) := by
    intro a ha
    apply single_in_piece_range
    intro j hj
    by_contra hn
    exact hj (hp a (Finsupp.mem_support_iff.mp ha) j (lt_of_not_ge hn))
  choose z hz using hs
  refine ⟨∑ a ∈ p.support, if h : a ∈ p.support then z a h else 0, ?_⟩
  rw [map_sum]
  calc
    _ = ∑ a ∈ p.support, Finsupp.single a (p a) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [dif_pos ha, hz]
    _ = p := p.sum_single
omit [Fintype J] in
theorem moduleToGroupAlgebra_smul (s : Finset J) (p : MvPolynomial J R)
    (z : LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R)) :
    moduleToGroupAlgebra s (p • z) = polynomialToGroupAlgebra p * moduleToGroupAlgebra s z := by
  change ringLocalizationMap s (moduleRingEquiv s (p • z)) =
    polynomialToGroupAlgebra p * ringLocalizationMap s (moduleRingEquiv s z)
  rw [map_smul, Algebra.smul_def, map_mul, ringLocalizationMap_base]
omit [Fintype J] in
theorem moduleToGroupAlgebra_restriction (s t : Finset J)
    (hst : product (R := R) s ∣ product t)
    (z : LocalizedModule (Submonoid.powers (product (R := R) s)) (MvPolynomial J R)) :
    moduleToGroupAlgebra t (restriction (product s) (product t) hst z) =
      moduleToGroupAlgebra s z := by
  induction z using LocalizedModule.induction_on with
  | _ p den =>
    obtain ⟨n, hn⟩ := den.property
    have hden : den = powerDenominator (product (R := R) s) n := Subtype.ext hn.symm
    subst den
    change moduleToGroupAlgebra t (restriction (product s) (product t) hst
      (fraction (product s) p n)) = moduleToGroupAlgebra s (fraction (product s) p n)
    apply ((product_isUnit (R := R) s).pow n).mul_left_cancel
    rw [← map_pow, ← moduleToGroupAlgebra_smul, ← moduleToGroupAlgebra_smul,
      ← map_smul, power_smul_fraction, restriction_fraction_zero]
    simp only [moduleToGroupAlgebra_fraction, zero_smul, neg_zero]
theorem pieceToLaurent_restriction [DecidableEq J] {s t : Finset J} (hst : s ⊆ t)
    (d : ℤ) (z : Piece (R := R) s d) :
    pieceToLaurent t d (setRestriction grading grading MvPolynomial.X variable_mem hst d z) =
      pieceToLaurent s d z := by
  ext a
  change (moduleToGroupAlgebra t (restriction (product s) (product t)
    (coverProduct_dvd grading MvPolynomial.X variable_mem hst) z.val)).coeff a.val =
    (moduleToGroupAlgebra s z.val).coeff a.val
  exact congrArg (fun l : GroupAlgebra (J := J) (R := R) => l.coeff a.val)
    (moduleToGroupAlgebra_restriction s t
      (coverProduct_dvd grading MvPolynomial.X variable_mem hst) z.val)
end
end PiExponent.GradedPolynomialLaurent
end OAI
end

-- 785 · NatToIntGrading
section
namespace OAI
namespace PiExponent.NatToIntGrading
noncomputable section
open DirectSum
variable {M σM : Type*} [AddCommGroup M] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓜 : ℕ → σM) [DirectSum.Decomposition 𝓜]
public def piece : ℤ → AddSubgroup M
  | .ofNat n => AddSubgroup.ofClass (𝓜 n)
  | .negSucc _ => ⊥
public def component (m : M) : ∀ d, piece 𝓜 d
  | .ofNat n => ⟨DirectSum.decompose 𝓜 m n, (DirectSum.decompose 𝓜 m n).property⟩
  | .negSucc _ => 0
public def support (m : M) : Finset ℤ := by
  classical
  exact (DirectSum.decompose 𝓜 m).support.image (fun n : ℕ => (n : ℤ))
theorem component_eq_zero_of_not_mem (m : M) (d : ℤ) (hd : d ∉ support 𝓜 m) :
    component 𝓜 m d = 0 := by
  classical
  cases d with
  | ofNat n =>
      apply Subtype.ext
      have hn : n ∉ (DirectSum.decompose 𝓜 m).support := by
        intro hn
        exact hd (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
      change (DirectSum.decompose 𝓜 m n : M) = 0
      rw [DFinsupp.notMem_support_iff.mp hn]
      rfl
  | negSucc n => rfl
public def decompositionMap : M →+ ⨁ d, piece 𝓜 d where
  toFun m := DFinsupp.mk' (component 𝓜 m) (Trunc.mk
    ⟨(support 𝓜 m).val, fun d => by
      classical
      by_cases hd : d ∈ support 𝓜 m
      · exact Or.inl hd
      · exact Or.inr (component_eq_zero_of_not_mem 𝓜 m d hd)⟩)
  map_zero' := by
    apply DFinsupp.ext
    intro d
    apply Subtype.ext
    cases d with
    | ofNat n =>
        change (DirectSum.decompose 𝓜 (0 : M) n : M) = 0
        rw [DirectSum.decompose_zero]
        rfl
    | negSucc n => rfl
  map_add' m n := by
    apply DFinsupp.ext
    intro d
    apply Subtype.ext
    cases d with
    | ofNat k =>
        change (DirectSum.decompose 𝓜 (m + n) k : M) =
          (DirectSum.decompose 𝓜 m k : M) + (DirectSum.decompose 𝓜 n k : M)
        rw [DirectSum.decompose_add]
        rfl
    | negSucc k => exact (zero_add (0 : M)).symm
@[simp] theorem decompositionMap_nat (m : M) (n : ℕ) :
    (decompositionMap 𝓜 m (n : ℤ) : M) = (DirectSum.decompose 𝓜 m n : M) := rfl
theorem decompositionMap_injective : Function.Injective (decompositionMap 𝓜) := by
  intro m n h
  apply (DirectSum.decompose 𝓜).injective
  ext k
  exact congrArg (fun z : ⨁ d, piece 𝓜 d => (z (k : ℤ) : M)) h
theorem decompositionMap_homogeneous (d : ℤ) (m : piece 𝓜 d) :
    decompositionMap 𝓜 m.val = DirectSum.of (fun d => piece 𝓜 d) d m := by
  classical
  cases d with
  | negSucc n =>
      have hm : m = 0 := Subtype.ext m.property
      subst m
      simp
  | ofNat n =>
      apply DFinsupp.ext
      intro e
      apply Subtype.ext
      cases e with
      | negSucc k =>
          rw [DirectSum.of_eq_of_ne _ _ _ (show Int.negSucc k ≠ Int.ofNat n from by intro h; cases h)]
          rfl
      | ofNat k =>
          by_cases hnk : n = k
          · subst k
            rw [DirectSum.of_eq_same]
            exact DirectSum.decompose_of_mem_same 𝓜 m.property
          · rw [DirectSum.of_eq_of_ne _ _ _ (show Int.ofNat k ≠ Int.ofNat n from
              fun h => hnk (Int.ofNat.inj h).symm)]
            exact DirectSum.decompose_of_mem_ne 𝓜 m.property hnk
public instance decomposition : DirectSum.Decomposition (piece 𝓜) := by
  have hr : (decompositionMap 𝓜).comp (DirectSum.coeAddMonoidHom (piece 𝓜)) = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro d m
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.id_apply, decompositionMap_homogeneous]
  apply DirectSum.Decomposition.ofAddHom (piece 𝓜) (decompositionMap 𝓜) ?_ hr
  apply AddMonoidHom.ext
  intro m
  apply decompositionMap_injective 𝓜
  exact DFunLike.congr_fun hr (decompositionMap 𝓜 m)
@[simp] theorem decompose_nat (m : M) (n : ℕ) :
    (DirectSum.decompose (piece 𝓜) m (n : ℤ) : M) = (DirectSum.decompose 𝓜 m n : M) := rfl
@[simp] theorem decompose_negSucc (m : M) (n : ℕ) :
    (DirectSum.decompose (piece 𝓜) m (.negSucc n) : M) = 0 := rfl
section Scalars
variable {R σR : Type*} [Ring R] [Module R M] [SetLike σR R] [AddSubgroupClass σR R]
  (𝒜 : ℕ → σR) [SetLike.GradedSMul 𝒜 𝓜]
public instance gradedSMul : SetLike.GradedSMul (piece 𝒜) (piece 𝓜) where
  smul_mem := by
    intro i j a m ha hm
    cases i with
    | negSucc n =>
        have ha' : a = 0 := ha
        rw [ha', zero_smul]
        exact zero_mem _
    | ofNat n =>
        cases j with
        | negSucc k =>
            have hm' : m = 0 := hm
            rw [hm', smul_zero]
            exact zero_mem _
        | ofNat k =>
            change a • m ∈ 𝓜 (n + k)
            exact SetLike.GradedSMul.smul_mem (show a ∈ 𝒜 n from ha) (show m ∈ 𝓜 k from hm)
end Scalars
section Ring
variable {R σR : Type*} [Ring R] [SetLike σR R] [AddSubgroupClass σR R]
  (𝒜 : ℕ → σR) [SetLike.GradedMonoid 𝒜]
public instance gradedMonoid : SetLike.GradedMonoid (piece 𝒜) where
  one_mem := by
    change (1 : R) ∈ 𝒜 0
    exact SetLike.GradedOne.one_mem
  mul_mem := by
    intro i j a b ha hb
    cases i with
    | negSucc n =>
        have ha' : a = 0 := ha
        rw [ha', zero_mul]
        exact zero_mem _
    | ofNat n =>
        cases j with
        | negSucc k =>
            have hb' : b = 0 := hb
            rw [hb', mul_zero]
            exact zero_mem _
        | ofNat k =>
            change a * b ∈ 𝒜 (n + k)
            exact SetLike.mul_mem_graded (show a ∈ 𝒜 n from ha) (show b ∈ 𝒜 k from hb)
end Ring
end
end PiExponent.NatToIntGrading
end OAI
end

-- 786 · ReesGradedModule
section
namespace OAI
namespace PiExponent.ReesGradedModule
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesPolynomialPresentation PiExponent.GradedPolynomialLaurent
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [Fintype J] (I : Ideal R) (a : J → I)
public abbrev integerPiece : ℤ → AddSubgroup (reesAlgebra I) :=
  NatToIntGrading.piece (piece I)
public instance integerGradedRing : GradedRing (integerPiece I) where
  toGradedMonoid := NatToIntGrading.gradedMonoid (piece I)
  toDecomposition := NatToIntGrading.decomposition (piece I)
public def ordinaryPowerEquivIntegerPiece (n : ℕ) : ↥(I ^ n : Ideal R) ≃+ integerPiece I (n : ℤ) :=
  (ReesPushdown.ordinaryPowerEquivPiece I n).toAddEquiv
theorem polynomial_negative_eq_zero (n : ℕ) (p : MvPolynomial J R)
    (hp : p ∈ grading (J := J) (R := R) (.negSucc n)) : p = 0 := by
  apply MvPolynomial.IsWeightedHomogeneous.eq_zero_of_no_monomials hp
  intro b hb
  have hnonneg : 0 ≤ Finsupp.weight (1 : J → ℤ) b := by
    rw [Finsupp.weight_eq_sum]
    exact Finset.sum_nonneg fun j _ => by simp
  omega
theorem presentation_integer_mem {d : ℤ} {p : MvPolynomial J R}
    (hp : p ∈ grading (J := J) (R := R) d) :
    presentation I a p ∈ integerPiece I d := by
  cases d with
  | ofNat n =>
      change presentation I a p ∈ piece I n
      apply presentation_homogeneous_mem I a
      change p ∈ MvPolynomial.weightedHomogeneousSubmodule R (1 : J → ℤ) (n : ℤ) at hp
      rw [GradedH0.integer_grading_eq_homogeneous (R := R) (ι := J) n] at hp
      exact hp
  | negSucc n =>
      rw [polynomial_negative_eq_zero n p hp, map_zero]
      exact zero_mem _
public def gradedPresentation : grading (J := J) (R := R) →+*ᵍ integerPiece I where
  __ := (presentation I a).toRingHom
  map_mem := presentation_integer_mem I a
theorem presentation_degree_compatible (d : ℤ) (p : MvPolynomial J R) :
    presentation I a (DirectSum.decompose (grading (J := J) (R := R)) p d : MvPolynomial J R) =
      (DirectSum.decompose (integerPiece I) (presentation I a p) d : reesAlgebra I) :=
  (gradedPresentation I a).map_directSumDecompose
theorem gradedScalarAction :
    letI := presentationAlgebra I a
    SetLike.GradedSMul (grading (J := J) (R := R)) (integerPiece I) := by
  let := presentationAlgebra I a
  constructor
  intro i j p z hp hz
  change presentation I a p * z ∈ integerPiece I (i + j)
  exact SetLike.mul_mem_graded (presentation_integer_mem I a hp) hz
theorem finite_graded_module
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    Module.Finite (MvPolynomial J R) (reesAlgebra I) ∧
      SetLike.GradedSMul (grading (J := J) (R := R)) (integerPiece I) := by
  exact ⟨finite_presented_module I a ha, gradedScalarAction I a⟩
end
end PiExponent.ReesGradedModule
end OAI
end

-- 787 · LocalizedAlgebraEvaluation
section
namespace OAI
namespace PiExponent.LocalizedAlgebraEvaluation
noncomputable section
variable {P A B : Type*} [CommRing P] [CommRing A] [CommRing B] [Algebra P A]
variable (S : Submonoid P) (T : Submonoid B) (f : A →+* B)
  (hf : ∀ s : S, f (algebraMap P A s.val) ∈ T)
public def denominatorMap : S →* T where
  toFun s := ⟨f (algebraMap P A s.val), hf s⟩
  map_one' := Subtype.ext (by simp)
  map_mul' s t := Subtype.ext (by simp)
@[simp] theorem denominatorMap_val (s : S) :
    (denominatorMap S T f hf s).val = f (algebraMap P A s.val) := rfl
public def evaluation : LocalizedModule S A →+ Localization T where
  toFun z := z.liftOn
    (fun p => IsLocalization.mk' (Localization T) (f p.1) (denominatorMap S T f hf p.2))
    (by
      rintro ⟨m,s⟩ ⟨m',s'⟩ ⟨u, hu⟩
      apply (IsLocalization.eq (M := T) (S := Localization T)).mpr
      refine ⟨denominatorMap S T f hf u, ?_⟩
      change f (algebraMap P A u.val) * (f (algebraMap P A s'.val) * f m) =
        f (algebraMap P A u.val) * (f (algebraMap P A s.val) * f m')
      simpa only [Submonoid.smul_def, Algebra.smul_def, map_mul] using congrArg f hu)
  map_zero' := by
    rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.liftOn_mk,
      map_zero, IsLocalization.mk'_zero]
  map_add' z w := by
    induction z, w using LocalizedModule.induction_on₂ with
    | h m m' s s' =>
      simp only [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk,
        Submonoid.smul_def, Algebra.smul_def, map_add, map_mul]
      simpa only [denominatorMap_val, mul_comm] using
        (IsLocalization.mk'_add (M := T) (S := Localization T) (f m) (f m')
          (denominatorMap S T f hf s) (denominatorMap S T f hf s'))
@[simp] theorem evaluation_mk (m : A) (s : S) :
    evaluation S T f hf (LocalizedModule.mk m s) =
      IsLocalization.mk' (Localization T) (f m) (denominatorMap S T f hf s) :=
by
  simp only [evaluation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LocalizedModule.liftOn_mk]
theorem evaluation_smul (p : P) (z : LocalizedModule S A) :
    evaluation S T f hf (p • z) =
      algebraMap B (Localization T) (f (algebraMap P A p)) * evaluation S T f hf z := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.smul'_mk, evaluation_mk, evaluation_mk]
    simp only [Algebra.smul_def, map_mul]
    exact (IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _).symm
end
end PiExponent.LocalizedAlgebraEvaluation
end OAI
end

-- 788 · ReesLocalizedChart
section
namespace OAI
namespace PiExponent.ReesLocalizedChart
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [Fintype J]
variable (I : Ideal R) (a : J → I) (j : J)
public abbrev LocalizationModule :=
  letI := presentationAlgebra I a
  LocalizedModule (Submonoid.powers (MvPolynomial.X j : MvPolynomial J R)) (reesAlgebra I)
public def localizationEvaluation : LocalizationModule I a j →+ Localization.Away (a j).val := by
  letI := presentationAlgebra I a
  exact LocalizedAlgebraEvaluation.evaluation (Submonoid.powers (MvPolynomial.X j))
    (Submonoid.powers (a j).val) (evaluation I) (by
      rintro ⟨_, k, rfl⟩
      refine ⟨k, ?_⟩
      change (a j).val ^ k = evaluation I (presentation I a (MvPolynomial.X j ^ k))
      simp only [map_pow, presentation_X, evaluation_generator])
omit [Fintype J] in
theorem localizationEvaluation_fraction (m : reesAlgebra I) (k : ℕ) :
    letI := presentationAlgebra I a
    localizationEvaluation I a j (fraction (MvPolynomial.X j : MvPolynomial J R) m k) =
      IsLocalization.mk' (Localization.Away (a j).val) (evaluation I m)
        (powerDenominator (a j).val k) := by
  let := presentationAlgebra I a
  unfold localizationEvaluation fraction
  rw [LocalizedAlgebraEvaluation.evaluation_mk]
  congr 1
  apply Subtype.ext
  change evaluation I (presentation I a (MvPolynomial.X j ^ k)) = (a j).val ^ k
  simp only [map_pow, presentation_X, evaluation_generator]
public abbrev Piece (n : ℕ) :=
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  degreePiece (grading (J := J) (R := R)) (integerPiece I)
    (MvPolynomial.X j) 1 (variable_mem j) (n : ℤ)
public def pieceEvaluation (n : ℕ) : Piece I a j n →+ Localization.Away (a j).val := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact (localizationEvaluation I a j).comp (Piece I a j n).subtype
theorem pieceEvaluation_injective (n : ℕ) : Function.Injective (pieceEvaluation I a j n) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k) := by
    change m ∈ integerPiece I (↑(n + k))
    simpa only [Nat.cast_add, mul_one] using hm
  have heval : evaluation I m = (m : Polynomial R).coeff (n + k) := evaluation_piece I ⟨m, hm'⟩
  change localizationEvaluation I a j z.val = 0 at hz
  rw [hrep, localizationEvaluation_fraction] at hz
  obtain ⟨⟨b, hb⟩, hbm⟩ := (IsLocalization.mk'_eq_zero_iff
    (M := Submonoid.powers (a j).val) (S := Localization.Away (a j).val) _ _).mp hz
  obtain ⟨l, rfl⟩ := hb
  apply Subtype.ext
  change z.val = 0
  rw [hrep, fraction_eq_zero]
  refine ⟨l, ?_⟩
  change presentation I a (MvPolynomial.X j ^ l) * m = 0
  rw [map_pow, presentation_X]
  apply Subtype.ext
  change (generator I (a j) : Polynomial R) ^ l * (m : Polynomial R) = 0
  rw [(mem_piece I (n + k) m).mp hm', generator_val,
    Polynomial.monomial_pow, Polynomial.monomial_mul_monomial]
  rw [heval] at hbm
  simp only [hbm, map_zero]
theorem pieceEvaluation_mem_chartPower (n : ℕ) (z : Piece I a j n) :
    ∃ s : ↥((I ^ n).map (chartBase I (a j))),
      chartMap I (a j) s.val = pieceEvaluation I a j n z := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k) := by
    change m ∈ integerPiece I (↑(n + k))
    simpa only [Nat.cast_add, mul_one] using hm
  let q : chart I (a j) := HomogeneousLocalization.Away.mk (piece I)
    (generator_mem I (a j)) (n + k) m (by simpa using hm')
  have hmem : (chartBase I (a j) (a j).val) ^ n * q ∈
      (I ^ n).map (chartBase I (a j)) := by
    rw [ReesPushdown.chart_ordinaryPower_principal]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span (by simp))
  refine ⟨⟨(chartBase I (a j) (a j).val) ^ n * q, hmem⟩, ?_⟩
  change chartMap I (a j) ((chartBase I (a j) (a j).val) ^ n * q) =
    localizationEvaluation I a j z.val
  have hmap : chartMap I (a j) ((chartBase I (a j) (a j).val) ^ n) =
      algebraMap R (Localization.Away (a j).val) ((a j).val ^ n) := by
    calc
      _ = (chartMap I (a j) (chartBase I (a j) (a j).val)) ^ n :=
        (chartMap I (a j)).map_pow _ n
      _ = _ := by rw [chartMap_base, map_pow]
  rw [hrep, localizationEvaluation_fraction, map_mul, hmap]
  change (algebraMap R (Localization.Away (a j).val) ((a j).val ^ n)) *
    chartMap I (a j) (HomogeneousLocalization.Away.mk (piece I)
      (generator_mem I (a j)) (n + k) m _) = _
  rw [chartMap_mk, IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.mk'_eq_of_eq
  change (a j).val ^ (n + k) * evaluation I m =
    (a j).val ^ k * ((a j).val ^ n * evaluation I m)
  rw [pow_add]
  ring
theorem chartPower_mem_pieceEvaluation (n : ℕ)
    (s : ↥((I ^ n).map (chartBase I (a j)))) :
    ∃ z : Piece I a j n, pieceEvaluation I a j n z = chartMap I (a j) s.val := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨k, b, hb, hs⟩ := ReesPushdown.chart_ordinaryPower_fraction I (a j) n s.val s.property
  let m := ReesPushdown.ordinaryPowerEquivPiece I (n + k) ⟨b, hb⟩
  have hm : m.val ∈ integerPiece I ((n : ℤ) + (k : ℤ) * 1) := by
    have hm0 : m.val ∈ integerPiece I (↑(n + k)) := m.property
    simpa only [Nat.cast_add, mul_one] using hm0
  let z : Piece I a j n := ⟨fraction (MvPolynomial.X j : MvPolynomial J R) m.val k,
    k, m.val, hm, rfl⟩
  refine ⟨z, ?_⟩
  change localizationEvaluation I a j (fraction (MvPolynomial.X j : MvPolynomial J R) m.val k) = _
  rw [localizationEvaluation_fraction, hs]
  have heval : evaluation I m.val = b := by
    rw [evaluation_piece I m]
    exact ReesPushdown.ordinaryPowerEquivPiece_apply_coeff I (n + k) ⟨b, hb⟩
  rw [heval]
  rfl
public def chartPowerMap (n : ℕ) : Piece I a j n →+ ↥((I ^ n).map (chartBase I (a j))) where
  toFun z := (pieceEvaluation_mem_chartPower I a j n z).choose
  map_zero' := by
    apply Subtype.ext
    apply chartMap_injective I (a j)
    rw [(pieceEvaluation_mem_chartPower I a j n 0).choose_spec, map_zero]
    change 0 = chartMap I (a j) 0
    exact (map_zero _).symm
  map_add' z w := by
    apply Subtype.ext
    apply chartMap_injective I (a j)
    change chartMap I (a j) _ = chartMap I (a j) (_ + _)
    rw [(pieceEvaluation_mem_chartPower I a j n (z+w)).choose_spec, map_add, map_add,
      (pieceEvaluation_mem_chartPower I a j n z).choose_spec,
      (pieceEvaluation_mem_chartPower I a j n w).choose_spec]
theorem chartPowerMap_evaluation (n : ℕ) (z : Piece I a j n) :
    chartMap I (a j) (chartPowerMap I a j n z).val = pieceEvaluation I a j n z :=
  (pieceEvaluation_mem_chartPower I a j n z).choose_spec
public def chartPowerEquiv (n : ℕ) : Piece I a j n ≃+ ↥((I ^ n).map (chartBase I (a j))) :=
  AddEquiv.ofBijective (chartPowerMap I a j n) ⟨by
    intro z w hzw
    apply pieceEvaluation_injective I a j n
    rw [← chartPowerMap_evaluation, ← chartPowerMap_evaluation, hzw], by
    intro s
    obtain ⟨z, hz⟩ := chartPower_mem_pieceEvaluation I a j n s
    refine ⟨z, ?_⟩
    apply Subtype.ext
    apply chartMap_injective I (a j)
    rw [chartPowerMap_evaluation, hz]⟩
end
end PiExponent.ReesLocalizedChart
end OAI
end

-- 789 · ReesLocalizedIntersections
section
namespace OAI
namespace PiExponent.ReesLocalizedIntersections
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
public def coefficientProduct (s : Finset J) : R := ∏ j ∈ s, (a j).val
omit [Fintype J] [DecidableEq J] in
theorem evaluation_presentation_product (s : Finset J) :
    evaluation I (presentation I a (coverProduct MvPolynomial.X s)) = coefficientProduct I a s := by
  simp only [coverProduct, coefficientProduct, map_prod, presentation_X, evaluation_generator]
public abbrev LocalizationModule (s : Finset J) :=
  letI := presentationAlgebra I a
  LocalizedModule (Submonoid.powers (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s))
    (reesAlgebra I)
public def localizationEvaluation (s : Finset J) :
    LocalizationModule I a s →+ Localization.Away (coefficientProduct I a s) := by
  letI := presentationAlgebra I a
  exact LocalizedAlgebraEvaluation.evaluation (Submonoid.powers (coverProduct MvPolynomial.X s))
    (Submonoid.powers (coefficientProduct I a s)) (evaluation I) (by
      rintro ⟨_, k, rfl⟩
      refine ⟨k, ?_⟩
      change coefficientProduct I a s ^ k =
        evaluation I (presentation I a (coverProduct MvPolynomial.X s ^ k))
      rw [map_pow, map_pow, evaluation_presentation_product])
omit [Fintype J] [DecidableEq J] in
theorem localizationEvaluation_fraction (s : Finset J) (m : reesAlgebra I) (k : ℕ) :
    letI := presentationAlgebra I a
    localizationEvaluation I a s (fraction
      (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s) m k) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) (evaluation I m)
        (powerDenominator (coefficientProduct I a s) k) := by
  let := presentationAlgebra I a
  unfold localizationEvaluation fraction
  rw [LocalizedAlgebraEvaluation.evaluation_mk]
  congr 1
  apply Subtype.ext
  change evaluation I (presentation I a (coverProduct MvPolynomial.X s ^ k)) =
    coefficientProduct I a s ^ k
  rw [map_pow, map_pow, evaluation_presentation_product]
omit [Fintype J] [DecidableEq J] in
theorem localizationEvaluation_smul (s : Finset J) (p : MvPolynomial J R)
    (z : LocalizationModule I a s) :
    letI := presentationAlgebra I a
    localizationEvaluation I a s (p • z) =
      algebraMap R (Localization.Away (coefficientProduct I a s))
        (evaluation I (presentation I a p)) * localizationEvaluation I a s z := by
  let := presentationAlgebra I a
  exact LocalizedAlgebraEvaluation.evaluation_smul _ _ _ _ p z
public def coefficientRestriction {s t : Finset J} (hst : s ⊆ t) :
    Localization.Away (coefficientProduct I a s) →+*
      Localization.Away (coefficientProduct I a t) :=
  IsLocalization.Away.lift (coefficientProduct I a s)
    (IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a t) (by
      exact Finset.prod_dvd_prod_of_subset s t _ hst))
omit [Fintype J] [DecidableEq J] in
@[simp] theorem coefficientRestriction_algebraMap {s t : Finset J} (hst : s ⊆ t) (r : R) :
    coefficientRestriction I a hst (algebraMap R (Localization.Away (coefficientProduct I a s)) r) =
      algebraMap R (Localization.Away (coefficientProduct I a t)) r :=
  IsLocalization.Away.lift_eq _ _ _
omit [Fintype J] in
theorem localizationEvaluation_restriction {s t : Finset J} (hst : s ⊆ t)
    (z : LocalizationModule I a s) :
    letI := presentationAlgebra I a
    localizationEvaluation I a t
      (restriction (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s)
        (coverProduct MvPolynomial.X t)
        (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) z) =
      coefficientRestriction I a hst (localizationEvaluation I a s z) := by
  let := presentationAlgebra I a
  induction z using LocalizedModule.induction_on with
  | h m den =>
    obtain ⟨k, hk⟩ := den.property
    have hd : den = powerDenominator (coverProduct MvPolynomial.X s) k := Subtype.ext hk.symm
    subst den
    change localizationEvaluation I a t (restriction _ _ _ (fraction _ m k)) =
      coefficientRestriction I a hst (localizationEvaluation I a s (fraction _ m k))
    have hu : IsUnit (algebraMap R (Localization.Away (coefficientProduct I a t))
        (coefficientProduct I a s)) :=
      IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a t) (by
        exact Finset.prod_dvd_prod_of_subset s t _ hst)
    apply (hu.pow k).mul_right_injective
    calc
      _ = localizationEvaluation I a t
          (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s ^ k •
            restriction _ _ _ (fraction _ m k)) := by
        rw [localizationEvaluation_smul, map_pow, map_pow,
          evaluation_presentation_product, map_pow]
      _ = localizationEvaluation I a t (fraction (coverProduct MvPolynomial.X t) m 0) := by
        rw [← map_smul, power_smul_fraction, restriction_fraction_zero]
      _ = algebraMap R (Localization.Away (coefficientProduct I a t)) (evaluation I m) := by
        rw [localizationEvaluation_fraction, powerDenominator_zero, IsLocalization.mk'_one]
      _ = _ := by
        have hspec := congrArg (coefficientRestriction I a hst)
          (IsLocalization.mk'_spec' (Localization.Away (coefficientProduct I a s))
            (evaluation I m) (powerDenominator (coefficientProduct I a s) k))
        rw [localizationEvaluation_fraction]
        simpa only [map_mul, coefficientRestriction_algebraMap, powerDenominator_val, map_pow]
          using hspec.symm
public abbrev Piece (s : Finset J) (n : ℕ) :=
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  IntersectionPiece (grading (J := J) (R := R)) (integerPiece I)
    MvPolynomial.X variable_mem s n
public def pieceEvaluation (s : Finset J) (n : ℕ) :
    Piece I a s n →+ Localization.Away (coefficientProduct I a s) := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact (localizationEvaluation I a s).comp (Piece I a s n).subtype
theorem pieceEvaluation_restriction {s t : Finset J} (hst : s ⊆ t) (n : ℕ)
    (z : Piece I a s n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    pieceEvaluation I a t n (setRestriction (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem hst n z) =
      coefficientRestriction I a hst (pieceEvaluation I a s n z) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  exact localizationEvaluation_restriction I a hst z.val
theorem pieceEvaluation_injective (s : Finset J) (n : ℕ) :
    Function.Injective (pieceEvaluation I a s n) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k * s.card) := by
    change m ∈ integerPiece I (↑(n + k * s.card))
    simpa only [Nat.cast_add, Nat.cast_mul] using hm
  have hp : presentation I a (coverProduct MvPolynomial.X s) ∈ piece I s.card :=
    presentation_integer_mem I a
      (coverProduct_mem (grading (J := J) (R := R)) MvPolynomial.X variable_mem s)
  have heval : evaluation I m = (m : Polynomial R).coeff (n + k * s.card) :=
    evaluation_piece I ⟨m, hm'⟩
  have hep : evaluation I (presentation I a (coverProduct MvPolynomial.X s)) =
      (presentation I a (coverProduct MvPolynomial.X s) : Polynomial R).coeff s.card :=
    evaluation_piece I ⟨_, hp⟩
  change localizationEvaluation I a s z.val = 0 at hz
  rw [hrep, localizationEvaluation_fraction] at hz
  obtain ⟨⟨b, hb⟩, hbm⟩ := (IsLocalization.mk'_eq_zero_iff
    (M := Submonoid.powers (coefficientProduct I a s))
    (S := Localization.Away (coefficientProduct I a s)) _ _).mp hz
  obtain ⟨l, rfl⟩ := hb
  apply Subtype.ext
  change z.val = 0
  rw [hrep, fraction_eq_zero]
  refine ⟨l, ?_⟩
  change presentation I a (coverProduct MvPolynomial.X s ^ l) * m = 0
  rw [map_pow]
  apply Subtype.ext
  change (presentation I a (coverProduct MvPolynomial.X s) : Polynomial R) ^ l *
    (m : Polynomial R) = 0
  rw [(mem_piece I s.card _).mp hp, (mem_piece I (n + k * s.card) m).mp hm',
    Polynomial.monomial_pow, Polynomial.monomial_mul_monomial]
  rw [← hep, evaluation_presentation_product]
  rw [heval] at hbm
  simp only [hbm, map_zero]
end
end PiExponent.ReesLocalizedIntersections
end OAI
end

-- 790 · ReesProductChart
section
namespace OAI
namespace PiExponent.ReesProductChart
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
public def productGenerator (s : Finset J) : reesAlgebra I :=
  presentation I a (coverProduct MvPolynomial.X s)
theorem productGenerator_mem (s : Finset J) : productGenerator I a s ∈ piece I s.card :=
  presentation_integer_mem I a
    (coverProduct_mem (grading (J := J) (R := R)) MvPolynomial.X variable_mem s)
omit [Fintype J] [DecidableEq J] in
theorem evaluation_productGenerator (s : Finset J) :
    evaluation I (productGenerator I a s) = coefficientProduct I a s :=
  evaluation_presentation_product I a s
omit [Fintype J] [DecidableEq J] in
theorem productGenerator_eq_prod (s : Finset J) :
    productGenerator I a s = ∏ j ∈ s, generator I (a j) := by
  simp only [productGenerator, coverProduct, map_prod, presentation_X]
public abbrev Chart (s : Finset J) := HomogeneousLocalization.Away (piece I) (productGenerator I a s)
public def chartMap (s : Finset J) : Chart I a s →+* Localization.Away (coefficientProduct I a s) :=
  (IsLocalization.map (M := Submonoid.powers (productGenerator I a s))
    (S := Localization.Away (productGenerator I a s))
    (T := Submonoid.powers (coefficientProduct I a s))
    (Localization.Away (coefficientProduct I a s)) (evaluation I)
    (by rintro _ ⟨k, rfl⟩; exact ⟨k, by simp only [map_pow, evaluation_productGenerator]⟩)).comp
      (algebraMap (Chart I a s) (Localization.Away (productGenerator I a s)))
theorem chartMap_mk (s : Finset J) (k : ℕ) (m : reesAlgebra I)
    (hm : m ∈ piece I (k • s.card)) :
    chartMap I a s (HomogeneousLocalization.Away.mk (piece I)
      (productGenerator_mem I a s) k m hm) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) (evaluation I m)
        (powerDenominator (coefficientProduct I a s) k) := by
  simp only [chartMap, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simp only [map_pow, evaluation_productGenerator, powerDenominator_val]
theorem chartMap_injective (s : Finset J) : Function.Injective (chartMap I a s) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply bot_unique
  intro z hz
  change z = 0
  obtain ⟨k, m, hm, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (productGenerator_mem I a s) z
  have hzero := RingHom.mem_ker.mp hz
  rw [chartMap_mk] at hzero
  obtain ⟨⟨b, hb⟩, hbm⟩ := (IsLocalization.mk'_eq_zero_iff
    (M := Submonoid.powers (coefficientProduct I a s))
    (S := Localization.Away (coefficientProduct I a s)) _ _).mp hzero
  obtain ⟨l, rfl⟩ := hb
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨productGenerator I a s ^ l, ⟨l, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  have he : evaluation I m = (m : Polynomial R).coeff (k • s.card) := evaluation_piece I ⟨m, hm⟩
  have hep : evaluation I (productGenerator I a s) =
      (productGenerator I a s : Polynomial R).coeff s.card :=
    evaluation_piece I ⟨_, productGenerator_mem I a s⟩
  change (productGenerator I a s : Polynomial R) ^ l * (m : Polynomial R) = 0
  rw [(mem_piece I (k • s.card) m).mp hm,
    (mem_piece I s.card _).mp (productGenerator_mem I a s),
    Polynomial.monomial_pow, Polynomial.monomial_mul_monomial,
    ← hep, evaluation_productGenerator]
  rw [he] at hbm
  simp only [hbm, map_zero]
public def chartBase (s : Finset J) : R →+* Chart I a s :=
  (HomogeneousLocalization.fromZeroRingHom (piece I)
    (Submonoid.powers (productGenerator I a s))).comp (zeroEquiv I).toRingHom
theorem chartMap_base (s : Finset J) (r : R) :
    chartMap I a s (chartBase I a s r) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) r := by
  have h0 : algebraMap R (reesAlgebra I) r ∈ piece I (0 • s.card) := by
    simp [mem_piece]
  refine (chartMap_mk I a s 0 (algebraMap R (reesAlgebra I) r) h0).trans ?_
  have he : evaluation I (algebraMap R (reesAlgebra I) r) = r := by simp [evaluation]
  rw [he, powerDenominator_zero, IsLocalization.mk'_one]
variable {s : Finset J} {j : J} (hj : j ∈ s)
include hj
omit [Fintype J] in
theorem coefficientProduct_eq_pivot :
    coefficientProduct I a s = (a j).val * coefficientProduct I a (s.erase j) := by
  exact (Finset.mul_prod_erase s (fun i => (a i).val) hj).symm
public def ratio (b : I) : Chart I a s :=
  HomogeneousLocalization.Away.mk (piece I) (productGenerator_mem I a s) 1
    (generator I b * productGenerator I a (s.erase j)) (by
      have h := SetLike.mul_mem_graded (generator_mem I b)
        (productGenerator_mem I a (s.erase j))
      simpa only [one_nsmul, Nat.add_comm 1, Finset.card_erase_add_one hj] using h)
theorem chartMap_ratio (b : I) :
    chartMap I a s (ratio I a hj b) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s))
        (b.val * coefficientProduct I a (s.erase j))
        (powerDenominator (coefficientProduct I a s) 1) := by
  rw [ratio, chartMap_mk, map_mul, evaluation_generator, evaluation_productGenerator]
theorem base_mul_ratio (b : I) :
    chartBase I a s (a j).val * ratio I a hj b = chartBase I a s b.val := by
  apply chartMap_injective I a s
  rw [map_mul, chartMap_base, chartMap_ratio, chartMap_base,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.mk'_eq_iff_eq_mul.mpr
  rw [← map_mul]
  congr 1
  change (a j).val * (b.val * coefficientProduct I a (s.erase j)) =
    b.val * coefficientProduct I a s ^ 1
  rw [pow_one, coefficientProduct_eq_pivot I a hj]
  ring
theorem map_ideal_principal :
    I.map (chartBase I a s) = Ideal.span {chartBase I a s (a j).val} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change chartBase I a s b ∈ Ideal.span {chartBase I a s (a j).val}
    rw [Ideal.mem_span_singleton]
    exact ⟨ratio I a hj ⟨b, hb⟩, (base_mul_ratio I a hj ⟨b, hb⟩).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (a j).property
theorem chart_ordinaryPower_principal (n : ℕ) :
    (I ^ n).map (chartBase I a s) = Ideal.span {(chartBase I a s (a j).val) ^ n} := by
  rw [Ideal.map_pow, map_ideal_principal I a hj, Ideal.span_singleton_pow]
theorem chart_generator_regular : IsRegular (chartBase I a s (a j).val) := by
  have hu : IsUnit (chartMap I a s (chartBase I a s (a j).val)) := by
    rw [chartMap_base]
    exact IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a s)
      ⟨coefficientProduct I a (s.erase j), coefficientProduct_eq_pivot I a hj⟩
  constructor
  · intro x y h
    apply chartMap_injective I a s
    apply hu.isRegular.left
    simpa only [map_mul] using congrArg (chartMap I a s) h
  · intro x y h
    apply chartMap_injective I a s
    apply hu.isRegular.right
    simpa only [map_mul] using congrArg (chartMap I a s) h
end
end PiExponent.ReesProductChart
end OAI
end

-- 791 · ReesProductSchemeChart
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.ReesProductPowerSections
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesProductChart
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) {s : Finset J} (hs : s.Nonempty)
theorem exists_chartMorphism :
    ∃ j : Spec (CommRingCat.of (Chart I a s)) ⟶ affineBlowup I,
      j = Proj.awayι (piece I) (productGenerator I a s) (productGenerator_mem I a s)
        (Finset.card_pos.mpr hs) :=
  ⟨_, rfl⟩
public def chartMorphism : Spec (CommRingCat.of (Chart I a s)) ⟶ affineBlowup I :=
  (exists_chartMorphism I a hs).choose
theorem chartMorphism_eq :
    chartMorphism I a hs =
      Proj.awayι (piece I) (productGenerator I a s) (productGenerator_mem I a s)
        (Finset.card_pos.mpr hs) :=
  (exists_chartMorphism I a hs).choose_spec
public instance chartMorphism_open : IsOpenImmersion (chartMorphism I a hs) := by
  rw [chartMorphism_eq]
  exact inferInstanceAs (IsOpenImmersion
    (Proj.awayι (m := s.card) (piece I) (productGenerator I a s)
      (productGenerator_mem I a s) (Finset.card_pos.mpr hs)))
theorem chartMorphism_projection :
    (chartMorphism I a hs ≫ projection I) =
      Spec.map (CommRingCat.ofHom (ReesProductChart.chartBase I a s)) := by
  rw [chartMorphism_eq]
  change (Proj.awayι (piece I) (productGenerator I a s) _ _ ≫
    (Proj.toSpecZero (piece I) ≫ Spec.map (zeroIso I).hom)) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl
private local instance (q : I) : IsOpenImmersion ((chartCover I).f q) :=
  (chartCover I).map_prop q
theorem chartMorphism_opensRange :
    (chartMorphism I a hs).opensRange =
      s.inf (fun j => ((chartCover I).f (a j)).opensRange) := by
  have he : (chartMorphism I a hs).opensRange =
      (Proj.awayι (piece I) (productGenerator I a s) (productGenerator_mem I a s)
        (Finset.card_pos.mpr hs)).opensRange := by
    apply SetLike.coe_injective
    simp only [Scheme.Hom.coe_opensRange]
    rw [chartMorphism_eq]
    rfl
  rw [he]
  change (Proj.awayι (piece I) (productGenerator I a s) _ _).opensRange = _
  rw [Proj.opensRange_awayι, productGenerator_eq_prod]
  have h : ∀ t : Finset J,
      Proj.basicOpen (piece I) (∏ j ∈ t, generator I (a j)) =
      t.inf (fun j => Proj.basicOpen (piece I) (generator I (a j))) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih => rw [Finset.prod_insert hj, Proj.basicOpen_mul, ih, Finset.inf_insert]
  rw [h]
  congr 1
  funext j
  exact (Proj.opensRange_awayι (piece I) (generator I (a j))
    (generator_mem I (a j)) (by decide)).symm
public def chartOpen : (affineBlowup I).affineOpens :=
  ⟨(chartMorphism I a hs).opensRange, isAffineOpen_opensRange _⟩
variable {p : J} (hp : p ∈ s)
public def chartEquation : Γ(Spec (CommRingCat.of (Chart I a s)), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Chart I a s))).inv
    (ReesProductChart.chartBase I a s (a p).val)
include hp in
theorem exceptional_chart :
    ((exceptionalIdeal I).comap (chartMorphism I a hs)).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {chartEquation I a (s := s) (p := p)} := by
  rw [exceptionalIdeal, ← Scheme.IdealSheafData.comap_comp, chartMorphism_projection,
    PiExponentSeshadri.IdealPullback.specIdeal_comap,
    PiExponentSeshadri.IdealPullback.specIdeal_top,
    ReesProductChart.map_ideal_principal I a hp, Ideal.map_span, Set.image_singleton]
  rfl
include hp in
theorem chartEquation_regular : IsLeftRegular (chartEquation I a (s := s) (p := p)) := by
  exact PiExponentSeshadri.IdealModule.regular_map_flat _
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (Chart I a s))).inv))
    (ReesProductChart.chart_generator_regular I a hp).left
end PiExponent.ReesProductPowerSections
end
end OAI
end

-- 792 · ReesProductFrames
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.ReesProductPowerSections
open PiExponentSeshadri.ReesGrading PiExponent.ReesProductChart
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) {s : Finset J} (hs : s.Nonempty)
variable {p : J} (hp : p ∈ s)
include hp in
theorem chartFrame_nonempty :
    Nonempty ((exceptionalLineBundle I).sheaf.restrict (chartOpen I a hs).1.ι ≅
      O (chartOpen I a hs).1.toScheme) := by
  rw [exceptionalLineBundle_sheaf_eq]
  exact ⟨ExceptionalAffineChart.idealChartFrame (Y := affineBlowup I) (chartMorphism I a hs) (exceptionalIdeal I)
    (chartEquation I a (s := s) (p := p))
    (exceptional_chart I a hs hp) (chartEquation_regular I a hp)⟩
public def chartFrame :
    (exceptionalLineBundle I).sheaf.restrict (chartOpen I a hs).1.ι ≅
      O (chartOpen I a hs).1.toScheme :=
  (chartFrame_nonempty I a hs hp).some
end PiExponent.ReesProductPowerSections
end
end OAI
end

-- 793 · ReesFixedChart
section
namespace OAI
namespace PiExponent.ReesFrozenChart
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.ReesGrading PiExponent.ReesProductChart
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) (s : Finset J)
omit [Fintype J] [DecidableEq J] in
theorem exists_coordinateRing : ∃ C : CommRingCat, C = CommRingCat.of (Chart I a s) := ⟨_,rfl⟩
public def coordinateRing : CommRingCat := (exists_coordinateRing I a s).choose
omit [Fintype J] [DecidableEq J] in
theorem coordinateRing_eq : coordinateRing I a s = CommRingCat.of (Chart I a s) :=
  (exists_coordinateRing I a s).choose_spec
public def coordinateEquiv : coordinateRing I a s ≃+* Chart I a s :=
  (eqToIso (coordinateRing_eq I a s)).commRingCatIsoToRingEquiv
private abbrev coordinateInv : CommRingCat.of (Chart I a s) ⟶ coordinateRing I a s :=
  CommRingCat.ofHom (coordinateEquiv I a s).symm.toRingHom
public def base : R →+* coordinateRing I a s :=
  (coordinateInv I a s).hom.comp (ReesProductChart.chartBase I a s)
public instance coordinateInv_isIso :
    IsIso (CommRingCat.ofHom (coordinateEquiv I a s).symm.toRingHom :
    CommRingCat.of (Chart I a s) ⟶ coordinateRing I a s) := by
  change IsIso (eqToIso (coordinateRing_eq I a s)).inv
  infer_instance
private local instance coordinateSpec_isIso :
    IsIso (Spec.map (coordinateInv I a s)) :=
  inferInstanceAs (IsIso
    (Scheme.Spec.mapIso (eqToIso (coordinateRing_eq I a s)).symm.op).hom)
variable {s} (hs : s.Nonempty)
public def chart : Spec (coordinateRing I a s) ⟶ affineBlowup I :=
  Spec.map (coordinateInv I a s) ≫
    ReesProductPowerSections.chartMorphism I a hs
public instance : IsOpenImmersion (chart I a hs) := by
  exact IsOpenImmersion.comp _ _
theorem chart_projection :
    (chart I a hs ≫ projection I) = Spec.map (CommRingCat.ofHom (base I a s)) := by
  rw [chart, Category.assoc, ReesProductPowerSections.chartMorphism_projection]
  exact (Spec.map_comp
    (show CommRingCat.of R ⟶ CommRingCat.of (Chart I a s) from
      CommRingCat.ofHom (ReesProductChart.chartBase I a s))
    (coordinateInv I a s)).symm
theorem chart_opensRange :
    (chart I a hs).opensRange = (ReesProductPowerSections.chartMorphism I a hs).opensRange :=
  Scheme.Hom.opensRange_comp_of_isIso _ _
public def chartOpen : (affineBlowup I).affineOpens :=
  ⟨(chart I a hs).opensRange, isAffineOpen_opensRange _⟩
theorem chartOpen_eq :
    (chartOpen I a hs).1 = (ReesProductPowerSections.chartOpen I a hs).1 :=
  chart_opensRange I a hs
end
end PiExponent.ReesFrozenChart
end OAI
end

-- 794 · ReesFixedFrames
section
namespace OAI
namespace PiExponent.ReesFrozenChart
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.ReesGrading PiExponent.ReesProductChart
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) {s : Finset J} (hs : s.Nonempty)
theorem frame_nonempty_congr {X : Scheme} (M : X.Modules) {U V : X.Opens}
    (h : U = V)
    (he : Nonempty (M.restrict U.ι ≅ PiExponentSeshadri.Frames.O U.toScheme)) :
    Nonempty (M.restrict V.ι ≅ PiExponentSeshadri.Frames.O V.toScheme) := by
  subst V
  exact he
theorem chartFrame_nonempty {p : J} (hp : p ∈ s) :
    Nonempty ((exceptionalLineBundle I).sheaf.restrict (chartOpen I a hs).1.ι ≅
      PiExponentSeshadri.Frames.O (chartOpen I a hs).1.toScheme) :=
  frame_nonempty_congr (exceptionalLineBundle I).sheaf (chartOpen_eq I a hs).symm
    (ReesProductPowerSections.chartFrame_nonempty I a hs hp)
public def chartFrame {p : J} (hp : p ∈ s) :
    (exceptionalLineBundle I).sheaf.restrict (chartOpen I a hs).1.ι ≅
      PiExponentSeshadri.Frames.O (chartOpen I a hs).1.toScheme :=
  (chartFrame_nonempty I a hs hp).some
end
end PiExponent.ReesFrozenChart
end OAI
end

-- 795 · ReesProductPower
section
namespace OAI
namespace PiExponent.ReesProductPower
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections PiExponent.ReesProductChart
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) {s : Finset J} {j : J} (hj : j ∈ s)
include hj
theorem pieceEvaluation_mem_chartPower (n : ℕ) (z : Piece I a s n) :
    ∃ q : ↥((I ^ n).map (ReesProductChart.chartBase I a s)),
      ReesProductChart.chartMap I a s q.val = pieceEvaluation I a s n z := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨k, m, hm, hrep⟩ := z.property
  have hm' : m ∈ piece I (n + k * s.card) := by
    change m ∈ integerPiece I (↑(n + k * s.card))
    simpa only [Nat.cast_add, Nat.cast_mul] using hm
  have hc : s.card = (s.erase j).card + 1 := (Finset.card_erase_add_one hj).symm
  have hdeg : (n + k * s.card) + n • (s.erase j).card = (n + k) • s.card := by
    rw [hc]
    simp only [nsmul_eq_mul, Nat.cast_id]
    ring
  have hnum : m * productGenerator I a (s.erase j) ^ n ∈ piece I ((n + k) • s.card) := by
    have h := SetLike.mul_mem_graded hm'
      (SetLike.pow_mem_graded n (productGenerator_mem I a (s.erase j)))
    simpa only [hdeg] using h
  let q : Chart I a s := HomogeneousLocalization.Away.mk (piece I)
    (productGenerator_mem I a s) (n + k) (m * productGenerator I a (s.erase j) ^ n) hnum
  have hmem : (ReesProductChart.chartBase I a s (a j).val) ^ n * q ∈
      (I ^ n).map (ReesProductChart.chartBase I a s) := by
    rw [chart_ordinaryPower_principal I a hj]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span (by simp))
  refine ⟨⟨(ReesProductChart.chartBase I a s (a j).val) ^ n * q, hmem⟩, ?_⟩
  change ReesProductChart.chartMap I a s
    ((ReesProductChart.chartBase I a s (a j).val) ^ n * q) =
      localizationEvaluation I a s z.val
  have hmap : ReesProductChart.chartMap I a s
      ((ReesProductChart.chartBase I a s (a j).val) ^ n) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) ((a j).val ^ n) := by
    calc
      _ = (ReesProductChart.chartMap I a s
        (ReesProductChart.chartBase I a s (a j).val)) ^ n :=
          (ReesProductChart.chartMap I a s).map_pow _ n
      _ = _ := by rw [ReesProductChart.chartMap_base, map_pow]
  rw [hrep, localizationEvaluation_fraction, map_mul, hmap]
  change algebraMap R (Localization.Away (coefficientProduct I a s)) ((a j).val ^ n) *
    ReesProductChart.chartMap I a s (HomogeneousLocalization.Away.mk (piece I)
      (productGenerator_mem I a s) (n + k) (m * productGenerator I a (s.erase j) ^ n) hnum) = _
  rw [ReesProductChart.chartMap_mk, map_mul, (evaluation I).map_pow, evaluation_productGenerator,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.mk'_eq_of_eq
  change coefficientProduct I a s ^ (n + k) * evaluation I m =
    coefficientProduct I a s ^ k * ((a j).val ^ n *
      (evaluation I m * coefficientProduct I a (s.erase j) ^ n))
  rw [pow_add, coefficientProduct_eq_pivot I a hj, mul_pow]
  ring
theorem chartPower_mem_pieceEvaluation (n : ℕ)
    (q : ↥((I ^ n).map (ReesProductChart.chartBase I a s))) :
    ∃ z : Piece I a s n,
      pieceEvaluation I a s n z = ReesProductChart.chartMap I a s q.val := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  have hq : q.val ∈ Ideal.span {(ReesProductChart.chartBase I a s (a j).val) ^ n} :=
    (congrArg (fun K : Ideal (Chart I a s) => q.val ∈ K)
      (chart_ordinaryPower_principal I a hj n)).mp q.property
  rw [Ideal.mem_span_singleton] at hq
  obtain ⟨r, hr⟩ := hq
  obtain ⟨k, p, hp, hrep⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (productGenerator_mem I a s) r
  let m : reesAlgebra I := generator I (a j) ^ n * p
  have hm' : m ∈ piece I (n + k * s.card) := by
    have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded n (generator_mem I (a j))) hp
    simpa only [nsmul_eq_mul, mul_one, Nat.cast_id, m] using h
  have hm : m ∈ integerPiece I ((n : ℤ) + (k : ℤ) * (s.card : ℤ)) := by
    have h : m ∈ integerPiece I (↑(n + k * s.card)) := hm'
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  let z : Piece I a s n := ⟨fraction
    (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s) m k,
      k, m, hm, rfl⟩
  refine ⟨z, ?_⟩
  change localizationEvaluation I a s (fraction
    (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s) m k) = _
  have hmap : ReesProductChart.chartMap I a s
      ((ReesProductChart.chartBase I a s (a j).val) ^ n) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) ((a j).val ^ n) := by
    calc
      _ = (ReesProductChart.chartMap I a s
        (ReesProductChart.chartBase I a s (a j).val)) ^ n :=
          (ReesProductChart.chartMap I a s).map_pow _ n
      _ = _ := by rw [ReesProductChart.chartMap_base, map_pow]
  rw [localizationEvaluation_fraction, hr, (ReesProductChart.chartMap I a s).map_mul,
    hmap, ← hrep, ReesProductChart.chartMap_mk,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  congr 1
  change evaluation I (generator I (a j) ^ n * p) = (a j).val ^ n * evaluation I p
  rw [map_mul, map_pow, evaluation_generator]
public def chartPowerMap (n : ℕ) : Piece I a s n →+
    ↥((I ^ n).map (ReesProductChart.chartBase I a s)) where
  toFun z := (pieceEvaluation_mem_chartPower I a hj n z).choose
  map_zero' := by
    apply Subtype.ext
    apply ReesProductChart.chartMap_injective I a s
    rw [(pieceEvaluation_mem_chartPower I a hj n 0).choose_spec, map_zero]
    change 0 = ReesProductChart.chartMap I a s 0
    exact (map_zero _).symm
  map_add' z w := by
    apply Subtype.ext
    apply ReesProductChart.chartMap_injective I a s
    change ReesProductChart.chartMap I a s _ = ReesProductChart.chartMap I a s (_ + _)
    rw [(pieceEvaluation_mem_chartPower I a hj n (z+w)).choose_spec, map_add, map_add,
      (pieceEvaluation_mem_chartPower I a hj n z).choose_spec,
      (pieceEvaluation_mem_chartPower I a hj n w).choose_spec]
theorem chartPowerMap_evaluation (n : ℕ) (z : Piece I a s n) :
    ReesProductChart.chartMap I a s (chartPowerMap I a hj n z).val = pieceEvaluation I a s n z :=
  (pieceEvaluation_mem_chartPower I a hj n z).choose_spec
public def chartPowerEquiv (n : ℕ) : Piece I a s n ≃+
    ↥((I ^ n).map (ReesProductChart.chartBase I a s)) :=
  AddEquiv.ofBijective (chartPowerMap I a hj n) ⟨by
    intro z w hzw
    apply pieceEvaluation_injective I a s n
    rw [← chartPowerMap_evaluation I a hj n z, ← chartPowerMap_evaluation I a hj n w, hzw], by
    intro q
    obtain ⟨z, hz⟩ := chartPower_mem_pieceEvaluation I a hj n q
    refine ⟨z, ?_⟩
    apply Subtype.ext
    apply ReesProductChart.chartMap_injective I a s
    rw [chartPowerMap_evaluation I a hj n z, hz]⟩
end
end PiExponent.ReesProductPower
end OAI
end

-- 796 · ReesFixedPower
section
namespace OAI
namespace PiExponent.ReesFrozenPower
noncomputable section
open PiExponent.ReesFrozenChart
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I) (s : Finset J)
omit [Fintype J] [DecidableEq J] in
theorem map_power_eq (n : ℕ) :
    ((I^n).map (base I a s)).map (coordinateEquiv I a s).toRingHom =
      (I^n).map (ReesProductChart.chartBase I a s) := by
  rw [Ideal.map_map]
  have he : (coordinateEquiv I a s).toRingHom.comp (base I a s) =
      ReesProductChart.chartBase I a s := by
    apply RingHom.ext
    intro r
    exact (coordinateEquiv I a s).apply_symm_apply _
  rw [he]
omit [Fintype J] [DecidableEq J] in
theorem coordinate_mem_power (n : ℕ) (x : ((I^n).map (base I a s))) :
    coordinateEquiv I a s x.val ∈ (I^n).map (ReesProductChart.chartBase I a s) := by
  have hx := Ideal.mem_map_of_mem
    (show coordinateRing I a s →+* ReesProductChart.Chart I a s from
      (coordinateEquiv I a s).toRingHom) x.property
  exact (congrArg (fun K : Ideal (ReesProductChart.Chart I a s) =>
    coordinateEquiv I a s x.val ∈ K) (map_power_eq I a s n)).mp hx
omit [Fintype J] [DecidableEq J] in
theorem inverse_map_power_eq (n : ℕ) :
    ((I^n).map (ReesProductChart.chartBase I a s)).map (coordinateEquiv I a s).symm.toRingHom =
      (I^n).map (base I a s) := by
  rw [Ideal.map_map]
  rfl
omit [Fintype J] [DecidableEq J] in
theorem inverse_mem_power (n : ℕ)
    (y : ((I^n).map (ReesProductChart.chartBase I a s))) :
    (coordinateEquiv I a s).symm y.val ∈ (I^n).map (base I a s) := by
  have hy := Ideal.mem_map_of_mem
    (show ReesProductChart.Chart I a s →+* coordinateRing I a s from
      (coordinateEquiv I a s).symm.toRingHom) y.property
  exact (congrArg (fun K : Ideal (coordinateRing I a s) =>
    (coordinateEquiv I a s).symm y.val ∈ K) (inverse_map_power_eq I a s n)).mp hy
public def powerEquiv (n : ℕ) : ((I^n).map (base I a s)) ≃+
    ((I^n).map (ReesProductChart.chartBase I a s)) where
  toFun x := ⟨coordinateEquiv I a s x.val, coordinate_mem_power I a s n x⟩
  invFun y := ⟨(coordinateEquiv I a s).symm y.val, inverse_mem_power I a s n y⟩
  left_inv x := Subtype.ext ((coordinateEquiv I a s).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((coordinateEquiv I a s).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (coordinateEquiv I a s) x.val y.val)
omit [Fintype J] [DecidableEq J] in
@[simp] theorem powerEquiv_apply (n : ℕ) (z : ((I^n).map (base I a s))) :
    (powerEquiv I a s n z).val = coordinateEquiv I a s z.val := rfl
variable {s}
public def pieceEquiv {p : J} (hp : p ∈ s) (n : ℕ) :
    ReesLocalizedIntersections.Piece I a s n ≃+ ((I^n).map (base I a s)) :=
  (ReesProductPower.chartPowerEquiv I a hp n).trans (powerEquiv I a s n).symm
theorem coordinate_pieceEquiv {p : J} (hp : p ∈ s) (n : ℕ)
    (z : ReesLocalizedIntersections.Piece I a s n) :
    coordinateEquiv I a s (pieceEquiv I a hp n z).val =
      (ReesProductPower.chartPowerMap I a hp n z).val := by
  change (powerEquiv I a s n (pieceEquiv I a hp n z)).val = _
  exact congrArg Subtype.val ((powerEquiv I a s n).apply_symm_apply _)
end
end PiExponent.ReesFrozenPower
end OAI
end

-- 797 · ReesSheafCechBase
section
namespace OAI
namespace PiExponent.ReesSheafCechBase
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponent.GeometrySupport
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
noncomputable local instance chartOpenImmersion (j : J) : IsOpenImmersion ((chartCover I).f (a j)) :=
  (chartCover I).map_prop (a j)
private abbrev chartMap_m797 {s : Finset J} (hs : s.Nonempty) :
    Spec (CommRingCat.of (ReesFrozenChart.coordinateRing I a s)) ⟶ affineBlowup I :=
  ReesFrozenChart.chart I a hs
private local instance frozenChartOpenImmersion {s : Finset J} (hs : s.Nonempty) :
    IsOpenImmersion (chartMap_m797 I a hs) :=
  ReesFrozenChart.instIsOpenImmersionChart I a hs
private abbrev schemeFreeOpen_m797 (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
public abbrev exceptionalPower (n : ℕ) := ((exceptionalLineBundle I).pow n).sheaf
public def opens (j : J) : (affineBlowup I).Opens := ((chartCover I).f (a j)).opensRange
omit [Fintype J] in
theorem tuple_mem (q : ℕ) (t : Fin (q + 1) → J) (k : Fin (q + 1)) : t k ∈ tupleSet t :=
  Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
omit [Fintype J] in
theorem tuple_nonempty (q : ℕ) (t : Fin (q + 1) → J) : (tupleSet t).Nonempty :=
  ⟨t 0, tuple_mem q t 0⟩
public def freeOpenSectionsEquiv {X : Scheme} (U : X.Opens) (M : X.Modules) :
    (schemeFreeOpen_m797 X U ⟶ M) ≃+ Γ(M,U) :=
  { freeOpenEquiv X.ringCatSheaf M U with map_add' := fun _ _ => rfl }
public def freeOpenHomCongr {X : Scheme} (M : X.Modules) {U V : X.Opens} (h : U = V) :
    (schemeFreeOpen_m797 X V ⟶ M) ≃+ (schemeFreeOpen_m797 X U ⟶ M) where
  toFun b := freeOpenMap X.ringCatSheaf (eqToHom h) ≫ b
  invFun b := freeOpenMap X.ringCatSheaf (eqToHom h.symm) ≫ b
  left_inv b := by
    subst h
    simp [freeOpenMap]
    erw [Category.id_comp, Category.id_comp]
  right_inv b := by
    subst h
    simp [freeOpenMap]
    erw [Category.id_comp, Category.id_comp]
  map_add' b c := Preadditive.comp_add (C := X.Modules) _ _ _ _ b c
theorem freeOpenHomCongr_restrict {X : Scheme} (M : X.Modules)
    {U U' V V' : X.Opens} (hU : U' = U) (hV : V' = V) (h : V ≤ U)
    (b : schemeFreeOpen_m797 X U ⟶ M) :
    freeOpenHomCongr M hV (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
      freeOpenMap X.ringCatSheaf (homOfLE (hV.le.trans (h.trans hU.ge))) ≫
        freeOpenHomCongr M hU b := by
  subst hU; subst hV
  simp [freeOpenHomCongr, freeOpenMap]
  erw [Category.id_comp]
theorem tupleOpen_eq (q : ℕ) (t : Fin (q + 1) → J) :
    (ReesFrozenChart.chartOpen I a (tuple_nonempty q t)).1 =
      CechHigher.intersection (opens I a) t := by
  change (chartMap_m797 I a (tuple_nonempty q t)).opensRange = _
  rw [ReesFrozenChart.chart_opensRange, ReesProductPowerSections.chartMorphism_opensRange]
  apply le_antisymm
  · apply le_iInf
    intro k
    exact Finset.inf_le (tuple_mem q t k)
  · apply Finset.le_inf
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact iInf_le (fun i => opens I a (t i)) k
public def genericChartHomEquiv {s : Finset J} (hs : s.Nonempty) {p : J} (hp : p ∈ s)
    (L : PiExponentSeshadri.Geometry.LineBundle (affineBlowup I))
    (ι : L.sheaf ⟶ PiExponentSeshadri.Frames.O (affineBlowup I))
    (hL : PiExponentSeshadri.Geometry.PresentsPullbackIdeal
      (PiExponentSeshadri.IdealPullback.specIdeal I) (projection I) L ι)
    (e : ExceptionalRepresentedTypes.Frame (chartMap_m797 I a hs) L)
    (n : ℕ) :
    ExceptionalRepresentedTypes.Sections (chartMap_m797 I a hs) L n ≃+
      ReesLocalizedIntersections.Piece I a s n :=
  (ExceptionalRepresentedTypes.representedSectionsTyped I (projection I)
    (chartMap_m797 I a hs)
    (ReesFrozenChart.base I a s)
    (ReesFrozenChart.chart_projection I a hs) L ι hL e n).trans
      (ReesFrozenPower.pieceEquiv I a hp n).symm
theorem chartFrameTyped_nonempty {s : Finset J} (hs : s.Nonempty)
    {p : J} (hp : p ∈ s) :
    Nonempty (ExceptionalRepresentedTypes.Frame (chartMap_m797 I a hs)
      (exceptionalLineBundle I)) := by
  exact ExceptionalRepresentedTypes.frame_nonempty_of_open
    (chartMap_m797 I a hs) (exceptionalLineBundle I)
    (U := (ReesFrozenChart.chartOpen I a hs).1) rfl
    (ReesFrozenChart.chartFrame_nonempty I a hs hp)
public def chartFrameTyped {s : Finset J} (hs : s.Nonempty) {p : J} (hp : p ∈ s) :
    ExceptionalRepresentedTypes.Frame (chartMap_m797 I a hs) (exceptionalLineBundle I) :=
  (chartFrameTyped_nonempty I a hs hp).some
public def chartHomEquiv {s : Finset J} (hs : s.Nonempty) {p : J} (hp : p ∈ s) (n : ℕ) :
    ExceptionalRepresentedTypes.Sections (chartMap_m797 I a hs)
      (exceptionalLineBundle I) n ≃+
      ReesLocalizedIntersections.Piece I a s n :=
  genericChartHomEquiv I a hs hp (exceptionalLineBundle I) (exceptionalInclusion I)
    (exceptional_presents I) (chartFrameTyped I a hs hp) n
theorem chartHomEquiv_pieceEquiv {s : Finset J} (hs : s.Nonempty)
    {p : J} (hp : p ∈ s) (n : ℕ)
    (b : ExceptionalRepresentedTypes.Sections (chartMap_m797 I a hs)
      (exceptionalLineBundle I) n) :
    ReesFrozenPower.pieceEquiv I a hp n (chartHomEquiv I a hs hp n b) =
      ExceptionalRepresentedTypes.representedSectionsTyped I (projection I)
        (chartMap_m797 I a hs)
        (ReesFrozenChart.base I a s)
        (ReesFrozenChart.chart_projection I a hs)
        (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I)
        (chartFrameTyped I a hs hp) n b := by
  unfold chartHomEquiv genericChartHomEquiv
  exact (ReesFrozenPower.pieceEquiv I a hp n).apply_symm_apply _
public def tupleHomEquiv (n q : ℕ) (t : Fin (q + 1) → J) :
    (schemeFreeOpen_m797 (affineBlowup I) (CechHigher.intersection (opens I a) t) ⟶
      exceptionalPower I n) ≃+ ReesLocalizedIntersections.Piece I a (tupleSet t) n :=
  (ExceptionalRepresentedTypes.transportSections
    (chartMap_m797 I a (tuple_nonempty q t)) (exceptionalLineBundle I) n
    (tupleOpen_eq I a q t)).trans
      (chartHomEquiv I a (tuple_nonempty q t) (tuple_mem q t 0) n)
private local instance cochainAddCommGroup (n q : ℕ) :
    AddCommGroup
      (CechHigher.Cochain (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q) :=
  inferInstanceAs (AddCommGroup (∀ t : Fin (q + 1) → J,
    schemeFreeOpen_m797 (affineBlowup I) (CechHigher.intersection (opens I a) t) ⟶
      exceptionalPower I n))
public def cochainEquiv (n q : ℕ) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    CechHigher.Cochain (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q ≃+
      GradedCech.Cochain (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem n q := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  letI (t : Fin (q + 1) → J) : AddCommGroup
      (freeOpen (affineBlowup I).ringCatSheaf (CechHigher.intersection (opens I a) t) ⟶
        exceptionalPower I n) :=
    Preadditive.homGroup (C := (affineBlowup I).Modules) _ _
  exact AddEquiv.piCongrRight (fun t => tupleHomEquiv I a n q t)
theorem tuple_isAffine (q : ℕ) (t : Fin (q + 1) → J) :
    IsAffineOpen (CechHigher.intersection (opens I a) t) := by
  rw [← tupleOpen_eq I a q t]
  exact (ReesFrozenChart.chartOpen I a (tuple_nonempty q t)).property
omit [Fintype J] [DecidableEq J] in
theorem iSup_opens (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    (⨆ j, opens I a j) = ⊤ := ReesFiniteCover.iSup_generator_opensRange I a ha
end
end PiExponent.ReesSheafCechBase
end OAI
end

-- 798 · ReesSectionInclusion
section
namespace OAI
namespace PiExponent.ReesSectionInclusion
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.GeometrySupport PiExponent.ReesSheafCechBase
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
private abbrev chartMap_m798 {s : Finset J} (hs : s.Nonempty) :
    Spec (CommRingCat.of (ReesFrozenChart.coordinateRing I a s)) ⟶ affineBlowup I :=
  ReesFrozenChart.chart I a hs
private local instance chartOpenImmersion {s : Finset J} (hs : s.Nonempty) :
    IsOpenImmersion (chartMap_m798 I a hs) :=
  ReesFrozenChart.instIsOpenImmersionChart I a hs
private theorem transported_augmentation (n : ℕ)
    (f : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n)
    (t : Fin 1 → J) :
    ExceptionalRepresentedTypes.transportSections
      (chartMap_m798 I a (tuple_nonempty 0 t)) (exceptionalLineBundle I) n
      (tupleOpen_eq I a 0 t)
      (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
        (exceptionalPower I n) ⊤ (fun _ => le_top) f t) =
    freeOpenMap (affineBlowup I).ringCatSheaf (homOfLE le_top) ≫ f := by
  change ((PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor (affineBlowup I).ringCatSheaf).map
      (eqToHom (tupleOpen_eq I a 0 t)) ≫
    (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor (affineBlowup I).ringCatSheaf).map
      (homOfLE _) ≫ f) = _
  erw [← Category.assoc, ← Functor.map_comp]
  rfl
public def HasFrozenValues (n : ℕ)
    (u : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n) (r : R) : Prop :=
  ∀ t : Fin 1 → J,
    (ReesFrozenPower.pieceEquiv I a (tuple_mem 0 t 0) n
      (tupleHomEquiv I a n 0 t
        (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
          (exceptionalPower I n) ⊤ (fun _ => le_top) u t))).val =
      ReesFrozenChart.base I a (tupleSet t) r
theorem section_chart_inclusion (n : ℕ)
    (u : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n)
    (r : R) (hvalue : HasFrozenValues I a n u r) (t : Fin 1 → J) :
    ExceptionalAffineChart.functionsOnOpenEquiv
      (chartMap_m798 I a (tuple_nonempty 0 t))
      ((affineBlowup I).presheaf.map (homOfLE le_top).op
        ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
          (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u))) =
      ReesFrozenChart.base I a (tupleSet t) r := by
  have h := hvalue t
  change (ReesFrozenPower.pieceEquiv I a (tuple_mem 0 t 0) n
    (chartHomEquiv I a (tuple_nonempty 0 t) (tuple_mem 0 t 0) n
      (ExceptionalRepresentedTypes.transportSections
        (chartMap_m798 I a (tuple_nonempty 0 t)) (exceptionalLineBundle I) n
        (tupleOpen_eq I a 0 t)
        (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
          (exceptionalPower I n) ⊤ (fun _ => le_top)
          (u) t)))).val = _ at h
  rw [chartHomEquiv_pieceEquiv] at h
  erw [ExceptionalRepresentedTypes.representedSectionsTyped_apply,
    ExceptionalAffineChart.representedSectionsEquiv_apply] at h
  erw [transported_augmentation I a n u t] at h
  erw [freeOpenEquiv_naturality] at h
  have hn := CategoryTheory.congr_fun
    ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).mapPresheaf.naturality
      (homOfLE (show (chartMap_m798 I a (tuple_nonempty 0 t)).opensRange ≤ ⊤ from le_top)).op)
    (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u)
  change (idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app _
      ((exceptionalPower I n).presheaf.map (homOfLE le_top).op
        (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u)) =
    (affineBlowup I).presheaf.map (homOfLE le_top).op
      ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
        (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u)) at hn
  change ExceptionalAffineChart.functionsOnOpenEquiv _
    ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app _
      ((exceptionalPower I n).presheaf.map (homOfLE le_top).op
        (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u))) = _ at h
  rw [hn] at h
  exact h
theorem section_inclusion
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (u : freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n)
    (r : R) (hvalue : HasFrozenValues I a n u r) :
    (idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
      (freeOpenSectionsEquiv ⊤ (exceptionalPower I n) u) =
    (projection I).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
  apply (O (affineBlowup I)).isSheaf.section_ext
  intro x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((iSup_opens I a ha).ge (Set.mem_univ x))
  let t : Fin 1 → J := fun _ => j
  have heq : (chartMap_m798 I a (tuple_nonempty 0 t)).opensRange = opens I a j := by
    change (ReesFrozenChart.chartOpen I a (tuple_nonempty 0 t)).1 = _
    rw [tupleOpen_eq]
    simp only [CechHigher.intersection, t, iInf_const]
  refine ⟨(chartMap_m798 I a (tuple_nonempty 0 t)).opensRange, le_top,
    heq.ge hj, ?_⟩
  apply (ExceptionalAffineChart.functionsOnOpenEquiv
    (chartMap_m798 I a (tuple_nonempty 0 t))).injective
  exact (section_chart_inclusion I a n u r hvalue t).trans
    (ExceptionalAffineChart.functionsOnOpenEquiv_pullback (projection I)
      (chartMap_m798 I a (tuple_nonempty 0 t))
      (ReesFrozenChart.base I a (tupleSet t))
      (ReesFrozenChart.chart_projection I a (tuple_nonempty 0 t)) r).symm
end
end PiExponent.ReesSectionInclusion
end OAI
end

-- 799 · ReesProductAugmentation
section
namespace OAI
namespace PiExponent.ReesProductAugmentation
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections PiExponent.ReesProductChart PiExponent.ReesProductPower
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
public def ordinaryFraction (s : Finset J) (n : ℕ) (b : ↥(I ^ n : Ideal R)) : Piece I a s n := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact ⟨fraction (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s)
    (ordinaryPowerEquivIntegerPiece I n b).val 0,
      0, (ordinaryPowerEquivIntegerPiece I n b).val,
      by simpa only [Nat.cast_zero, zero_mul, add_zero] using
        (ordinaryPowerEquivIntegerPiece I n b).property, rfl⟩
theorem ordinaryFraction_evaluation (s : Finset J) (n : ℕ) (b : ↥(I ^ n : Ideal R)) :
    pieceEvaluation I a s n (ordinaryFraction I a s n b) =
      algebraMap R (Localization.Away (coefficientProduct I a s)) b.val := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  change localizationEvaluation I a s
    (fraction (coverProduct (MvPolynomial.X : J → MvPolynomial J R) s)
      (ordinaryPowerEquivIntegerPiece I n b).val 0) = _
  rw [localizationEvaluation_fraction, powerDenominator_zero, IsLocalization.mk'_one]
  congr 1
  change evaluation I (ReesPushdown.ordinaryPowerEquivPiece I n b).val = b.val
  rw [evaluation_piece I (ReesPushdown.ordinaryPowerEquivPiece I n b)]
  exact ReesPushdown.ordinaryPowerEquivPiece_apply_coeff I n b
theorem chartPowerMap_ordinaryFraction {s : Finset J} {j : J} (hj : j ∈ s)
    (n : ℕ) (b : ↥(I ^ n : Ideal R)) :
    (chartPowerMap I a hj n (ordinaryFraction I a s n b)).val =
      ReesProductChart.chartBase I a s b.val := by
  apply ReesProductChart.chartMap_injective I a s
  rw [chartPowerMap_evaluation I a hj, ordinaryFraction_evaluation,
    ReesProductChart.chartMap_base]
theorem augmentation_eq_ordinaryFraction (n : ℕ) (b : ↥(I ^ n : Ideal R)) (t : Fin 1 → J) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    augmentation (grading (J := J) (R := R)) (integerPiece I) MvPolynomial.X variable_mem n
      (ordinaryPowerEquivIntegerPiece I n b) t = ordinaryFraction I a (tupleSet t) n b := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply Subtype.ext
  rfl
end
end PiExponent.ReesProductAugmentation
end OAI
end

-- 800 · AdditiveKernelTransport
section
namespace OAI
namespace PiExponent.AdditiveKernelTransport
variable {A A' B B' : Type*}
  [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B']
theorem equiv_zero (e : A ≃+ B) : e 0 = 0 := map_zero e
public def kernelEquiv (e : A ≃+ B) (e' : A' ≃+ B')
    (d : A →+ A') (D : B →+ B') (h : ∀ x, e' (d x) = D (e x)) :
    d.ker ≃+ D.ker where
  toFun c := ⟨e c.val, by
    change D (e c.val) = 0
    rw [← h, c.property, map_zero]⟩
  invFun c := ⟨e.symm c.val, by
    change d (e.symm c.val) = 0
    apply e'.injective
    rw [h, e.apply_symm_apply, map_zero]
    exact c.property⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c.val)
  right_inv c := Subtype.ext (e.apply_symm_apply c.val)
  map_add' c b := Subtype.ext (map_add e c.val b.val)
theorem kernelEquiv_val (e : A ≃+ B) (e' : A' ≃+ B')
    (d : A →+ A') (D : B →+ B') (h : ∀ x, e' (d x) = D (e x))
    (c : d.ker) : (kernelEquiv e e' d D h c).val = e c.val := rfl
theorem transport_primitives {A₂ B₂ : Type*} [AddCommGroup A₂] [AddCommGroup B₂]
    (e₀ : A ≃+ B) (e₁ : A' ≃+ B') (e₂ : A₂ ≃+ B₂)
    (d₀ : A →+ A') (d₁ : A' →+ A₂) (D₀ : B →+ B') (D₁ : B' →+ B₂)
    (h₀ : ∀ x, e₁ (d₀ x) = D₀ (e₀ x))
    (h₁ : ∀ x, e₂ (d₁ x) = D₁ (e₁ x))
    (hp : ∀ c, D₁ c = 0 → ∃ b, D₀ b = c) :
    ∀ c, d₁ c = 0 → ∃ b, d₀ b = c := by
  intro c hc
  have hclosed : D₁ (e₁ c) = 0 := by rw [← h₁, hc, map_zero]
  obtain ⟨b, hb⟩ := hp (e₁ c) hclosed
  refine ⟨e₀.symm b, e₁.injective ?_⟩
  rw [h₀, e₀.apply_symm_apply, hb]
end PiExponent.AdditiveKernelTransport
end OAI
end

-- 801 · CechZeroAdditive
section
namespace OAI
namespace PiExponent.GeometrySupport.CechZeroAdditive
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechOne CechHigher
universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)
public def differentialHom (q : ℕ) : Cochain R U M q →+ Cochain R U M (q + 1) where
  toFun := differential R U M
  map_zero' := differential_zero R U M
  map_add' c b := by
    funext t
    simp only [differential, Pi.add_apply, restrictHom_add, smul_add, Finset.sum_add_distrib]
public def cycles (q : ℕ) : AddSubgroup (Cochain R U M q) := (differentialHom R U M q).ker
@[simp] theorem mem_cycles (q : ℕ) (c : Cochain R U M q) :
    c ∈ cycles R U M q ↔ differential R U M c = 0 := Iff.rfl
public def augmentationHom (V : Opens X) (hUV : ∀ i, U i ≤ V) :
    (freeOpen R V ⟶ M) →+ cycles R U M 0 where
  toFun f := ⟨augmentation R U M V hUV f, augmentation_closed R U M V hUV f⟩
  map_zero' := by
    apply Subtype.ext
    funext t
    exact comp_zero
  map_add' f g := by
    apply Subtype.ext
    funext t
    exact restrictHom_add R _ f g
public def sectionsEquiv (V : Opens X) (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i) :
    (freeOpen R V ⟶ M) ≃+ cycles R U M 0 :=
  AddEquiv.ofBijective (augmentationHom R U M V hUV) ⟨by
    intro f g hfg
    exact CechZero.augmentation_injective R U M V hUV hcover (congrArg Subtype.val hfg), by
    intro c
    obtain ⟨f, hf⟩ := CechZero.augmentation_exists R U M V hUV hcover c.val c.property
    exact ⟨f, Subtype.ext hf⟩⟩
@[simp] theorem sectionsEquiv_val (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (f : freeOpen R V ⟶ M) :
    (sectionsEquiv R U M V hUV hcover f).val = augmentation R U M V hUV f := rfl
end
end PiExponent.GeometrySupport.CechZeroAdditive
end OAI
end

-- 802 · TupleCechBound
section
namespace OAI
namespace PiExponent.TupleCechBound
noncomputable section
open scoped BigOperators
open ProjectiveMonomialCechHigher
universe u
variable {J K A : Type*} [AddCommGroup A]
public def FullSupport {q : ℕ} (c : Cochain J A q) : Prop :=
  ∀ t j, (∀ i, t i ≠ j) → c t = 0
public def pullback (f : K → J) {q : ℕ} (c : Cochain J A q) : Cochain K A q :=
  fun t => c (f ∘ t)
lemma pullback_differential (f : K → J) {q : ℕ} (c : Cochain J A q) :
    pullback f (differential c) = differential (pullback f c) := rfl
lemma contraction_closed {q : ℕ} (c : Cochain J A (q + 1))
    (hc : differential c = 0) (p : J) :
    differential (fun t : Fin (q + 1) → J => c (Fin.cons p t)) = c := by
  funext t
  have h := differential_cons c p t
  rw [hc, Pi.zero_apply] at h
  exact (sub_eq_zero.mp h.symm).symm
public def extend (p : J) {q : ℕ} (c : Cochain {j : J // j ≠ p} A q) : Cochain J A q := by
  classical
  exact fun t => if h : ∀ i, t i ≠ p then c (fun i => ⟨t i, h i⟩) else 0
lemma extend_pullback (p : J) {q : ℕ} (c : Cochain {j : J // j ≠ p} A q)
    (t : Fin (q + 1) → {j : J // j ≠ p}) :
    extend p c (Subtype.val ∘ t) = c t := by
  classical
  simp only [extend, Function.comp_apply, dif_pos (fun i => (t i).property)]
lemma differential_extend_pullback (p : J) {q : ℕ}
    (c : Cochain {j : J // j ≠ p} A q)
    (t : Fin (q + 2) → {j : J // j ≠ p}) :
    differential (extend p c) (Subtype.val ∘ t) = differential c t := by
  simp only [differential]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a => (-1 : ℤ) ^ i.val • a) (extend_pullback p c (t ∘ i.succAbove))
lemma extend_missing (p : J) {q : ℕ} (c : Cochain {j : J // j ≠ p} A q)
    (hc : FullSupport c) (t : Fin (q + 1) → J) (j : J) (hjp : j ≠ p)
    (ht : ∀ i, t i ≠ j) : extend p c t = 0 := by
  classical
  unfold extend
  split_ifs with h
  · apply hc _ ⟨j, hjp⟩
    intro i he
    exact ht i (congrArg Subtype.val he)
  · rfl
lemma differential_extend_missing (p : J) {q : ℕ}
    (c : Cochain {j : J // j ≠ p} A q) (hc : FullSupport c)
    (t : Fin (q + 2) → J) (j : J) (hjp : j ≠ p)
    (ht : ∀ i, t i ≠ j) : differential (extend p c) t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [extend_missing p c hc (t ∘ i.succAbove) j hjp (fun k => ht (i.succAbove k)), smul_zero]
theorem fullSupport_primitives_aux (n : ℕ) :
    ∀ (J : Type u) [Fintype J], Fintype.card J = n →
    ∀ q : ℕ, n ≤ q + 1 → ∀ c : Cochain J A (q + 1),
      differential c = 0 → FullSupport c →
      ∃ b : Cochain J A q, differential b = c ∧ FullSupport b := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ hcard q hq c hc hsupport
    cases isEmpty_or_nonempty J with
    | inl hJ =>
      let := hJ
      refine ⟨0, ?_, ?_⟩
      · funext t
        exact isEmptyElim (t 0)
      · intro t
        exact isEmptyElim (t 0)
    | inr hJ =>
      let p : J := Classical.choice hJ
      let b : Cochain J A q := fun t => c (Fin.cons p t)
      have hb : differential b = c := contraction_closed c hc p
      cases q with
      | zero =>
        refine ⟨b, hb, ?_⟩
        let : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hq)
        intro t j ht
        exact False.elim (ht 0 (Subsingleton.elim _ _))
      | succ q =>
        let K := {j : J // j ≠ p}
        have hKn : Fintype.card K < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := p) (by simp)
        let bK : Cochain K A (q + 1) := pullback Subtype.val b
        have hbK : differential bK = 0 := by
          rw [← pullback_differential, hb]
          funext t
          exact hsupport _ p (fun i => (t i).property)
        have hsK : FullSupport bK := by
          intro t j ht
          apply hsupport _ j.val
          intro i
          cases i using Fin.cases with
          | zero => exact Ne.symm j.property
          | succ i =>
            intro he
            exact ht i (Subtype.ext he)
        obtain ⟨a, ha, hs⟩ := ih (Fintype.card K) hKn K rfl q (by omega) bK hbK hsK
        refine ⟨b - differential (extend p a), ?_, ?_⟩
        · rw [differential_sub, hb, differential_squared, sub_zero]
        · intro t j ht
          change b t - differential (extend p a) t = 0
          by_cases hj : j = p
          · subst j
            let tK : Fin (q + 2) → K := fun i => ⟨t i, ht i⟩
            have hvalue := congrFun ha tK
            have hext := differential_extend_pullback p a tK
            change differential (extend p a) t = differential a tK at hext
            rw [hext, hvalue]
            exact sub_self _
          · have hb0 : b t = 0 := by
              apply hsupport _ j
              intro i
              cases i using Fin.cases with
              | zero => exact Ne.symm hj
              | succ i => exact ht i
            rw [hb0, differential_extend_missing p a hs t j hj ht, sub_self]
theorem fullSupport_primitives [Fintype J] {q : ℕ}
    (hq : Fintype.card J ≤ q + 1) (c : Cochain J A (q + 1))
    (hc : differential c = 0) (hs : FullSupport c) :
    ∃ b : Cochain J A q, differential b = c ∧ FullSupport b :=
  fullSupport_primitives_aux (Fintype.card J) J rfl q hq c hc hs
end
end PiExponent.TupleCechBound
end OAI
end

-- 803 · GradedCechBound
section
namespace OAI
namespace PiExponent.FiniteTupleCech
noncomputable section
open scoped BigOperators
open GradedCech (tupleSet tupleSet_comp_subset tupleSet_subset)
variable {J : Type*} [DecidableEq J] (D : Finset J → Type*)
  [∀ s, AddCommGroup (D s)]
  (r : ∀ {s t : Finset J}, s ⊆ t → D s →+ D t)
  (rid : ∀ s (z : D s), r (s := s) le_rfl z = z)
  (rcomp : ∀ {s t u : Finset J} (hst : s ⊆ t) (htu : t ⊆ u) (z : D s),
    r htu (r hst z) = r (hst.trans htu) z)
public abbrev Cochain (q : ℕ) := ∀ t : Fin (q + 1) → J, D (tupleSet t)
public def differential {q : ℕ} (c : Cochain D q) : Cochain D (q + 1) :=
  fun t => ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    r (tupleSet_comp_subset t i.succAbove) (c (t ∘ i.succAbove))
lemma differential_zero {q : ℕ} : differential D r (0 : Cochain D q) = 0 := by
  funext t
  simp [differential]
lemma differential_add {q : ℕ} (a b : Cochain D q) :
    differential D r (a + b) = differential D r a + differential D r b := by
  funext t
  simp only [differential, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
lemma differential_sub {q : ℕ} (a b : Cochain D q) :
    differential D r (a - b) = differential D r a - differential D r b := by
  funext t
  simp only [differential, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
lemma mem_tupleSet {n : ℕ} (t : Fin n → J) (i : Fin n) : t i ∈ tupleSet t :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
public def liftTo (s : Finset J) {n : ℕ} (t : Fin n → J) (ht : tupleSet t ⊆ s) :
    Fin n → s := fun i => ⟨t i, ht (mem_tupleSet t i)⟩
public def evaluate (s : Finset J) {q : ℕ} (c : Cochain D q) :
    ProjectiveMonomialCechHigher.Cochain s (D s) q :=
  fun t => r (tupleSet_subset s Subtype.val (fun j => j.property) t) (c (Subtype.val ∘ t))
include rcomp in
lemma evaluate_differential (s : Finset J) {q : ℕ} (c : Cochain D q) :
    evaluate D r s (differential D r c) =
      ProjectiveMonomialCechHigher.differential (evaluate D r s c) := by
  funext t
  simp only [evaluate, differential, ProjectiveMonomialCechHigher.differential,
    map_sum, map_zsmul, rcomp]
  rfl
include rid rcomp in
lemma differential_squared {q : ℕ} (c : Cochain D q) :
    differential D r (differential D r c) = 0 := by
  funext t
  have h := congrFun (ProjectiveMonomialCechHigher.differential_squared
    (evaluate D r (tupleSet t) c)) (liftTo (tupleSet t) t le_rfl)
  rw [← evaluate_differential D r rcomp, ← evaluate_differential D r rcomp] at h
  change r le_rfl (differential D r (differential D r c) t) = 0 at h
  simpa only [rid, Pi.zero_apply] using h
lemma tuple_card_lt_of_missing {s : Finset J} {n : ℕ} (t : Fin n → J)
    (ht : tupleSet t ⊆ s) (j : J) (hj : j ∈ s) (hmiss : ∀ i, t i ≠ j) :
    (tupleSet t).card < s.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨ht, ?_⟩
  intro he
  have hmem : j ∈ tupleSet t := he.symm ▸ hj
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact hmiss i hi
public def assemble {q k : ℕ}
    (B : ∀ s : Finset J, s.card = k → ProjectiveMonomialCechHigher.Cochain s (D s) q) :
    Cochain D q := fun t =>
  if h : (tupleSet t).card = k then B (tupleSet t) h (liftTo (tupleSet t) t le_rfl) else 0
include rid in
lemma assemble_restrict {q k : ℕ}
    (B : ∀ s : Finset J, s.card = k → ProjectiveMonomialCechHigher.Cochain s (D s) q)
    (hB : ∀ s hs, TupleCechBound.FullSupport (B s hs))
    (s : Finset J) (hs : s.card = k) (t : Fin (q + 1) → J) (ht : tupleSet t ⊆ s) :
    r ht (assemble D B t) = B s hs (liftTo s t ht) := by
  classical
  by_cases he : tupleSet t = s
  · subst s
    simp only [assemble, dif_pos hs, rid]
  · have hlt : (tupleSet t).card < k := by
      rw [← hs]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩)
    rw [assemble, dif_neg (ne_of_lt hlt), map_zero]
    symm
    have hnot : ¬ s ⊆ tupleSet t := fun h => he (Finset.Subset.antisymm ht h)
    obtain ⟨j, hj, hjt⟩ := Finset.not_subset.mp hnot
    apply hB s hs _ ⟨j, hj⟩
    intro i hi
    have heq : t i = j := congrArg Subtype.val hi
    exact hjt (heq ▸ mem_tupleSet t i)
lemma differential_assemble_below {q k : ℕ}
    (B : ∀ s : Finset J, s.card = k → ProjectiveMonomialCechHigher.Cochain s (D s) q)
    (t : Fin (q + 2) → J) (ht : (tupleSet t).card < k) :
    differential D r (assemble D B) t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hle := Finset.card_le_card (tupleSet_comp_subset t i.succAbove)
  have hne : (tupleSet (t ∘ i.succAbove)).card ≠ k := by omega
  simp only [assemble, dif_neg hne, map_zero, smul_zero]
variable [Fintype J]
include rid rcomp in
theorem level_correction {q k : ℕ} (hq : Fintype.card J ≤ q + 1)
    (c : Cochain D (q + 1)) (hc : differential D r c = 0)
    (hv : ∀ t, (tupleSet t).card < k → c t = 0) :
    ∃ b : Cochain D q,
      (∀ t, (tupleSet t).card < k → differential D r b t = 0) ∧
      (∀ t, (tupleSet t).card = k → differential D r b t = c t) := by
  classical
  have hlocal (s : Finset J) (hs : s.card = k) :
      ∃ b : ProjectiveMonomialCechHigher.Cochain s (D s) q,
        ProjectiveMonomialCechHigher.differential b = evaluate D r s c ∧
        TupleCechBound.FullSupport b := by
    apply TupleCechBound.fullSupport_primitives
    · simpa only [Fintype.card_coe] using (Finset.card_le_univ s).trans hq
    · rw [← evaluate_differential D r rcomp, hc]
      funext t
      exact map_zero _
    · intro t j hj
      have hsub := tupleSet_subset s Subtype.val (fun j => j.property) t
      have hlt : (tupleSet (Subtype.val ∘ t)).card < k := by
        rw [← hs]
        apply tuple_card_lt_of_missing (Subtype.val ∘ t) hsub j.val j.property
        intro i he
        exact hj i (Subtype.ext he)
      change r hsub (c (Subtype.val ∘ t)) = 0
      rw [hv _ hlt, map_zero]
  choose B hB hfull using hlocal
  refine ⟨assemble D B, differential_assemble_below D r B, ?_⟩
  intro t ht
  let s := tupleSet t
  calc
    differential D r (assemble D B) t =
        ProjectiveMonomialCechHigher.differential (B s ht) (liftTo s t le_rfl) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z => (-1 : ℤ) ^ i.val • z)
        (assemble_restrict D r rid B hfull s ht (t ∘ i.succAbove)
          (tupleSet_comp_subset t i.succAbove))
    _ = evaluate D r s c (liftTo s t le_rfl) := congrFun (hB s ht) _
    _ = c t := rid s (c t)
include rid rcomp in
theorem primitives {q : ℕ} (hq : Fintype.card J ≤ q + 1)
    (c : Cochain D (q + 1)) (hc : differential D r c = 0) :
    ∃ b : Cochain D q, differential D r b = c := by
  classical
  have hlevels : ∀ k : ℕ, ∃ b : Cochain D q,
      ∀ t, (tupleSet t).card < k → differential D r b t = c t := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      let a := c - differential D r b
      have ha : differential D r a = 0 := by
        rw [differential_sub, hc, differential_squared D r rid rcomp, sub_self]
      have hav : ∀ t, (tupleSet t).card < k → a t = 0 := by
        intro t ht
        change c t - differential D r b t = 0
        rw [hb t ht, sub_self]
      obtain ⟨e, helo, heeq⟩ := level_correction D r rid rcomp hq a ha hav
      refine ⟨b + e, ?_⟩
      intro t ht
      rw [differential_add, Pi.add_apply]
      by_cases hlt : (tupleSet t).card < k
      · rw [hb t hlt, helo t hlt, add_zero]
      · have heq : (tupleSet t).card = k := by omega
        rw [heeq t heq]
        change differential D r b t + (c t - differential D r b t) = c t
        abel
  obtain ⟨b, hb⟩ := hlevels (Fintype.card J + 1)
  refine ⟨b, funext (fun t => hb t ?_)⟩
  exact Nat.lt_succ_of_le (Finset.card_le_univ (tupleSet t))
end
end PiExponent.FiniteTupleCech
namespace PiExponent.GradedCechBound
noncomputable section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {σR σM : Type*} [SetLike σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σR) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓜]
  {J : Type*} [Fintype J] [DecidableEq J]
  (x : J → R) (hx : ∀ j, x j ∈ 𝒜 1) (d : ℤ)
theorem primitives {q : ℕ} (hq : Fintype.card J ≤ q + 1)
    (c : GradedCech.Cochain 𝒜 𝓜 x hx d (q + 1))
    (hc : GradedCech.differential 𝒜 𝓜 x hx d c = 0) :
    ∃ b : GradedCech.Cochain 𝒜 𝓜 x hx d q,
      GradedCech.differential 𝒜 𝓜 x hx d b = c := by
  exact FiniteTupleCech.primitives
    (fun s => GradedCech.IntersectionPiece 𝒜 𝓜 x hx s d)
    (fun {_ _} h => GradedCech.setRestriction 𝒜 𝓜 x hx h d)
    (fun s z => GradedCech.setRestriction_refl 𝒜 𝓜 x hx s d z)
    (fun {_ _ _} hst htu z => GradedCech.setRestriction_comp 𝒜 𝓜 x hx hst htu d z)
    hq c hc
end
end PiExponent.GradedCechBound
end OAI
end

-- 804 · GradedCechRecovery
section
namespace OAI
namespace PiExponent.GradedCechRecovery
theorem augmentation_surjective_on_closed
    {P M A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ : Type*}
    [AddCommGroup P] [AddCommGroup M]
    [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₀] [AddCommGroup C₁]
    (a₀ : A₀ →+ A₁) (a₁ : A₁ →+ A₂)
    (b₀ : B₀ →+ B₁) (b₁ : B₁ →+ B₂) (c₀ : C₀ →+ C₁)
    (f₀ : A₀ →+ B₀) (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂)
    (g₀ : B₀ →+ C₀) (g₁ : B₁ →+ C₁)
    (εB : P →+ B₀) (εC : M →+ C₀) (g : P →+ M)
    (hg₀ : Function.Surjective g₀)
    (hker : ∀ z : B₁, g₁ z = 0 → ∃ y : A₁, f₁ y = z)
    (hf₂ : Function.Injective f₂)
    (hff₀ : ∀ x, b₀ (f₀ x) = f₁ (a₀ x))
    (hff₁ : ∀ x, b₁ (f₁ x) = f₂ (a₁ x))
    (hgg : ∀ x, g₁ (b₀ x) = c₀ (g₀ x))
    (hzero : ∀ x, g₀ (f₀ x) = 0)
    (hdiff : ∀ x, b₁ (b₀ x) = 0)
    (hε : ∀ x, εC (g x) = g₀ (εB x))
    (hfree : ∀ x : B₀, b₀ x = 0 → ∃ p : P, εB p = x)
    (hkernel : ∀ x : A₁, a₁ x = 0 → ∃ y : A₀, a₀ y = x) :
    ∀ x : C₀, c₀ x = 0 → ∃ m : M, εC m = x := by
  intro x hx
  obtain ⟨b, hb⟩ := hg₀ x
  have hdb : g₁ (b₀ b) = 0 := by rw [hgg, hb, hx]
  obtain ⟨a, ha⟩ := hker (b₀ b) hdb
  have hclosed : a₁ a = 0 := by
    apply hf₂
    rw [map_zero, ← hff₁, ha, hdiff]
  obtain ⟨v, hv⟩ := hkernel a hclosed
  have hcorrected : b₀ (b - f₀ v) = 0 := by
    rw [map_sub, hff₀, hv, ha, sub_self]
  obtain ⟨p, hp⟩ := hfree (b - f₀ v) hcorrected
  refine ⟨g p, ?_⟩
  rw [hε, hp, map_sub, hzero, sub_zero, hb]
theorem unique_recovery_of_injective
    {M C₀ C₁ : Type*} [AddCommGroup M] [AddCommGroup C₀] [AddCommGroup C₁]
    (ε : M →+ C₀) (d : C₀ →+ C₁) (hinj : Function.Injective ε)
    (hrec : ∀ c, d c = 0 → ∃ m, ε m = c) :
    ∀ c, d c = 0 → ∃! m, ε m = c := by
  intro c hc
  obtain ⟨m, hm⟩ := hrec c hc
  exact ⟨m, hm, fun n hn => hinj (hn.trans hm.symm)⟩
theorem eventual_unique_recovery
    {M C₀ C₁ : ℕ → Type*}
    [∀ n, AddCommGroup (M n)] [∀ n, AddCommGroup (C₀ n)] [∀ n, AddCommGroup (C₁ n)]
    (ε : ∀ n, M n →+ C₀ n) (d : ∀ n, C₀ n →+ C₁ n)
    (hinj : ∃ N, ∀ n, N ≤ n → Function.Injective (ε n))
    (hrec : ∃ N, ∀ n, N ≤ n → ∀ c, d n c = 0 → ∃ m, ε n m = c) :
    ∃ N, ∀ n, N ≤ n → ∀ c, d n c = 0 → ∃! m, ε n m = c := by
  obtain ⟨N₁, h₁⟩ := hinj
  obtain ⟨N₂, h₂⟩ := hrec
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  exact unique_recovery_of_injective (ε n) (d n)
    (h₁ n ((le_max_left _ _).trans hn)) (h₂ n ((le_max_right _ _).trans hn))
end PiExponent.GradedCechRecovery
end OAI
end

-- 805 · HomogeneousSubmoduleGrading
section
namespace OAI
namespace PiExponent.HomogeneousSubmoduleGrading
noncomputable section
open DirectSum
variable {R M σM : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓜 : ℤ → σM) [DirectSum.Decomposition 𝓜]
  (K : Submodule R M) (hK : K.IsHomogeneous 𝓜)
public def piece (_hK : K.IsHomogeneous 𝓜) (d : ℤ) : AddSubgroup K where
  carrier := {m | (m : M) ∈ 𝓜 d}
  zero_mem' := zero_mem _
  add_mem' := fun hm hn => add_mem hm hn
  neg_mem' := fun hm => neg_mem hm
public def component (m : K) (d : ℤ) : piece 𝓜 K hK d :=
  ⟨⟨DirectSum.decompose 𝓜 (m : M) d, hK d m.property⟩,
    (DirectSum.decompose 𝓜 (m : M) d).property⟩
public def decompositionMap : K →+ ⨁ d, piece 𝓜 K hK d where
  toFun m := by
    classical
    exact DFinsupp.mk' (component 𝓜 K hK m) (Trunc.mk
    ⟨(DirectSum.decompose 𝓜 (m : M)).support.val, fun d => by
      classical
      by_cases hd : d ∈ (DirectSum.decompose 𝓜 (m : M)).support
      · exact Or.inl hd
      · right
        apply Subtype.ext
        apply Subtype.ext
        change (DirectSum.decompose 𝓜 (m : M) d : M) = 0
        rw [DFinsupp.notMem_support_iff.mp hd]
        rfl⟩)
  map_zero' := by
    ext d
    change (DirectSum.decompose 𝓜 (0 : M) d : M) = 0
    rw [DirectSum.decompose_zero]
    rfl
  map_add' m n := by
    ext d
    change (DirectSum.decompose 𝓜 ((m : M) + (n : M)) d : M) =
      (DirectSum.decompose 𝓜 (m : M) d : M) + (DirectSum.decompose 𝓜 (n : M) d : M)
    rw [DirectSum.decompose_add]
    rfl
@[simp] theorem decompositionMap_apply (m : K) (d : ℤ) :
    (((decompositionMap 𝓜 K hK m) d : K) : M) =
      (DirectSum.decompose 𝓜 (m : M) d : M) := rfl
theorem decompositionMap_injective : Function.Injective (decompositionMap 𝓜 K hK) := by
  intro m n h
  apply Subtype.ext
  apply (DirectSum.decompose 𝓜).injective
  ext d
  exact congrArg (fun z : ⨁ d, piece 𝓜 K hK d => ((z d : K) : M)) h
theorem decompositionMap_homogeneous (d : ℤ) (m : piece 𝓜 K hK d) :
    decompositionMap 𝓜 K hK m.val = DirectSum.of (fun d => piece 𝓜 K hK d) d m := by
  classical
  ext e
  by_cases he : d = e
  · subst e
    rw [DirectSum.of_eq_same]
    exact DirectSum.decompose_of_mem_same 𝓜 m.property
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)]
    exact DirectSum.decompose_of_mem_ne 𝓜 m.property he
public instance decomposition : DirectSum.Decomposition (piece 𝓜 K hK) := by
  classical
  have hr : (decompositionMap 𝓜 K hK).comp (DirectSum.coeAddMonoidHom (piece 𝓜 K hK)) =
      AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro d m
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.id_apply, decompositionMap_homogeneous]
  apply DirectSum.Decomposition.ofAddHom (piece 𝓜 K hK) (decompositionMap 𝓜 K hK) ?_ hr
  apply AddMonoidHom.ext
  intro m
  apply decompositionMap_injective 𝓜 K hK
  exact DFunLike.congr_fun hr (decompositionMap 𝓜 K hK m)
theorem subtype_degree_compatible (d : ℤ) (m : K) :
    K.subtype (DirectSum.decompose (piece 𝓜 K hK) m d : K) =
      (DirectSum.decompose 𝓜 (K.subtype m) d : M) := rfl
variable {σR : Type*} [SetLike σR R] [AddSubgroupClass σR R]
  (𝒜 : ℤ → σR) [SetLike.GradedSMul 𝒜 𝓜]
public instance gradedSMul : SetLike.GradedSMul 𝒜 (piece 𝓜 K hK) where
  smul_mem := by
    intro i d a m ha hm
    change a • (m : M) ∈ 𝓜 (i + d)
    exact SetLike.GradedSMul.smul_mem ha (show (m : M) ∈ 𝓜 d from hm)
end
end PiExponent.HomogeneousSubmoduleGrading
end OAI
end

-- 806 · GradedCechExactness
section
namespace OAI
namespace PiExponent.GradedCechExactness
noncomputable section
open PiExponent.GradedCech PiExponent.GradedLocalizationExact
variable {R K F M σR σK σF σM J : Type*} [CommRing R]
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup M] [Module R M]
  [SetLike σR R]
  [SetLike σK K] [AddSubgroupClass σK K]
  [SetLike σF F] [AddSubgroupClass σF F]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σR) (𝓚 : ℤ → σK) (𝓕 : ℤ → σF) (𝓜 : ℤ → σM)
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedSMul 𝒜 𝓚]
  [SetLike.GradedSMul 𝒜 𝓕] [SetLike.GradedSMul 𝒜 𝓜]
  [DirectSum.Decomposition 𝓚] [DirectSum.Decomposition 𝓕] [DirectSum.Decomposition 𝓜]
  [DecidableEq J] (x : J → R) (hx : ∀ j, x j ∈ 𝒜 1)
  (f : K →ₗ[R] F) (g : F →ₗ[R] M)
  (hf : ∀ i z, f (DirectSum.decompose 𝓚 z i : K) =
    (DirectSum.decompose 𝓕 (f z) i : F))
  (hg : ∀ i z, g (DirectSum.decompose 𝓕 z i : F) =
    (DirectSum.decompose 𝓜 (g z) i : M))
  (hinj : Function.Injective f) (hex : Function.Exact f g) (hsurj : Function.Surjective g)
include hf hg hinj hex hsurj in
theorem augmentation_recovery_of_shortExact (d : ℤ)
    (hfree : ∀ c : Cochain 𝒜 𝓕 x hx d 0,
      differential 𝒜 𝓕 x hx d c = 0 → ∃ p : 𝓕 d, augmentation 𝒜 𝓕 x hx d p = c)
    (hkernel : ∀ c : Cochain 𝒜 𝓚 x hx d 1,
      differential 𝒜 𝓚 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓚 x hx d 0,
        differential 𝒜 𝓚 x hx d b = c) :
    ∀ c : Cochain 𝒜 𝓜 x hx d 0,
      differential 𝒜 𝓜 x hx d c = 0 → ∃ m : 𝓜 d, augmentation 𝒜 𝓜 x hx d m = c := by
  let pf := preserves_of_compatible 𝓚 𝓕 f hf
  let pg := preserves_of_compatible 𝓕 𝓜 g hg
  apply GradedCechRecovery.augmentation_surjective_on_closed
    (differentialHom 𝒜 𝓚 x hx d 0) (differentialHom 𝒜 𝓚 x hx d 1)
    (differentialHom 𝒜 𝓕 x hx d 0) (differentialHom 𝒜 𝓕 x hx d 1)
    (differentialHom 𝒜 𝓜 x hx d 0)
    (cochainMap 𝒜 𝓚 x hx 𝓕 f pf d 0) (cochainMap 𝒜 𝓚 x hx 𝓕 f pf d 1)
    (cochainMap 𝒜 𝓚 x hx 𝓕 f pf d 2)
    (cochainMap 𝒜 𝓕 x hx 𝓜 g pg d 0) (cochainMap 𝒜 𝓕 x hx 𝓜 g pg d 1)
    (augmentation 𝒜 𝓕 x hx d) (augmentation 𝒜 𝓜 x hx d)
    (globalPieceMap 𝓕 𝓜 g pg d)
  · exact cochainMap_surjective 𝒜 𝓕 x hx 𝓜 d 0 g hg hsurj
  · intro c hc
    exact (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d 1 f g hf hg hex c).mp hc
  · exact cochainMap_injective 𝒜 𝓚 x hx 𝓕 f pf d 2 hinj
  · intro c
    exact (cochainMap_differential 𝒜 𝓚 x hx 𝓕 f pf d c).symm
  · intro c
    exact (cochainMap_differential 𝒜 𝓚 x hx 𝓕 f pf d c).symm
  · intro c
    exact cochainMap_differential 𝒜 𝓕 x hx 𝓜 g pg d c
  · intro c
    exact (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d 0 f g hf hg hex).apply_apply_eq_zero c
  · exact differential_squared 𝒜 𝓕 x hx d
  · intro p
    exact (augmentation_natural 𝒜 𝓕 x hx 𝓜 g pg d p).symm
  · exact hfree
  · exact hkernel
include hf hg hinj hex hsurj in
theorem primitives_of_shortExact (d : ℤ) (q : ℕ)
    (hfree : ∀ c : Cochain 𝒜 𝓕 x hx d (q + 1),
      differential 𝒜 𝓕 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓕 x hx d q,
        differential 𝒜 𝓕 x hx d b = c)
    (hkernel : ∀ c : Cochain 𝒜 𝓚 x hx d (q + 1 + 1),
      differential 𝒜 𝓚 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓚 x hx d (q + 1),
        differential 𝒜 𝓚 x hx d b = c) :
    ∀ c : Cochain 𝒜 𝓜 x hx d (q + 1),
      differential 𝒜 𝓜 x hx d c = 0 → ∃ b : Cochain 𝒜 𝓜 x hx d q,
        differential 𝒜 𝓜 x hx d b = c := by
  let pf := preserves_of_compatible 𝓚 𝓕 f hf
  let pg := preserves_of_compatible 𝓕 𝓜 g hg
  intro c hc
  obtain ⟨b, hb⟩ := cochainMap_surjective 𝒜 𝓕 x hx 𝓜 d (q + 1) g hg hsurj c
  have hdb : cochainMap 𝒜 𝓕 x hx 𝓜 g pg d (q + 1 + 1)
      (differential 𝒜 𝓕 x hx d b) = 0 := by
    rw [cochainMap_differential, hb, hc]
  obtain ⟨a, ha⟩ := (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d (q + 1 + 1)
    f g hf hg hex (differential 𝒜 𝓕 x hx d b)).mp hdb
  have hclosed : differential 𝒜 𝓚 x hx d a = 0 := by
    apply cochainMap_injective 𝒜 𝓚 x hx 𝓕 f pf d (q + 1 + 1 + 1) hinj
    rw [map_zero, cochainMap_differential, ha, differential_squared]
  obtain ⟨v, hv⟩ := hkernel a hclosed
  have hcorrected : differential 𝒜 𝓕 x hx d
      (b - cochainMap 𝒜 𝓚 x hx 𝓕 f pf d (q + 1) v) = 0 := by
    rw [differential_sub, ← cochainMap_differential, hv, ha, sub_self]
  obtain ⟨p, hp⟩ := hfree _ hcorrected
  refine ⟨cochainMap 𝒜 𝓕 x hx 𝓜 g pg d q p, ?_⟩
  rw [← cochainMap_differential, hp, map_sub,
    (cochainMap_exact 𝒜 𝓚 x hx 𝓕 𝓜 d (q + 1) f g hf hg hex).apply_apply_eq_zero,
    sub_zero, hb]
end
end PiExponent.GradedCechExactness
end OAI
end

-- 807 · GradedPolynomialCech
section
namespace OAI
namespace PiExponent.GradedPolynomialCech
noncomputable section
open scoped BigOperators
open PiExponent.GradedLocalizationExact PiExponent.GradedCech PiExponent.GradedPolynomialLaurent PiExponent.ProjectiveMonomialCech
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
public def intersectionToPiece (s : Finset J) (d : ℤ) :
    IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s d →+ Piece (R := R) s d where
  toFun z := ⟨z.val, z.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl
public def intersectionToLaurent (s : Finset J) (d : ℤ) :
    IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s d →+ Laurent J R d :=
  (pieceToLaurent s d).comp (intersectionToPiece s d)
@[simp] theorem intersectionToLaurent_apply (s : Finset J) (d : ℤ)
    (z : IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s d) :
    intersectionToLaurent s d z = pieceToLaurent s d z := rfl
public def cochainToLaurent (d : ℤ) (q : ℕ) :
    Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q →+
      ProjectiveMonomialCechHigher.Cochain J (Laurent J R d) q where
  toFun c t := intersectionToLaurent (tupleSet t) d (c t)
  map_zero' := by funext t; exact map_zero _
  map_add' c b := by funext t; exact map_add _ _ _
@[simp] theorem cochainToLaurent_apply (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q)
    (t : Fin (q + 1) → J) :
    cochainToLaurent d q c t = pieceToLaurent (tupleSet t) d (c t) := rfl
theorem cochainToLaurent_injective (d : ℤ) (q : ℕ) :
    Function.Injective (cochainToLaurent (J := J) (R := R) d q) := by
  intro c b h
  funext t
  exact pieceToLaurent_injective (tupleSet t) d (congrFun h t)
theorem cochainToLaurent_regular (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q) :
    ProjectiveMonomialCechHigher.Regular (cochainToLaurent d q c) := by
  intro t a ha j hj
  have h := pieceToLaurent_regular (tupleSet t) d (c t) a ha j hj
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
  exact ⟨k, hk⟩
theorem cochainToLaurent_surjective_regular (d : ℤ) (q : ℕ)
    (c : ProjectiveMonomialCechHigher.Cochain J (Laurent J R d) q)
    (hc : ProjectiveMonomialCechHigher.Regular c) :
    ∃ b, cochainToLaurent d q b = c := by
  have ht (t : Fin (q + 1) → J) : ∃ b : Piece (R := R) (tupleSet t) d,
      pieceToLaurent (tupleSet t) d b = c t := by
    apply pieceToLaurent_surjective_regular
    intro a ha j hj
    obtain ⟨k, hk⟩ := hc t a ha j hj
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
  choose b hb using ht
  exact ⟨b, funext hb⟩
theorem cochainToLaurent_differential (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q) :
    cochainToLaurent d (q + 1) (differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d c) =
      ProjectiveMonomialCechHigher.differential (cochainToLaurent d q c) := by
  funext t
  change intersectionToLaurent (tupleSet t) d
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        setRestriction (grading (J := J) (R := R)) (grading (J := J) (R := R))
          MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  apply congrArg (fun z : Laurent J R d => (-1 : ℤ) ^ k.val • z)
  exact pieceToLaurent_restriction (R := R) (tupleSet_comp_subset t k.succAbove) d
    ⟨(c (t ∘ k.succAbove)).val, (c (t ∘ k.succAbove)).property⟩
theorem nonnegative_polynomial_cech_exact (d : ℤ) (hd : 0 ≤ d) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d (q + 1))
    (hc : differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d c = 0) :
    ∃ b : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d q,
      differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d b = c := by
  have hclosed : ProjectiveMonomialCechHigher.differential (cochainToLaurent d (q + 1) c) = 0 := by
    rw [← cochainToLaurent_differential, hc, map_zero]
  obtain ⟨b, hb, hdb⟩ := ProjectiveMonomialCechHigher.nonnegative_twist_cech_exact_all_positive
    hd (cochainToLaurent d (q + 1) c) (cochainToLaurent_regular d (q + 1) c) hclosed
  obtain ⟨a, ha⟩ := cochainToLaurent_surjective_regular d q b hb
  refine ⟨a, ?_⟩
  apply cochainToLaurent_injective d (q + 1)
  rw [cochainToLaurent_differential, ha, hdb]
theorem nonnegative_polynomial_augmentation_recovery (d : ℤ) (hd : 0 ≤ d)
    (c : Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) (MvPolynomial.X : J → MvPolynomial J R)
      variable_mem d 0)
    (hc : differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d c = 0) :
    ∃ m : (grading (J := J) (R := R)) d,
      augmentation (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem d m = c := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
      refine ⟨0, ?_⟩
      funext t
      exact isEmptyElim (t 0)
  | inr h =>
      have hclosed : ProjectiveMonomialCechHigher.differential (cochainToLaurent d 0 c) = 0 := by
        rw [← cochainToLaurent_differential, hc, map_zero]
      have hreg (j : J) : RegularOn {j} (cochainToLaurent d 0 c (fun _ => j)) := by
        simpa only [Set.range_const] using cochainToLaurent_regular d 0 c (fun _ => j)
      obtain ⟨p, hpreg, hp⟩ := GradedSerre.compatible_vertices_are_polynomial hd
        (fun j => cochainToLaurent d 0 c (fun _ => j)) hreg
        (GradedH0.zeroth_cocycle_vertices_eq _ hclosed)
      obtain ⟨z, hzL⟩ := pieceToLaurent_surjective_regular (R := R) ∅ d p (by simpa using hpreg)
      obtain ⟨n, m, hm, hz⟩ := z.property
      have hm' : m ∈ (grading (J := J) (R := R)) d := by simpa using hm
      refine ⟨⟨m, hm'⟩, ?_⟩
      funext t
      apply pieceToLaurent_injective (tupleSet t) d
      have ht : t = fun _ => t 0 := by
        funext i
        exact congrArg t (show i = 0 by omega)
      calc
        _ = pieceToLaurent ∅ d z := by
          ext a
          change (moduleToGroupAlgebra (tupleSet t) (fraction (product (tupleSet t)) m 0)).coeff a.val =
            (moduleToGroupAlgebra ∅ z.val).coeff a.val
          rw [hz]
          simp only [moduleToGroupAlgebra_fraction_coefficient, zero_smul,
            productExponent, Finset.sum_empty, smul_zero, add_zero]
        _ = p := hzL
        _ = pieceToLaurent (tupleSet t) d (c t) := by
          change p = cochainToLaurent d 0 c t
          rw [ht, hp]
end
end PiExponent.GradedPolynomialCech
end OAI
end

-- 808 · GradedLocalizationFree
section
namespace OAI
namespace PiExponent.GradedLocalizationFree
noncomputable section
open scoped BigOperators
open GradedLocalizationExact
variable {R J σR : Type*} [CommRing R] [Fintype J]
  [SetLike σR R] [AddSubgroupClass σR R]
public def coordinateMap (a : R) :
    LocalizedModule (Submonoid.powers a) (J → R) →ₗ[R]
      (J → LocalizedModule (Submonoid.powers a) R) :=
  LinearMap.pi (fun j => localizedMap a (LinearMap.proj j))
omit [Fintype J] in
@[simp] theorem coordinateMap_fraction (a : R) (v : J → R) (n : ℕ) (j : J) :
    coordinateMap a (fraction a v n) j = fraction a (v j) n := by
  change localizedMap a (LinearMap.proj (φ := fun _ : J => R) j) (fraction a v n) = _
  exact localizedMap_fraction a (LinearMap.proj (φ := fun _ : J => R) j) v n
theorem coordinateMap_injective (a : R) : Function.Injective (coordinateMap (J := J) a) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro z hz
  change coordinateMap a z = 0 at hz
  change z = 0
  induction z using LocalizedModule.induction_on with
  | _ v s =>
    obtain ⟨n, hn⟩ := s.property
    have hs : s = powerDenominator a n := Subtype.ext hn.symm
    subst s
    change coordinateMap a (fraction a v n) = 0 at hz
    have hcoord : ∀ j, ∃ k : ℕ, a ^ k • v j = 0 := by
      intro j
      apply (fraction_eq_zero a (v j) n).mp
      have h := congrFun hz j
      simpa only [coordinateMap_fraction, Pi.zero_apply] using h
    choose k hk using hcoord
    let K : ℕ := ∑ j, k j
    apply (fraction_eq_zero a v n).mpr
    refine ⟨K, ?_⟩
    funext j
    have hj : k j ≤ K := Finset.single_le_sum (fun i _ => Nat.zero_le (k i))
      (Finset.mem_univ j)
    change a ^ K • v j = 0
    calc
      a ^ K • v j = (a ^ (K - k j) * a ^ k j) • v j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      _ = 0 := by rw [mul_smul, hk j, smul_zero]
variable (𝒜 : ℤ → σR) [SetLike.GradedMonoid 𝒜]
  (w : J → ℤ) (a : R) (e : ℤ) (ha : a ∈ 𝒜 e) (d : ℤ)
public def coordinatePieces :
    degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d →+
      (∀ j, degreePiece 𝒜 𝒜 a e ha (d - w j)) where
  toFun z j := ⟨coordinateMap a z.val j, by
    obtain ⟨n, v, hv, hz⟩ := z.property
    refine ⟨n, v j, ?_, ?_⟩
    · have h := hv j
      change v j ∈ 𝒜 (d + (n : ℤ) * e - w j) at h
      convert h using 1
      ring_nf
    · rw [hz, coordinateMap_fraction]⟩
  map_zero' := by
    funext j
    exact Subtype.ext (congrFun (map_zero (coordinateMap a)) j)
  map_add' z z' := by
    funext j
    exact Subtype.ext (congrFun (map_add (coordinateMap a) z.val z'.val) j)
@[simp] theorem coordinatePieces_coe
    (z : degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d) (j : J) :
    (coordinatePieces 𝒜 w a e ha d z j).val = coordinateMap a z.val j := rfl
theorem coordinatePieces_injective : Function.Injective (coordinatePieces 𝒜 w a e ha d) := by
  intro z z' h
  apply Subtype.ext
  apply coordinateMap_injective a
  funext j
  exact congrArg Subtype.val (congrFun h j)
theorem coordinatePieces_surjective : Function.Surjective (coordinatePieces 𝒜 w a e ha d) := by
  classical
  intro z
  have hz : ∀ j, ∃ (n : ℕ) (m : R),
      m ∈ 𝒜 (d - w j + (n : ℤ) * e) ∧ (z j).val = fraction a m n :=
    fun j => (z j).property
  choose n m hm hzm using hz
  let N : ℕ := ∑ j, n j
  have hn (j : J) : n j ≤ N := Finset.single_le_sum
    (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ j)
  let v : J → R := fun j => a ^ (N - n j) • m j
  have hv : v ∈ ShiftedFreeGrading.piece 𝒜 w (d + (N : ℤ) * e) := by
    intro j
    have h := power_smul_mem 𝒜 𝒜 a e ha (hm j) (N - n j)
    change v j ∈ 𝒜 (d + (N : ℤ) * e - w j)
    dsimp only [v]
    convert h using 1
    rw [Nat.cast_sub (hn j)]
    ring_nf
  refine ⟨⟨fraction a v N, N, v, hv, rfl⟩, ?_⟩
  funext j
  apply Subtype.ext
  change coordinateMap a (fraction a v N) j = (z j).val
  rw [coordinateMap_fraction, hzm]
  change fraction a (a ^ (N - n j) • m j) N = fraction a (m j) (n j)
  have hc := fraction_cancel a (m j) (n j) (N - n j)
  simpa only [Nat.add_sub_of_le (hn j)] using hc
public def shiftedFreeEquiv :
    degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d ≃+
      (∀ j, degreePiece 𝒜 𝒜 a e ha (d - w j)) :=
  AddEquiv.ofBijective (coordinatePieces 𝒜 w a e ha d)
    ⟨coordinatePieces_injective 𝒜 w a e ha d,
      coordinatePieces_surjective 𝒜 w a e ha d⟩
@[simp] theorem shiftedFreeEquiv_apply
    (z : degreePiece 𝒜 (ShiftedFreeGrading.piece 𝒜 w) a e ha d) (j : J) :
    (shiftedFreeEquiv 𝒜 w a e ha d z j).val = coordinateMap a z.val j := rfl
end
end PiExponent.GradedLocalizationFree
end OAI
end

-- 809 · GradedFreeCech
section
namespace OAI
namespace PiExponent.GradedFreeCech
noncomputable section
open PiExponent.GradedCech PiExponent.GradedLocalizationFree
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {J R B : Type*} [DecidableEq J] [CommRing R] [Fintype B]
  (w : B → ℤ)
public def coordinateIntersection (s : Finset J) (d : ℤ) :
    IntersectionPiece (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem s d →+
    (∀ b, IntersectionPiece (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem s (d - w b)) where
  toFun z b := coordinatePieces (grading (J := J) (R := R)) w (product s) _ (product_mem s) d z b
  map_zero' := by funext b; exact congrFun (map_zero _) b
  map_add' z z' := by funext b; exact congrFun (map_add _ _ _) b
@[simp] theorem coordinateIntersection_apply (s : Finset J) (d : ℤ)
    (z : IntersectionPiece (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem s d) (b : B) :
    coordinateIntersection w s d z b =
      coordinatePieces (grading (J := J) (R := R)) w (product s) _ (product_mem s) d z b := rfl
public def coordinateCochain (d : ℤ) (q : ℕ) :
    Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      (MvPolynomial.X : J → MvPolynomial J R) variable_mem d q →+
    (∀ b, Cochain (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem (d - w b) q) where
  toFun c b t := coordinateIntersection w (tupleSet t) d (c t) b
  map_zero' := by funext b t; exact congrFun (map_zero _) b
  map_add' c e := by funext b t; exact congrFun (map_add _ _ _) b
theorem coordinateCochain_injective (d : ℤ) (q : ℕ) :
    Function.Injective (coordinateCochain (J := J) (R := R) w d q) := by
  intro c e h
  funext t
  apply coordinatePieces_injective (grading (J := J) (R := R)) w (product (tupleSet t)) _ (product_mem _) d
  funext b
  exact congrFun (congrFun h b) t
theorem coordinateCochain_surjective (d : ℤ) (q : ℕ) :
    Function.Surjective (coordinateCochain (J := J) (R := R) w d q) := by
  intro c
  have ht (t : Fin (q + 1) → J) := coordinatePieces_surjective (grading (J := J) (R := R)) w
    (product (R := R) (tupleSet t)) _ (product_mem _) d (fun b => c b t)
  choose e he using ht
  refine ⟨e, ?_⟩
  funext b t
  exact congrFun (he t) b
theorem coordinate_restriction {s t : Finset J} (hst : s ⊆ t) (d : ℤ)
    (z : IntersectionPiece (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem s d) (b : B) :
    coordinatePieces (grading (J := J) (R := R)) w (product t) _ (product_mem _) d
      (setRestriction (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem hst d z) b =
      setRestriction (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst (d - w b)
        (coordinatePieces (grading (J := J) (R := R)) w (product s) _ (product_mem _) d z b) := by
  apply Subtype.ext
  change localizedMap (product t) (LinearMap.proj b)
      (restriction (product s) (product t)
        (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) z.val) =
    restriction (product s) (product t)
      (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) (localizedMap (product s) (LinearMap.proj b) z.val)
  exact DFunLike.congr_fun (restriction_localizedMap (product s) (product t)
    (coverProduct_dvd (grading (J := J) (R := R)) MvPolynomial.X variable_mem hst) (LinearMap.proj b)) z.val
theorem coordinateCochain_differential (d : ℤ) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      (MvPolynomial.X : J → MvPolynomial J R) variable_mem d q) (b : B) :
    coordinateCochain w d (q + 1)
        (differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem d c) b =
      differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem (d - w b)
        (coordinateCochain w d q c b) := by
  funext t
  change (coordinateIntersection w (tupleSet t) d
    (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      setRestriction (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove)))) b = _
  rw [map_sum]
  simp only [Finset.sum_apply, differential]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  change (-1 : ℤ) ^ k.val • coordinateIntersection w (tupleSet t) d
      (setRestriction (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove))) b = _
  apply congrArg (fun z => (-1 : ℤ) ^ k.val • z)
  exact coordinate_restriction w (tupleSet_comp_subset t k.succAbove) d (c (t ∘ k.succAbove)) b
variable [Fintype J]
theorem free_cech_exact (d : ℤ) (hd : ∀ b, 0 ≤ d - w b) (q : ℕ)
    (c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      (MvPolynomial.X : J → MvPolynomial J R) variable_mem d (q + 1))
    (hc : differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d c = 0) :
    ∃ a : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d q,
      differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem d a = c := by
  have hclosed (b : B) : differential (grading (J := J) (R := R)) (grading (J := J) (R := R)) MvPolynomial.X variable_mem (d - w b)
      (coordinateCochain w d (q + 1) c b) = 0 := by
    rw [← coordinateCochain_differential, hc, map_zero]
    rfl
  have hpr (b : B) := GradedPolynomialCech.nonnegative_polynomial_cech_exact
    (d - w b) (hd b) q (coordinateCochain w d (q + 1) c b) (hclosed b)
  choose p hp using hpr
  obtain ⟨a, ha⟩ := coordinateCochain_surjective (J := J) (R := R) w d q p
  refine ⟨a, ?_⟩
  apply coordinateCochain_injective w d (q + 1)
  funext b
  rw [coordinateCochain_differential, ha, hp]
theorem eventually_free_cech_exact :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ,
      ∀ c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        (MvPolynomial.X : J → MvPolynomial J R) variable_mem n (q + 1),
        differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem n c = 0 →
        ∃ a : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem n q,
          differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) MvPolynomial.X variable_mem n a = c := by
  refine ⟨∑ b, (w b).toNat, ?_⟩
  intro n hn q c hc
  apply free_cech_exact w n ?_ q c hc
  intro b
  have hb : (w b).toNat ≤ ∑ b, (w b).toNat :=
    Finset.single_le_sum (fun b _ => Nat.zero_le ((w b).toNat)) (Finset.mem_univ b)
  have hb' : ((w b).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hb.trans hn
  omega
omit [Fintype J] in
theorem coordinateCochain_augmentation (d : ℤ)
    (m : ShiftedFreeGrading.piece (grading (J := J) (R := R)) w d) (b : B) :
    coordinateCochain w d 0
      (augmentation (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem d m) b =
    augmentation (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem (d - w b) ⟨m.val b, m.property b⟩ := by
  funext t
  apply Subtype.ext
  change coordinateMap (product (tupleSet t)) (fraction (product (tupleSet t)) m.val 0) b =
    fraction (product (tupleSet t)) (m.val b) 0
  exact coordinateMap_fraction _ m.val 0 b
theorem free_augmentation_recovery (d : ℤ) (hd : ∀ b, 0 ≤ d - w b)
    (c : Cochain (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d 0)
    (hc : differential (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
      MvPolynomial.X variable_mem d c = 0) :
    ∃ m : ShiftedFreeGrading.piece (grading (J := J) (R := R)) w d,
      augmentation (grading (J := J) (R := R)) (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w)
        MvPolynomial.X variable_mem d m = c := by
  have hclosed (b : B) : differential (grading (J := J) (R := R)) (grading (J := J) (R := R))
      MvPolynomial.X variable_mem (d - w b) (coordinateCochain w d 0 c b) = 0 := by
    rw [← coordinateCochain_differential, hc, map_zero]
    rfl
  have hrec (b : B) := GradedPolynomialCech.nonnegative_polynomial_augmentation_recovery
    (d - w b) (hd b) (coordinateCochain w d 0 c b) (hclosed b)
  choose m hm using hrec
  refine ⟨⟨fun b => (m b).val, fun b => (m b).property⟩, ?_⟩
  apply coordinateCochain_injective w d 0
  funext b
  rw [coordinateCochain_augmentation]
  exact hm b
end
end PiExponent.GradedFreeCech
end OAI
end

-- 810 · GradedSerreStep
section
namespace OAI
namespace PiExponent.GradedSerreStep
noncomputable section
open PiExponent.GradedCech PiExponent.GradedPolynomialLaurent
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {J R M σM : Type*} [Fintype J] [DecidableEq J] [CommRing R]
  [IsNoetherianRing R] [AddCommGroup M] [Module (MvPolynomial J R) M]
  [Module.Finite (MvPolynomial J R) M] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓜 : ℤ → σM) [DirectSum.Decomposition 𝓜]
  [SetLike.GradedSMul (grading (J := J) (R := R)) 𝓜]
public def HasPrimitive (d : ℤ) (q : ℕ) : Prop :=
  ∀ c : Cochain (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d (q + 1),
    differential (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d c = 0 →
    ∃ b : Cochain (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d q,
      differential (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d b = c
public def HasRecovery (d : ℤ) : Prop :=
  ∀ c : Cochain (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d 0,
    differential (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d c = 0 →
    ∃ m : 𝓜 d, augmentation (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem d m = c
omit [IsNoetherianRing R] in
theorem exists_syzygy_eventual_step :
    ∃ (rank : ℕ) (w : Fin rank → ℤ) (g : (Fin rank → MvPolynomial J R) →ₗ[MvPolynomial J R] M),
      ∃ (hg : ∀ d z, g (DirectSum.decompose (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) z d :
          Fin rank → MvPolynomial J R) = (DirectSum.decompose 𝓜 (g z) d : M)),
        Function.Surjective g ∧
        let hK := GradedSerre.kernel_homogeneous (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) 𝓜 g hg
        let 𝓚 := HomogeneousSubmoduleGrading.piece (ShiftedFreeGrading.piece (grading (J := J) (R := R)) w) g.ker hK
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          (HasPrimitive (J := J) (R := R) 𝓚 n 0 → HasRecovery (J := J) (R := R) 𝓜 n) ∧
          ∀ q : ℕ, HasPrimitive (J := J) (R := R) 𝓚 n (q + 1) → HasPrimitive (J := J) (R := R) 𝓜 n q := by
  obtain ⟨rank, w, g, hrange, hg⟩ := GradedSerre.exists_graded_free_map
    (grading (J := J) (R := R)) 𝓜 (⊤ : Submodule (MvPolynomial J R) M)
    (fun _ _ _ => trivial) Module.Finite.fg_top
  have hsurj : Function.Surjective g := LinearMap.range_eq_top.mp hrange
  refine ⟨rank, w, g, hg, hsurj, ?_⟩
  let 𝓕 := ShiftedFreeGrading.piece (grading (J := J) (R := R)) w
  let hK := GradedSerre.kernel_homogeneous 𝓕 𝓜 g hg
  let 𝓚 := HomogeneousSubmoduleGrading.piece 𝓕 g.ker hK
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (HasPrimitive (J := J) (R := R) 𝓚 n 0 → HasRecovery (J := J) (R := R) 𝓜 n) ∧
    ∀ q : ℕ, HasPrimitive (J := J) (R := R) 𝓚 n (q + 1) → HasPrimitive (J := J) (R := R) 𝓜 n q
  refine ⟨∑ b, (w b).toNat, ?_⟩
  intro n hn
  have hdeg (b : Fin rank) : 0 ≤ (n : ℤ) - w b := by
    have hb : (w b).toNat ≤ ∑ b, (w b).toNat :=
      Finset.single_le_sum (fun b _ => Nat.zero_le ((w b).toNat)) (Finset.mem_univ b)
    have hb' : ((w b).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hb.trans hn
    omega
  have hf : ∀ d z, g.ker.subtype (DirectSum.decompose 𝓚 z d : g.ker) =
      (DirectSum.decompose 𝓕 (g.ker.subtype z) d : Fin rank → MvPolynomial J R) :=
    HomogeneousSubmoduleGrading.subtype_degree_compatible 𝓕 g.ker hK
  constructor
  · intro hk
    exact GradedCechExactness.augmentation_recovery_of_shortExact
      (grading (J := J) (R := R)) 𝓚 𝓕 𝓜 MvPolynomial.X variable_mem
      g.ker.subtype g hf hg Subtype.val_injective (LinearMap.exact_subtype_ker_map g) hsurj n
      (GradedFreeCech.free_augmentation_recovery w n hdeg) hk
  · intro q hk
    exact GradedCechExactness.primitives_of_shortExact
      (grading (J := J) (R := R)) 𝓚 𝓕 𝓜 MvPolynomial.X variable_mem
      g.ker.subtype g hf hg Subtype.val_injective (LinearMap.exact_subtype_ker_map g) hsurj n q
      (GradedFreeCech.free_cech_exact w n hdeg q) hk
end
end PiExponent.GradedSerreStep
end OAI
end

-- 811 · GradedSerreVanishing
section
namespace OAI
namespace PiExponent.GradedSerreVanishing
noncomputable section
open PiExponent.GradedCech PiExponent.GradedPolynomialLaurent PiExponent.GradedSerreStep
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
universe u
variable {J R : Type u} [Fintype J] [DecidableEq J] [CommRing R] [IsNoetherianRing R]
theorem eventually_hasPrimitive_aux (depth : ℕ) :
    ∀ {M σM : Type u} [AddCommGroup M] [Module (MvPolynomial J R) M]
      [Module.Finite (MvPolynomial J R) M] [SetLike σM M] [AddSubgroupClass σM M]
      (𝓜 : ℤ → σM) [DirectSum.Decomposition 𝓜]
      [SetLike.GradedSMul (grading (J := J) (R := R)) 𝓜]
      (q : ℕ), Fintype.card J ≤ q + 1 + depth →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasPrimitive (J := J) (R := R) 𝓜 n q := by
  induction depth with
  | zero =>
      intro M σM _ _ _ _ _ 𝓜 _ _ q hq
      refine ⟨0, ?_⟩
      intro n _ c hc
      exact GradedCechBound.primitives (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem
        n (by omega) c hc
  | succ depth ih =>
      intro M σM _ _ _ _ _ 𝓜 _ _ q hq
      obtain ⟨rank, w, g, hg, hsurj, N, hstep⟩ := exists_syzygy_eventual_step (J := J) (R := R) 𝓜
      let 𝓕 := ShiftedFreeGrading.piece (grading (J := J) (R := R)) w
      let hK := GradedSerre.kernel_homogeneous 𝓕 𝓜 g hg
      let 𝓚 := HomogeneousSubmoduleGrading.piece 𝓕 g.ker hK
      obtain ⟨N₁, h₁⟩ := ih 𝓚 (q + 1) (by omega)
      refine ⟨max N N₁, ?_⟩
      intro n hn
      exact (hstep n ((le_max_left _ _).trans hn)).2 q
        (h₁ n ((le_max_right _ _).trans hn))
variable {M σM : Type u} [AddCommGroup M] [Module (MvPolynomial J R) M]
  [Module.Finite (MvPolynomial J R) M] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓜 : ℤ → σM) [DirectSum.Decomposition 𝓜]
  [SetLike.GradedSMul (grading (J := J) (R := R)) 𝓜]
theorem eventually_hasPrimitive (q : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasPrimitive (J := J) (R := R) 𝓜 n q :=
  eventually_hasPrimitive_aux (Fintype.card J) 𝓜 q (by omega)
theorem eventually_all_positive :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, HasPrimitive (J := J) (R := R) 𝓜 n q := by
  classical
  have hq (q : Fin (Fintype.card J)) := eventually_hasPrimitive (J := J) (R := R) 𝓜 q.val
  choose N hN using hq
  refine ⟨∑ q, N q, ?_⟩
  intro n hn q c hc
  by_cases hbound : Fintype.card J ≤ q + 1
  · exact GradedCechBound.primitives (grading (J := J) (R := R)) 𝓜 MvPolynomial.X variable_mem
      n hbound c hc
  · have hq' : q < Fintype.card J := by omega
    have hNq : N ⟨q, hq'⟩ ≤ ∑ q, N q :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (Finset.mem_univ (⟨q, hq'⟩ : Fin (Fintype.card J)))
    exact hN ⟨q, hq'⟩ n (hNq.trans hn) c hc
theorem eventually_augmentation_recovery :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasRecovery (J := J) (R := R) 𝓜 n := by
  obtain ⟨rank, w, g, hg, hsurj, N, hstep⟩ := exists_syzygy_eventual_step (J := J) (R := R) 𝓜
  let 𝓕 := ShiftedFreeGrading.piece (grading (J := J) (R := R)) w
  let hK := GradedSerre.kernel_homogeneous 𝓕 𝓜 g hg
  let 𝓚 := HomogeneousSubmoduleGrading.piece 𝓕 g.ker hK
  obtain ⟨N₁, h₁⟩ := eventually_hasPrimitive (J := J) (R := R) 𝓚 0
  refine ⟨max N N₁, ?_⟩
  intro n hn
  exact (hstep n ((le_max_left _ _).trans hn)).1 (h₁ n ((le_max_right _ _).trans hn))
end
end PiExponent.GradedSerreVanishing
end OAI
end

-- 812 · ReesCechInjectivity
section
namespace OAI
namespace PiExponent.ReesCechInjectivity
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [IsNoetherianRing R]
theorem exists_ideal_power_annihilating (I : Ideal R) (a : J → R)
    (ha : Ideal.span (Set.range a) = I) (x : R)
    (hx : ∀ j, ∃ k : ℕ, a j ^ k * x = 0) :
    ∃ k : ℕ, ∀ b ∈ I ^ k, b * x = 0 := by
  let A : Ideal R := (Ideal.span {x}).annihilator
  have hIA : I ≤ A.radical := by
    rw [← ha]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hx j
    apply Ideal.mem_radical_iff.mpr
    refine ⟨k, ?_⟩
    change a j ^ k ∈ (Submodule.span R {x}).annihilator
    simpa only [Submodule.mem_annihilator_span_singleton, smul_eq_mul] using hk
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIA (IsNoetherian.noetherian I)
  refine ⟨k, ?_⟩
  intro b hb
  have h := hk hb
  change b ∈ (Submodule.span R {x}).annihilator at h
  simpa only [Submodule.mem_annihilator_span_singleton, smul_eq_mul] using h
variable [Fintype J] [DecidableEq J] (I : Ideal R) (a : J → I)
theorem eventually_augmentation_injective
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Injective
      (augmentation (grading (J := J) (R := R)) (integerPiece I) MvPolynomial.X variable_mem n) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨N, hN⟩ := ReesPushdown.eventually_no_power_torsion I
  refine ⟨N, ?_⟩
  intro n hn z w hzw
  have hzero : augmentation (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem n (z - w) = 0 := by
    rw [map_sub, hzw, sub_self]
  let m : reesAlgebra I := (z - w).val
  let x : R := ((m : reesAlgebra I) : Polynomial R).coeff n
  have hm : m ∈ piece I n := (z - w).property
  have heval : evaluation I m = x := evaluation_piece I ⟨m, hm⟩
  have hx : x ∈ I ^ n := m.property n
  have hloc (j : J) : ∃ k : ℕ, (a j).val ^ k * x = 0 := by
    have ht := congrArg Subtype.val (congrFun hzero (fun _ : Fin 1 => j))
    change fraction (coverProduct MvPolynomial.X (tupleSet (fun _ : Fin 1 => j))) m 0 = 0 at ht
    have htuple : tupleSet (fun _ : Fin 1 => j) = {j} := by
      ext k
      simp [tupleSet, eq_comm]
    obtain ⟨k, hk⟩ := (fraction_eq_zero
      (coverProduct MvPolynomial.X (tupleSet (fun _ : Fin 1 => j))) m 0).mp ht
    have hprod : coverProduct (MvPolynomial.X : J → MvPolynomial J R)
        (tupleSet (fun _ : Fin 1 => j)) = MvPolynomial.X j := by
      rw [htuple, coverProduct, Finset.prod_singleton]
    rw [hprod] at hk
    refine ⟨k, ?_⟩
    have h := congrArg (evaluation I) hk
    change evaluation I (presentation I a (MvPolynomial.X j ^ k) * m) = evaluation I 0 at h
    simpa only [map_mul, map_pow, presentation_X, evaluation_generator, heval, map_zero] using h
  have hxzero : x = 0 := hN n hn x hx (exists_ideal_power_annihilating I
    (fun j => (a j).val) ha x hloc)
  apply Subtype.ext
  apply sub_eq_zero.mp
  change m = 0
  apply Subtype.ext
  rw [(mem_piece I n m).mp hm]
  change Polynomial.monomial n x = 0
  rw [hxzero, map_zero]
end
end PiExponent.ReesCechInjectivity
end OAI
end

-- 813 · ReesCechRecovery
section
namespace OAI
namespace PiExponent.ReesCechRecovery
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
universe u
variable {R J : Type u} [CommRing R] [IsNoetherianRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
theorem eventually_ordinary_power_recovery
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ q : ℕ, GradedSerreStep.HasPrimitive (J := J) (R := R) (integerPiece I) n q) ∧
      (∀ c : Cochain (grading (J := J) (R := R)) (integerPiece I)
          MvPolynomial.X variable_mem n 0,
        differential (grading (J := J) (R := R)) (integerPiece I)
          MvPolynomial.X variable_mem n c = 0 →
        ∃! z : ↥(I ^ n : Ideal R),
          augmentation (grading (J := J) (R := R)) (integerPiece I)
            MvPolynomial.X variable_mem n (ordinaryPowerEquivIntegerPiece I n z) = c) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  let : Module.Finite (MvPolynomial J R) (reesAlgebra I) := finite_presented_module I a ha
  obtain ⟨N₁, h₁⟩ := GradedSerreVanishing.eventually_all_positive (J := J) (R := R)
    (integerPiece I)
  obtain ⟨N₂, h₂⟩ := GradedSerreVanishing.eventually_augmentation_recovery (J := J) (R := R)
    (integerPiece I)
  obtain ⟨N₃, h₃⟩ := ReesCechInjectivity.eventually_augmentation_injective I a ha
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine ⟨h₁ n hn₁, ?_⟩
  intro c hc
  obtain ⟨m, hm⟩ := h₂ n hn₂ c hc
  refine ⟨(ordinaryPowerEquivIntegerPiece I n).symm m, ?_, ?_⟩
  · simpa only [AddEquiv.apply_symm_apply] using hm
  · intro z hz
    apply (ordinaryPowerEquivIntegerPiece I n).injective
    rw [AddEquiv.apply_symm_apply]
    exact h₃ n hn₃ (hz.trans hm.symm)
end
end PiExponent.ReesCechRecovery
end OAI
end

-- 814 · ReesCohomologySetup
section
namespace OAI
namespace PiExponent.ReesCohomologySetup
noncomputable section
open AlgebraicGeometry PiExponentSeshadri.ReesGrading
variable {R : Type} [CommRing R] (I : Ideal R)
public instance [IsNoetherianRing R] : IsNoetherian (affineBlowup I) := by
  let : CompactSpace (affineBlowup I) :=
    QuasiCompact.compactSpace_of_compactSpace (projection I)
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (projection I) }
theorem exceptionalPower_isQuasicoherent (n : ℕ) :
    ((exceptionalLineBundle I).pow n).sheaf.IsQuasicoherent :=
  GeometrySupport.LineBundleCoherent.modulePow_isQuasicoherent (exceptionalLineBundle I) n
end
end PiExponent.ReesCohomologySetup
end OAI
end

-- 815 · ExceptionalTypedRestriction
section
namespace OAI
namespace PiExponent.ExceptionalRepresentedTypes
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.IdealPullback
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {Y : Scheme}
variable (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
  (θ : A →+* B) (h : (Spec.map (CommRingCat.ofHom θ) ≫ j) = j')
public def restrictSections (L : LineBundle Y) (n : ℕ) :
    Sections j L n →+ Sections j' L n where
  toFun b := freeOpenMap Y.ringCatSheaf
    (homOfLE (ExceptionalAffineChart.opensRange_le j j' θ h)) ≫ b
  map_zero' := Limits.HasZeroMorphisms.comp_zero (C := Y.Modules) _ _
  map_add' b c := Preadditive.comp_add _ _ _ _ b c
theorem restrictSections_apply (L : LineBundle Y) (n : ℕ) (b : Sections j L n) :
    restrictSections j j' θ h L n b =
      freeOpenMap Y.ringCatSheaf
        (homOfLE (ExceptionalAffineChart.opensRange_le j j' θ h)) ≫ b := rfl
variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (φ : R →+* A) (hf : (j ≫ f) = Spec.map (CommRingCat.ofHom φ))
  (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
  (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
  (e : Frame j L)
  (φ' : R →+* B) (hf' : (j' ≫ f) = Spec.map (CommRingCat.ofHom φ'))
  (e' : Frame j' L)
theorem representedSectionsTyped_restrict (n : ℕ) (b : Sections j L n) :
    (representedSectionsTyped I f j' φ' hf' L ι hL e' n
      (restrictSections j j' θ h L n b)).val =
      θ (representedSectionsTyped I f j φ hf L ι hL e n b).val := by
  rw [representedSectionsTyped_apply, representedSectionsTyped_apply]
  exact ExceptionalAffineChart.representedSectionsEquiv_restrict
    I f j φ hf L ι hL e j' θ h φ' hf' e' n b
end
end PiExponent.ExceptionalRepresentedTypes
end OAI
end

-- 816 · ExceptionalTypedTransportNaturality
section
namespace OAI
namespace PiExponent.ExceptionalRepresentedTypes
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
variable {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
variable (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
  (θ : A →+* B) (hchart : (Spec.map (CommRingCat.ofHom θ) ≫ j) = j')
theorem transportSections_restrict (L : LineBundle Y) (n : ℕ)
    {U V : Y.Opens} (hU : j.opensRange = U) (hV : j'.opensRange = V)
    (hVU : V ≤ U) (b : freeOpen Y.ringCatSheaf U ⟶ (L.pow n).sheaf) :
    transportSections j' L n hV (freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ b) =
      restrictSections j j' θ hchart L n (transportSections j L n hU b) := by
  subst U V
  simp [transportSections, restrictSections, freeOpenMap]
  change (𝟙 _ ≫ (freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ b)) =
    freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ (𝟙 _ ≫ b)
  exact (Category.id_comp _).trans
    (congrArg (fun c => freeOpenMap Y.ringCatSheaf (homOfLE hVU) ≫ c)
      (Category.id_comp b).symm)
end
end PiExponent.ExceptionalRepresentedTypes
end OAI
end

-- 817 · ReesProductRestriction
section
namespace OAI
namespace PiExponent.ReesProductRestriction
noncomputable section
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedLocalizationExact PiExponent.GradedCech
open PiExponent.ReesLocalizedIntersections PiExponent.ReesProductChart PiExponent.ReesProductPower
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
omit [Fintype J] in
theorem productGenerator_factor {s t : Finset J} (hst : s ⊆ t) :
    productGenerator I a t = productGenerator I a s * productGenerator I a (t \ s) := by
  simp only [productGenerator_eq_prod]
  exact (Finset.prod_sdiff hst).symm.trans (mul_comm _ _)
omit [Fintype J] in
theorem coefficientProduct_factor {s t : Finset J} (hst : s ⊆ t) :
    coefficientProduct I a t = coefficientProduct I a s * coefficientProduct I a (t \ s) := by
  exact (Finset.prod_sdiff hst).symm.trans (mul_comm _ _)
public def chartRestriction {s t : Finset J} (hst : s ⊆ t) : Chart I a s →+* Chart I a t :=
  HomogeneousLocalization.awayMap (piece I) (productGenerator_mem I a (t \ s))
    (productGenerator_factor I a hst)
theorem chartRestriction_base {s t : Finset J} (hst : s ⊆ t) (r : R) :
    chartRestriction I a hst (ReesProductChart.chartBase I a s r) =
      ReesProductChart.chartBase I a t r :=
  HomogeneousLocalization.awayMap_fromZeroRingHom _ _ _ _
omit [Fintype J] [DecidableEq J] in
theorem chartMap_mk_homogeneous (s : Finset J) {d : ℕ}
    (hgen : productGenerator I a s ∈ piece I d) (k : ℕ) (m : reesAlgebra I)
    (hm : m ∈ piece I (k • d)) :
    ReesProductChart.chartMap I a s (HomogeneousLocalization.Away.mk (piece I) hgen k m hm) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) (evaluation I m)
        (powerDenominator (coefficientProduct I a s) k) := by
  simp only [ReesProductChart.chartMap, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simp only [map_pow, evaluation_productGenerator, powerDenominator_val]
omit [Fintype J] in
theorem coefficientRestriction_fraction {s t : Finset J} (hst : s ⊆ t) (r : R) (k : ℕ) :
    coefficientRestriction I a hst
      (IsLocalization.mk' (Localization.Away (coefficientProduct I a s)) r
        (powerDenominator (coefficientProduct I a s) k)) =
      IsLocalization.mk' (Localization.Away (coefficientProduct I a t))
        (r * coefficientProduct I a (t \ s) ^ k)
        (powerDenominator (coefficientProduct I a t) k) := by
  have hu : IsUnit (algebraMap R (Localization.Away (coefficientProduct I a t))
      (coefficientProduct I a s)) :=
    IsLocalization.Away.isUnit_of_dvd (coefficientProduct I a t)
      ⟨coefficientProduct I a (t \ s), coefficientProduct_factor I a hst⟩
  apply (hu.pow k).mul_right_injective
  calc
    _ = algebraMap R (Localization.Away (coefficientProduct I a t)) r := by
      have h := congrArg (coefficientRestriction I a hst)
        (IsLocalization.mk'_spec' (Localization.Away (coefficientProduct I a s)) r
          (powerDenominator (coefficientProduct I a s) k))
      simpa only [map_mul, coefficientRestriction_algebraMap, powerDenominator_val, map_pow] using h
    _ = _ := by
      rw [← map_pow]
      dsimp only
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
      symm
      apply IsLocalization.mk'_eq_iff_eq_mul.mpr
      rw [← map_mul]
      congr 1
      change coefficientProduct I a s ^ k * (r * coefficientProduct I a (t \ s) ^ k) =
        r * coefficientProduct I a t ^ k
      rw [coefficientProduct_factor I a hst, mul_pow]
      ring
theorem chartMap_restriction {s t : Finset J} (hst : s ⊆ t) (q : Chart I a s) :
    ReesProductChart.chartMap I a t (chartRestriction I a hst q) =
      coefficientRestriction I a hst (ReesProductChart.chartMap I a s q) := by
  obtain ⟨k, m, hm, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (piece I)
    (productGenerator_mem I a s) q
  rw [chartRestriction, HomogeneousLocalization.awayMap_mk, chartMap_mk_homogeneous,
    ReesProductChart.chartMap_mk, coefficientRestriction_fraction,
    map_mul, (evaluation I).map_pow, evaluation_productGenerator]
theorem chartRestriction_power_mem {s t : Finset J} (hst : s ⊆ t) (n : ℕ)
    (q : ↥((I ^ n).map (ReesProductChart.chartBase I a s))) :
    chartRestriction I a hst q.val ∈ (I ^ n).map (ReesProductChart.chartBase I a t) := by
  have hmap : ((I ^ n).map (ReesProductChart.chartBase I a s)).map (chartRestriction I a hst) =
      (I ^ n).map (ReesProductChart.chartBase I a t) := by
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact chartRestriction_base I a hst r
  rw [← hmap]
  exact Ideal.mem_map_of_mem _ q.property
public def chartPowerRestriction {s t : Finset J} (hst : s ⊆ t) (n : ℕ) :
    ↥((I ^ n).map (ReesProductChart.chartBase I a s)) →+
      ↥((I ^ n).map (ReesProductChart.chartBase I a t)) where
  toFun q := ⟨chartRestriction I a hst q.val, chartRestriction_power_mem I a hst n q⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
theorem chartPowerMap_restriction {s t : Finset J} {j k : J}
    (hj : j ∈ s) (hk : k ∈ t) (hst : s ⊆ t) (n : ℕ) (z : Piece I a s n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    chartPowerMap I a hk n (setRestriction (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem hst n z) =
      chartPowerRestriction I a hst n (chartPowerMap I a hj n z) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply Subtype.ext
  apply ReesProductChart.chartMap_injective I a t
  change ReesProductChart.chartMap I a t _ =
    ReesProductChart.chartMap I a t (chartRestriction I a hst (chartPowerMap I a hj n z).val)
  rw [chartPowerMap_evaluation I a hk, chartMap_restriction, chartPowerMap_evaluation I a hj,
    pieceEvaluation_restriction]
end
end PiExponent.ReesProductRestriction
end OAI
end

-- 818 · ReesProductSchemeRestriction
section
namespace OAI
namespace PiExponent.ReesProductSchemeRestriction
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.ReesGrading
open PiExponent.ReesProductChart PiExponent.ReesProductRestriction
open PiExponent.ReesProductPowerSections
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
theorem chartRestriction_chartMorphism {s t : Finset J} (hs : s.Nonempty)
    (ht : t.Nonempty) (hst : s ⊆ t) :
    (Spec.map (CommRingCat.ofHom (chartRestriction I a hst)) ≫ chartMorphism I a hs) =
      chartMorphism I a ht := by
  have h := Proj.SpecMap_awayMap_awayι (piece I)
    (productGenerator_mem I a s) (Finset.card_pos.mpr hs)
    (productGenerator_mem I a (t \ s)) (productGenerator_factor I a hst)
  rw [chartMorphism_eq, chartMorphism_eq]
  unfold chartRestriction
  simpa only [Proj.awayι, Proj.basicOpenIsoSpec, affineBlowup] using h
end
end PiExponent.ReesProductSchemeRestriction
end OAI
end

-- 819 · ReesFixedRestriction
section
namespace OAI
namespace PiExponent.ReesFrozenChart
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.ReesGrading PiExponent.ReesProductChart
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
public def restriction {s t : Finset J} (hst : s ⊆ t) : coordinateRing I a s →+* coordinateRing I a t :=
  (coordinateEquiv I a t).symm.toRingHom.comp
    ((ReesProductRestriction.chartRestriction I a hst).comp (coordinateEquiv I a s).toRingHom)
theorem restriction_base {s t : Finset J} (hst : s ⊆ t) (r : R) :
    restriction I a hst (base I a s r) = base I a t r := by
  simp only [restriction, base, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  change (coordinateEquiv I a t).symm
      (ReesProductRestriction.chartRestriction I a hst
        ((coordinateEquiv I a s)
          ((coordinateEquiv I a s).symm (ReesProductChart.chartBase I a s r)))) =
    (coordinateEquiv I a t).symm (ReesProductChart.chartBase I a t r)
  rw [RingEquiv.apply_symm_apply, ReesProductRestriction.chartRestriction_base]
theorem restriction_chart {s t : Finset J} (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) :
    (Spec.map (CommRingCat.ofHom (restriction I a hst)) ≫ chart I a hs) = chart I a ht := by
  have he : (restriction I a hst).comp (coordinateEquiv I a s).symm.toRingHom =
      (coordinateEquiv I a t).symm.toRingHom.comp (ReesProductRestriction.chartRestriction I a hst) := by
    apply RingHom.ext
    intro z
    simp only [restriction, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  have heCat :
      ((CommRingCat.ofHom (coordinateEquiv I a s).symm.toRingHom :
        CommRingCat.of (Chart I a s) ⟶ coordinateRing I a s) ≫
        CommRingCat.ofHom (restriction I a hst)) =
      (CommRingCat.ofHom (ReesProductRestriction.chartRestriction I a hst) :
        CommRingCat.of (Chart I a s) ⟶ CommRingCat.of (Chart I a t)) ≫
        CommRingCat.ofHom (coordinateEquiv I a t).symm.toRingHom :=
    congrArg (fun f : Chart I a s →+* coordinateRing I a t => CommRingCat.ofHom f) he
  rw [chart, ← Category.assoc, ← Spec.map_comp]
  erw [heCat]
  rw [Spec.map_comp, Category.assoc,
    ReesProductSchemeRestriction.chartRestriction_chartMorphism I a hs ht hst]
  rfl
end
end PiExponent.ReesFrozenChart
end OAI
end

-- 820 · ReesFixedPowerRestriction
section
namespace OAI
namespace PiExponent.ReesFrozenPower
noncomputable section
open PiExponent.ReesFrozenChart
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
theorem pieceEquiv_restriction {s t : Finset J} {p r : J} (hp : p ∈ s) (hr : r ∈ t)
    (hst : s ⊆ t) (n : ℕ) (z : ReesLocalizedIntersections.Piece I a s n) :
    letI := ReesPolynomialPresentation.presentationAlgebra I a
    letI := ReesGradedModule.gradedScalarAction I a
    (pieceEquiv I a hr n (GradedCech.setRestriction
      (GradedPolynomialLaurent.grading (J := J) (R := R)) (ReesGradedModule.integerPiece I)
      MvPolynomial.X GradedPolynomialLaurent.variable_mem hst n z)).val =
      restriction I a hst (pieceEquiv I a hp n z).val := by
  let := ReesPolynomialPresentation.presentationAlgebra I a
  let := ReesGradedModule.gradedScalarAction I a
  apply (coordinateEquiv I a t).injective
  rw [coordinate_pieceEquiv, ReesProductRestriction.chartPowerMap_restriction I a hp hr hst n]
  change ReesProductRestriction.chartRestriction I a hst
    (ReesProductPower.chartPowerMap I a hp n z).val = _
  simp only [restriction, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  rw [coordinate_pieceEquiv]
end
end PiExponent.ReesFrozenPower
end OAI
end

-- 821 · AddEquivSignedSum
section
namespace OAI
namespace PiExponent.AddEquivSignedSum
open scoped BigOperators
theorem map_signed_sum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (E : A ≃+ B) (q : ℕ) (f : Fin (q+2) → A) :
    E (∑ k, (-1 : ℤ)^k.val • f k) = ∑ k, (-1 : ℤ)^k.val • E (f k) := by
  simp only [map_sum, map_zsmul]
theorem map_signed_sum_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (E : A ≃+ B) (q : ℕ) (f : Fin (q+2) → A) (g : Fin (q+2) → B)
    (h : ∀ k, E (f k) = g k) :
    E (∑ k, (-1 : ℤ)^k.val • f k) = ∑ k, (-1 : ℤ)^k.val • g k := by
  rw [map_signed_sum]
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun z => (-1 : ℤ)^k.val • z) (h k))
end PiExponent.AddEquivSignedSum
end OAI
end

-- 822 · ReesSheafCechNaturality
section
namespace OAI
namespace PiExponent.ReesSheafCechNaturality
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponent.GeometrySupport
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
open PiExponent.ReesSheafCechBase PiExponent.ReesFrozenChart
open PiExponent.ReesFrozenPower
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
private abbrev chartMap_m822 {s : Finset J} (hs : s.Nonempty) :
    Spec (CommRingCat.of (coordinateRing I a s)) ⟶ affineBlowup I :=
  chart I a hs
private local instance frozenChartOpenImmersion {s : Finset J} (hs : s.Nonempty) :
    IsOpenImmersion (chartMap_m822 I a hs) :=
  ReesFrozenChart.instIsOpenImmersionChart I a hs
private abbrev schemeFreeOpen_m822 (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
theorem chartOpen_le {s t : Finset J} (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) :
    (chartOpen I a ht).1 ≤ (chartOpen I a hs).1 :=
  ExceptionalAffineChart.opensRange_le (chartMap_m822 I a hs) (chartMap_m822 I a ht)
    (restriction I a hst)
    (ReesFrozenChart.restriction_chart I a hs ht hst)
theorem chartHomEquiv_restrict {s t : Finset J} (hs : s.Nonempty) (ht : t.Nonempty)
    {p r : J} (hp : p ∈ s) (hr : r ∈ t) (hst : s ⊆ t) (n : ℕ)
    (b : ExceptionalRepresentedTypes.Sections (chartMap_m822 I a hs) (exceptionalLineBundle I) n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    chartHomEquiv I a ht hr n
      (ExceptionalRepresentedTypes.restrictSections (chartMap_m822 I a hs) (chartMap_m822 I a ht)
        (restriction I a hst) (restriction_chart I a hs ht hst)
        (exceptionalLineBundle I) n b) =
      GradedCech.setRestriction (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem hst n (chartHomEquiv I a hs hp n b) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  apply (pieceEquiv I a hr n).injective
  apply Subtype.ext
  rw [chartHomEquiv_pieceEquiv, pieceEquiv_restriction I a hp hr hst n,
    chartHomEquiv_pieceEquiv]
  exact ExceptionalRepresentedTypes.representedSectionsTyped_restrict
    (chartMap_m822 I a hs) (chartMap_m822 I a ht) (restriction I a hst)
    (restriction_chart I a hs ht hst) I (projection I)
    (base I a s) (chart_projection I a hs) (exceptionalLineBundle I)
    (exceptionalInclusion I) (exceptional_presents I) (chartFrameTyped I a hs hp)
    (base I a t) (chart_projection I a ht) (chartFrameTyped I a ht hr) n b
theorem tupleHomEquiv_restrict (n q : ℕ) (t : Fin (q + 2) → J) (k : Fin (q + 2))
    (b : schemeFreeOpen_m822 (affineBlowup I)
      (CechHigher.intersection (opens I a) (t ∘ k.succAbove)) ⟶ exceptionalPower I n) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    tupleHomEquiv I a n (q+1) t
      (CechOne.restrictHom _ (CechHigher.faceLE (opens I a) t k) b) =
      GradedCech.setRestriction (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) n
        (tupleHomEquiv I a n q (t ∘ k.succAbove) b) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  change chartHomEquiv I a _ _ n
    (ExceptionalRepresentedTypes.transportSections
      (chartMap_m822 I a (tuple_nonempty (q+1) t)) (exceptionalLineBundle I) n
      (tupleOpen_eq I a (q+1) t)
      (freeOpenMap _ (homOfLE (CechHigher.faceLE (opens I a) t k)) ≫ b)) = _
  rw [ExceptionalRepresentedTypes.transportSections_restrict
    (chartMap_m822 I a (tuple_nonempty q (t ∘ k.succAbove)))
    (chartMap_m822 I a (tuple_nonempty (q+1) t))
    (restriction I a (tupleSet_comp_subset t k.succAbove))
    (restriction_chart I a (tuple_nonempty q (t ∘ k.succAbove))
      (tuple_nonempty (q+1) t) (tupleSet_comp_subset t k.succAbove))
    (exceptionalLineBundle I) n
    (tupleOpen_eq I a q (t ∘ k.succAbove)) (tupleOpen_eq I a (q+1) t)
    (CechHigher.faceLE (opens I a) t k) b]
  exact chartHomEquiv_restrict I a (tuple_nonempty q (t ∘ k.succAbove))
    (tuple_nonempty (q+1) t) (tuple_mem q (t ∘ k.succAbove) 0)
    (tuple_mem (q+1) t 0) (tupleSet_comp_subset t k.succAbove) n _
theorem cochainEquiv_differential (n q : ℕ)
    (c : CechHigher.Cochain (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    cochainEquiv I a n (q+1) (CechHigher.differential _ (opens I a) (exceptionalPower I n) c) =
      GradedCech.differential (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem n (cochainEquiv I a n q c) := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  funext t
  let : AddCommGroup (ReesLocalizedIntersections.Piece I a (tupleSet t) n) :=
    AddSubgroup.toAddCommGroup _
  let : AddCommGroup
      (freeOpen (affineBlowup I).ringCatSheaf (CechHigher.intersection (opens I a) t) ⟶
        exceptionalPower I n) :=
    Preadditive.homGroup (C := (affineBlowup I).Modules) _ _
  change tupleHomEquiv I a n (q+1) t
    (∑ k : Fin (q+2), (-1 : ℤ)^k.val •
      CechOne.restrictHom _ (CechHigher.faceLE (opens I a) t k) (c (t ∘ k.succAbove))) = _
  exact AddEquivSignedSum.map_signed_sum_eq
    (A := (schemeFreeOpen_m822 (affineBlowup I)
      (CechHigher.intersection (opens I a) t) ⟶ exceptionalPower I n))
    (B := ReesLocalizedIntersections.Piece I a (tupleSet t) n)
    (tupleHomEquiv I a n (q+1) t) q
    (fun k => CechOne.restrictHom _ (CechHigher.faceLE (opens I a) t k)
      (c (t ∘ k.succAbove)))
    (fun k => GradedCech.setRestriction (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem (tupleSet_comp_subset t k.succAbove) n
      (tupleHomEquiv I a n q (t ∘ k.succAbove) (c (t ∘ k.succAbove))))
    (fun k => tupleHomEquiv_restrict I a n q t k (c (t ∘ k.succAbove)))
end
end PiExponent.ReesSheafCechNaturality
end OAI
end

-- 823 · ReesSheafCechRecovery
section
namespace OAI
namespace PiExponent.ReesSheafCechRecovery
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponent.GeometrySupport PiExponent.ReesSheafCechBase PiExponent.ReesSheafCechNaturality
open PiExponent.ReesGradedModule PiExponent.ReesPolynomialPresentation
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
noncomputable local instance {R M σ : Type*} [CommSemiring R] (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
noncomputable local instance (priority := 1001) {α : Type*} [inst : AddCommGroup α] : AddCommMonoid α := inst.toAddCommMonoid
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
private abbrev schemeFreeOpen_m823 (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
private local instance cochainAddCommGroup (n q : ℕ) :
    AddCommGroup
      (CechHigher.Cochain (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q) :=
  inferInstanceAs (AddCommGroup (∀ t : Fin (q + 1) → J,
    schemeFreeOpen_m823 (affineBlowup I) (CechHigher.intersection (opens I a) t) ⟶
      exceptionalPower I n))
public def gradedCycles (n q : ℕ) :
    letI := presentationAlgebra I a
    letI := gradedScalarAction I a
    AddSubgroup (GradedCech.Cochain (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem n q) := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact (GradedCech.differentialHom (grading (J := J) (R := R)) (integerPiece I)
    MvPolynomial.X variable_mem n q).ker
public instance gradedCyclesGroup (n q : ℕ) : AddCommGroup (gradedCycles I a n q) :=
  AddSubgroup.toAddCommGroup _
public noncomputable abbrev groupAddZero {A : Type*} (G : AddCommGroup A) : AddZero A := by
  letI := G
  infer_instance
public noncomputable abbrev groupAddZeroClass {A : Type*} (G : AddCommGroup A) : AddZeroClass A := by
  letI := G
  infer_instance
public instance (priority := 2000) gradedCyclesAddZero (n q : ℕ) : AddZero (gradedCycles I a n q) :=
  groupAddZero (gradedCyclesGroup I a n q)
public instance (priority := 2000) gradedCyclesAddZeroClass (n q : ℕ) :
    AddZeroClass (gradedCycles I a n q) :=
  groupAddZeroClass (gradedCyclesGroup I a n q)
public def cyclesEquiv (n q : ℕ) :
    CechZeroAdditive.cycles (affineBlowup I).ringCatSheaf (opens I a) (exceptionalPower I n) q ≃+
      gradedCycles I a n q := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact AdditiveKernelTransport.kernelEquiv
    (cochainEquiv I a n q) (cochainEquiv I a n (q+1))
    (CechZeroAdditive.differentialHom (affineBlowup I).ringCatSheaf
      (opens I a) (exceptionalPower I n) q)
    (GradedCech.differentialHom (grading (J := J) (R := R)) (integerPiece I)
      MvPolynomial.X variable_mem n q)
    (fun c => cochainEquiv_differential I a n q c)
public def ordinaryAugmentation (n : ℕ) : ↥(I^n : Ideal R) →+ gradedCycles I a n 0 := by
  letI := presentationAlgebra I a
  letI := gradedScalarAction I a
  exact ((GradedCech.augmentation (grading (J := J) (R := R)) (integerPiece I)
    MvPolynomial.X variable_mem n).comp (ordinaryPowerEquivIntegerPiece I n).toAddMonoidHom).codRestrict
    (gradedCycles I a n 0) (fun b =>
      GradedCech.differential_augmentation _ _ _ _ _ _)
public def globalCyclesEquiv (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ) :
    (schemeFreeOpen_m823 (affineBlowup I) ⊤ ⟶ exceptionalPower I n) ≃+
      gradedCycles I a n 0 := by
  letI : AddCommGroup (freeOpen (affineBlowup I).ringCatSheaf ⊤ ⟶ exceptionalPower I n) :=
    Preadditive.homGroup (C := (affineBlowup I).Modules) _ _
  exact (CechZeroAdditive.sectionsEquiv (affineBlowup I).ringCatSheaf (opens I a)
    (exceptionalPower I n) ⊤ (fun _ => le_top) (by rw [iSup_opens I a ha])).trans
      (cyclesEquiv I a n 0)
public def ordinarySectionHom (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ) :
    ↥(I^n : Ideal R) →+ (schemeFreeOpen_m823 (affineBlowup I) ⊤ ⟶ exceptionalPower I n) :=
  (globalCyclesEquiv I a ha n).symm.toAddMonoidHom.comp (ordinaryAugmentation I a n)
public def ordinaryGlobalSection (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ) :
    ↥(I^n : Ideal R) →+ Γ(exceptionalPower I n, ⊤) :=
  (freeOpenSectionsEquiv ⊤ (exceptionalPower I n)).toAddMonoidHom.comp
    (ordinarySectionHom I a ha n)
theorem ordinarySectionHom_restriction
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (b : ↥(I^n : Ideal R)) (t : Fin 1 → J) :
    tupleHomEquiv I a n 0 t
      (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
        (exceptionalPower I n) ⊤ (fun _ => le_top) (ordinarySectionHom I a ha n b) t) =
      ReesProductAugmentation.ordinaryFraction I a (tupleSet t) n b := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  have h := (globalCyclesEquiv I a ha n).apply_symm_apply (ordinaryAugmentation I a n b)
  have hv := congrFun (congrArg Subtype.val h) t
  change _ = GradedCech.augmentation (grading (J := J) (R := R)) (integerPiece I)
    MvPolynomial.X variable_mem n (ordinaryPowerEquivIntegerPiece I n b) t at hv
  exact hv.trans (ReesProductAugmentation.augmentation_eq_ordinaryFraction I a n b t)
theorem ordinarySectionHom_chartValue
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (b : ↥(I^n : Ideal R)) (t : Fin 1 → J) :
    (ReesProductPower.chartPowerMap I a (tuple_mem 0 t 0) n
      (tupleHomEquiv I a n 0 t
        (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
          (exceptionalPower I n) ⊤ (fun _ => le_top)
          (ordinarySectionHom I a ha n b) t))).val =
      ReesProductChart.chartBase I a (tupleSet t) b.val := by
  rw [ordinarySectionHom_restriction]
  exact ReesProductAugmentation.chartPowerMap_ordinaryFraction I a (tuple_mem 0 t 0) n b
theorem ordinarySectionHom_frozenChartValue
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (b : ↥(I^n : Ideal R)) (t : Fin 1 → J) :
    (ReesFrozenPower.pieceEquiv I a (tuple_mem 0 t 0) n
      (tupleHomEquiv I a n 0 t
        (CechHigher.augmentation (affineBlowup I).ringCatSheaf (opens I a)
          (exceptionalPower I n) ⊤ (fun _ => le_top)
          (ordinarySectionHom I a ha n b) t))).val =
      ReesFrozenChart.base I a (tupleSet t) b.val := by
  apply (ReesFrozenChart.coordinateEquiv I a (tupleSet t)).injective
  rw [ReesFrozenPower.coordinate_pieceEquiv, ordinarySectionHom_chartValue]
  exact ((ReesFrozenChart.coordinateEquiv I a (tupleSet t)).apply_symm_apply _).symm
variable [IsNoetherianRing R]
theorem eventually_recovery_and_primitives
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Function.Bijective (ordinaryGlobalSection I a ha n) ∧
      ∀ q : ℕ, CechHigher.HasPrimitives (affineBlowup I).ringCatSheaf
        (opens I a) (exceptionalPower I n) q := by
  let := presentationAlgebra I a
  let := gradedScalarAction I a
  obtain ⟨N, hN⟩ := ReesCechRecovery.eventually_ordinary_power_recovery I a ha
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hpositive, hrecovery⟩ := hN n hn
  have hb : Function.Bijective (ordinaryAugmentation I a n) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro c
    obtain ⟨b, hb, hu⟩ := hrecovery c.val c.property
    refine ⟨b, Subtype.ext hb, ?_⟩
    intro z hz
    exact hu z (congrArg Subtype.val hz)
  constructor
  · exact (freeOpenSectionsEquiv ⊤ (exceptionalPower I n)).bijective.comp
      ((globalCyclesEquiv I a ha n).symm.bijective.comp hb)
  · intro q
    exact AdditiveKernelTransport.transport_primitives
      (cochainEquiv I a n q) (cochainEquiv I a n (q+1)) (cochainEquiv I a n (q+2))
      (CechZeroAdditive.differentialHom (affineBlowup I).ringCatSheaf
        (opens I a) (exceptionalPower I n) q)
      (CechZeroAdditive.differentialHom (affineBlowup I).ringCatSheaf
        (opens I a) (exceptionalPower I n) (q+1))
      (GradedCech.differentialHom (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem n q)
      (GradedCech.differentialHom (grading (J := J) (R := R)) (integerPiece I)
        MvPolynomial.X variable_mem n (q+1))
      (fun c => cochainEquiv_differential I a n q c)
      (fun c => cochainEquiv_differential I a n (q+1) c) (hpositive q)
theorem eventually_recovery
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Function.Bijective (ordinaryGlobalSection I a ha n) := by
  obtain ⟨N, hN⟩ := eventually_recovery_and_primitives I a ha
  exact ⟨N, fun n hn => (hN n hn).1⟩
theorem eventually_recovery_and_cohomology
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Function.Bijective (ordinaryGlobalSection I a ha n) ∧
      ∀ (q : ℕ) (x : CategoryTheory.Abelian.Ext.{1} (C := (affineBlowup I).Modules)
        (schemeFreeOpen_m823 (affineBlowup I) ⊤) (exceptionalPower I n) (q+1)), x = 0 := by
  obtain ⟨N, hN⟩ := eventually_recovery_and_primitives I a ha
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hb, hp⟩ := hN n hn
  refine ⟨hb, ?_⟩
  intro q x
  let : (exceptionalPower I n).IsQuasicoherent :=
    ReesCohomologySetup.exceptionalPower_isQuasicoherent I n
  exact FreeCechSections.affine_ext_succ_eq_zero (affineBlowup I) (exceptionalPower I n)
    (opens I a) ⊤ (fun _ => le_top) (by rw [iSup_opens I a ha])
    (tuple_isAffine I a) q (hp q) x
end
end PiExponent.ReesSheafCechRecovery
end OAI
end

-- 824 · ReesSheafCanonicalValue
section
namespace OAI
namespace PiExponent.ReesSheafCechRecovery
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ReesGrading PiExponentSeshadri.ModuleFlasque
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.GeometrySupport PiExponent.ReesSheafCechBase
open PiExponent.GradedPolynomialLaurent PiExponent.GradedCech
variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (I : Ideal R) (a : J → I)
private abbrev chartMap_m824 {s : Finset J} (hs : s.Nonempty) :
    Spec (CommRingCat.of (ReesFrozenChart.coordinateRing I a s)) ⟶ affineBlowup I :=
  ReesFrozenChart.chart I a hs
private local instance chartOpenImmersion {s : Finset J} (hs : s.Nonempty) :
    IsOpenImmersion (chartMap_m824 I a hs) :=
  ReesFrozenChart.instIsOpenImmersionChart I a hs
theorem ordinaryGlobalSection_chart_inclusion
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (b : ↥(I^n : Ideal R)) (t : Fin 1 → J) :
    ExceptionalAffineChart.functionsOnOpenEquiv
      (chartMap_m824 I a (tuple_nonempty 0 t))
      ((affineBlowup I).presheaf.map (homOfLE le_top).op
        ((idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
          (ordinaryGlobalSection I a ha n b))) =
      ReesFrozenChart.base I a (tupleSet t) b.val :=
  ReesSectionInclusion.section_chart_inclusion I a n
    (ordinarySectionHom I a ha n b) b.val
    (fun t => ordinarySectionHom_frozenChartValue I a ha n b t) t
theorem ordinaryGlobalSection_inclusion
    (ha : Ideal.span (Set.range fun j => (a j).val) = I) (n : ℕ)
    (b : ↥(I^n : Ideal R)) :
    (idealPowerInclusion (exceptionalLineBundle I) (exceptionalInclusion I) n).app ⊤
      (ordinaryGlobalSection I a ha n b) =
    (projection I).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv b.val) :=
  ReesSectionInclusion.section_inclusion I a ha n
    (ordinarySectionHom I a ha n b) b.val
    (fun t => ordinarySectionHom_frozenChartValue I a ha n b t)
end
end PiExponent.ReesSheafCechRecovery
end OAI
end

-- 825 · IdealSectionRestriction
section
namespace OAI
noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}}
public def sectionsEquiv (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f]
    (U : X.Opens) :
    Γ(closedModule I, f ''ᵁ U) ≃+ Γ(closedModule (I.comap f), U) :=
  ((closedModule I).restrictAppIso f U).symm.addCommGroupIsoToAddEquiv.trans
    (asIso ((closedModuleRestrictIso I f).hom.app U)).addCommGroupIsoToAddEquiv
theorem sectionsEquiv_inclusion (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (U : X.Opens) (s : Γ(closedModule I, f ''ᵁ U)) :
    (closedInclusion (I.comap f)).app U (sectionsEquiv I f U s) =
      (f.appIso U).hom ((closedInclusion I).app (f ''ᵁ U) s) := by
  have h := congrArg (fun g => g.app U s) (restrictedToClosed_inclusion I f)
  exact h
theorem inclusion_injective (I : Y.IdealSheafData) (U : Y.Opens) :
    Function.Injective ((closedInclusion I).app U) := by
  let : Mono (closedInclusion I).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules Y).map (closedInclusion I)))
  exact PresheafOfModules.injective_of_mono (closedInclusion I).val (op U)
public def pullback (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Γ(closedModule I,U) →+ Γ(closedModule (I.comap f),V) :=
  ((closedModule (I.comap f)).presheaf.map (homOfLE h).op).hom.comp
    ((GeometrySupport.IdealPullbackMap.comap f I).app U).hom
theorem pullback_inclusion (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (s : Γ(closedModule I,U)) :
    (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
      f.appLE U V h ((closedInclusion I).app U s) := by
  have hn := PresheafOfModules.naturality_apply (closedInclusion (I.comap f)).val
    (homOfLE h).op ((GeometrySupport.IdealPullbackMap.comap f I).app U s)
  change (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
    X.presheaf.map (homOfLE h).op
      ((closedInclusion (I.comap f)).app (f ⁻¹ᵁ U)
        ((GeometrySupport.IdealPullbackMap.comap f I).app U s)) at hn
  have he := congrArg (fun g => g.app U s)
    (GeometrySupport.IdealPullbackMap.comap_inclusion f I)
  exact hn.trans (congrArg (X.presheaf.map (homOfLE h).op) he)
theorem pullback_eq_sectionsEquiv (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] (U : X.Opens) :
    pullback f I (f ''ᵁ U) U (f.preimage_image_eq U).ge =
      (sectionsEquiv I f U).toAddMonoidHom := by
  ext s
  apply inclusion_injective (I.comap f) U
  have he := sectionsEquiv_inclusion I f U s
  rw [Scheme.Hom.appIso_hom'] at he
  exact (pullback_inclusion f I (f ''ᵁ U) U (f.preimage_image_eq U).ge s).trans he.symm
public def idealCongr {I J : Y.IdealSheafData} (h : I = J) (U : Y.Opens) :
    Γ(closedModule I,U) ≃+ Γ(closedModule J,U) := by
  subst J
  exact AddEquiv.refl _
theorem idealCongr_inclusion {I J : Y.IdealSheafData} (h : I = J) (U : Y.Opens)
    (s : Γ(closedModule I,U)) :
    (closedInclusion J).app U (idealCongr h U s) = (closedInclusion I).app U s := by
  subst J
  rfl
theorem pullback_comp {Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [QuasiCompact f] [QuasiCompact g] (I : Z.IdealSheafData)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(closedModule I,U)) :
    pullback f (I.comap g) V W hW (pullback g I U V hV s) =
      idealCongr (I.comap_comp f g) W
        (pullback (f ≫ g) I U W
          (hW.trans ((Opens.map f.base).map (homOfLE hV)).le) s) := by
  apply inclusion_injective ((I.comap g).comap f) W
  rw [idealCongr_inclusion]
  have h₁ := pullback_inclusion f (I.comap g) V W hW (pullback g I U V hV s)
  have h₂ := pullback_inclusion g I U V hV s
  have h₃ := pullback_inclusion (f ≫ g) I U W
    (hW.trans ((Opens.map f.base).map (homOfLE hV)).le) s
  exact (h₁.trans (congrArg (f.appLE V W hW) h₂)).trans
    ((congrArg (fun k : Γ(Z,U) ⟶ Γ(X,W) => k ((closedInclusion I).app U s))
      (Scheme.Hom.appLE_comp_appLE f g U V W hV hW)).trans h₃.symm)
theorem pullback_self (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) :
    pullback f I U (f ⁻¹ᵁ U) le_rfl =
      ((GeometrySupport.IdealPullbackMap.comap f I).app U).hom := by
  ext s
  exact congrArg (fun a => a ((GeometrySupport.IdealPullbackMap.comap f I).app U s))
    ((closedModule (I.comap f)).presheaf.map_id (op (f ⁻¹ᵁ U)))
theorem pullback_bijective_iff_comap (f : X ⟶ Y) [QuasiCompact f]
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (he : V = f ⁻¹ᵁ U) :
    Function.Bijective (pullback f I U V h) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) := by
  subst V
  rw [pullback_self]
  rfl
end PiExponent.IdealSectionRestriction
end
end OAI
end

-- 826 · IdealPullbackOpenSquare
section
namespace OAI
noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule
private theorem bijective_iff_of_square_m826 {A B C D : Type*}
    (p : A → B) (q : C → D) (a : A → C) (b : B → D)
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (h : ∀ x, b (p x) = q (a x)) : Function.Bijective p ↔ Function.Bijective q := by
  have he : b ∘ p = q ∘ a := funext h
  rw [← hb.of_comp_iff' p, he]
  exact Function.Bijective.of_comp_iff q ha
private theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl
theorem squareIdeal {X Y X' Y' : Scheme.{0}} (f : Y ⟶ X)
    (j : X' ⟶ X) (k : Y' ⟶ Y) (f' : Y' ⟶ X') (h : (k ≫ f) = f' ≫ j)
    (I : X.IdealSheafData) :
    (I.comap f).comap k = (I.comap j).comap f' := by
  rw [← I.comap_comp k f, ← I.comap_comp f' j, h]
theorem pullback_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : (k ≫ f) = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U)
    (s : Γ(closedModule I, j ''ᵁ U)) :
    idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V
        (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)) =
      pullback f' (I.comap j) U V hV' (sectionsEquiv I j U s) := by
  apply inclusion_injective ((I.comap j).comap f') V
  rw [idealCongr_inclusion]
  have h₁ := sectionsEquiv_inclusion (I.comap f) k V
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)
  have h₂ := pullback_inclusion f I (j ''ᵁ U) (k ''ᵁ V) hV s
  have h₃ := pullback_inclusion f' (I.comap j) U V hV' (sectionsEquiv I j U s)
  have h₄ := sectionsEquiv_inclusion I j U s
  rw [Scheme.Hom.appIso_hom'] at h₁ h₄
  have hh : (f.appLE (j ''ᵁ U) (k ''ᵁ V) hV ≫
      k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge) =
      j.appLE (j ''ᵁ U) U (j.preimage_image_eq U).ge ≫ f'.appLE U V hV' := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr h _ _ _ _
  exact (h₁.trans (congrArg (k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge) h₂)).trans
    ((congrArg (fun a => a ((closedInclusion I).app (j ''ᵁ U) s)) hh).trans
      ((congrArg (f'.appLE U V hV') h₄).symm.trans h₃.symm))
theorem pullback_open_square_bijective_iff {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : (k ≫ f) = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U) :
    Function.Bijective (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV) ↔
      Function.Bijective (pullback f' (I.comap j) U V hV') := by
  exact bijective_iff_of_square_m826
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV)
    (pullback f' (I.comap j) U V hV')
    (sectionsEquiv I j U)
    (fun z => idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V z))
    (sectionsEquiv I j U).bijective
    ((idealCongr (squareIdeal f j k f' h I) V).bijective.comp
      (sectionsEquiv (I.comap f) k V).bijective)
    (pullback_open_square f j k f' h I U V hV hV')
theorem comap_app_bijective_iff_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : (k ≫ f) = f' ≫ j)
    (I : X.IdealSheafData) (U : X.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hj : j ''ᵁ U' = U) (hk : k ''ᵁ V' = f ⁻¹ᵁ U)
    (hv : V' = f' ⁻¹ᵁ U') :
    Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f' (I.comap j)).app U') := by
  subst U
  exact (pullback_bijective_iff_comap f I (j ''ᵁ U') (k ''ᵁ V') hk.le hk).symm.trans
    ((pullback_open_square_bijective_iff f j k f' h I U' V' hk.le hv.le).trans
      (pullback_bijective_iff_comap f' (I.comap j) U' V' hv.le hv))
end PiExponent.IdealSectionRestriction
end
end OAI
end

-- 827 · CanonicalRecoveryProperties
section
namespace OAI
noncomputable section
namespace PiExponent.CanonicalRecoveryProperties
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open GeometrySupport
public def ComapBijective {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (U : X.Opens) : Prop :=
  Function.Bijective ((IdealPullbackMap.comap f I).app U)
public def OrdinaryBijective {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)
    (n : ℕ) (U : X.Opens) : Prop :=
  Function.Bijective ((ExceptionalRecoveryMap.ordinaryMap f I E ι hE n).app U)
theorem ordinary_iff_comap {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)
    (n : ℕ) (U : X.Opens) :
    OrdinaryBijective f I E ι hE n U ↔ ComapBijective f (I^n) U := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U))
  change Function.Bijective
    (((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U)) ∘
      ((IdealPullbackMap.comap f (I^n)).app U)) ↔ _
  exact hb.of_comp_iff' _
theorem comap_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : (k ≫ f) = f' ≫ j)
    (I : X.IdealSheafData) (U : X.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hj : j ''ᵁ U' = U) (hk : k ''ᵁ V' = f ⁻¹ᵁ U)
    (hv : V' = f' ⁻¹ᵁ U') :
    ComapBijective f I U ↔ ComapBijective f' (I.comap j) U' :=
  IdealSectionRestriction.comap_app_bijective_iff_open_square f j k f' h I U U' V' hj hk hv
end PiExponent.CanonicalRecoveryProperties
end
end OAI
end

-- 828 · AffineIdealSections
section
namespace OAI
namespace PiExponent.GeometrySupport.AffineIdealSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule PiExponentSeshadri.IdealPullback
variable {R : Type} [CommRing R] (A : Ideal R)
public def value (s : Γ(closedModule (specIdeal A), ⊤)) : R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((closedInclusion (specIdeal A)).app ⊤ s)
theorem value_mem (s : Γ(closedModule (specIdeal A), ⊤)) : value A s ∈ A := by
  have hs : (closedInclusion (specIdeal A)).app ⊤ s ∈
      A.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    rw [← specIdeal_top A, ← closed_image (specIdeal A) ⟨⊤, isAffineOpen_top _⟩]
    exact ⟨s,rfl⟩
  obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective).mp hs
  unfold value
  rw [← he, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  exact ha
public def toIdeal : Γ(closedModule (specIdeal A), ⊤) →+ A where
  toFun s := ⟨value A s, value_mem A s⟩
  map_zero' := by
    apply Subtype.ext
    change value A 0 = 0
    simp [value]
    exact (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.map_zero
  map_add' s t := by
    apply Subtype.ext
    change value A (s+t) = value A s + value A t
    simp [value]
    exact (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.map_add _ _
theorem toIdeal_injective : Function.Injective (toIdeal A) := by
  intro s t h
  have hh : value A s = value A t := congrArg Subtype.val h
  have hv := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective hh
  let : Mono (closedInclusion (specIdeal A)) :=
    inferInstanceAs (Mono (inclusion (specIdeal A).subschemeι))
  let : Mono (closedInclusion (specIdeal A)).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules (Spec (CommRingCat.of R))).map
      (closedInclusion (specIdeal A))))
  exact PresheafOfModules.injective_of_mono
    (closedInclusion (specIdeal A)).val (op ⊤) hv
theorem toIdeal_surjective : Function.Surjective (toIdeal A) := by
  intro a
  have ha : (Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val ∈
      (specIdeal A).ideal ⟨⊤,isAffineOpen_top _⟩ := by
    rw [specIdeal_top]
    exact Ideal.mem_map_of_mem _ a.property
  rw [← closed_image] at ha
  obtain ⟨s,hs⟩ := ha
  change (closedInclusion (specIdeal A)).app ⊤ s =
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val at hs
  refine ⟨s,?_⟩
  apply Subtype.ext
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((closedInclusion (specIdeal A)).app ⊤ s) = a.val
  rw [hs, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl
public def equiv : Γ(closedModule (specIdeal A), ⊤) ≃+ A :=
  AddEquiv.ofBijective (toIdeal A) ⟨toIdeal_injective A, toIdeal_surjective A⟩
@[simp] theorem equiv_inclusion (s : Γ(closedModule (specIdeal A), ⊤)) :
    (equiv A s).val = (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((closedInclusion (specIdeal A)).app ⊤ s) := rfl
@[simp] theorem equiv_symm_inclusion (a : A) :
    (closedInclusion (specIdeal A)).app ⊤ ((equiv A).symm a) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val := by
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective
  rw [← equiv_inclusion, AddEquiv.apply_symm_apply,
    ← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl
end
end PiExponent.GeometrySupport.AffineIdealSections
end OAI
end

-- 829 · CanonicalAffineRecovery
section
namespace OAI
noncomputable section
namespace PiExponent.CanonicalAffineRecovery
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule PiExponentSeshadri.IdealPullback
open GeometrySupport
private theorem bijective_iff_of_square_m829 {A B C D : Type*}
    (p : A → B) (q : C → D) (a : A → C) (b : B → D)
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (h : ∀ x, b (p x) = q (a x)) : Function.Bijective p ↔ Function.Bijective q := by
  have he : b ∘ p = q ∘ a := funext h
  rw [← hb.of_comp_iff' p, he]
  exact Function.Bijective.of_comp_iff q ha
theorem bijective_iff_comap {R : Type} [CommRing R] {Y : Scheme.{0}}
    (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R)) [QuasiCompact f]
    (L : LineBundle Y) (ι : L.sheaf ⟶ structureSheaf Y)
    (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
    (r : I → Γ(L.sheaf,⊤))
    (hr : ∀ a : I, ι.app ⊤ (r a) =
      f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val)) :
    Function.Bijective r ↔
      Function.Bijective ((IdealPullbackMap.comap f (specIdeal I)).app ⊤) := by
  let t := PresentedIdealIso.toIdealModule (specIdeal I) f L ι hL
  have ht : Function.Bijective (t.app ⊤) := ConcreteCategory.bijective_of_isIso _
  have hdiag (a : I) :
      t.app ⊤ (r a) =
        IdealSectionRestriction.pullback f (specIdeal I) ⊤ ⊤ (by simp)
          ((AffineIdealSections.equiv I).symm a) := by
    apply IdealSectionRestriction.inclusion_injective ((specIdeal I).comap f) ⊤
    have h₁ := congrArg (fun g => g.app ⊤ (r a))
      (PresentedIdealIso.toIdealModule_inclusion (specIdeal I) f L ι hL)
    have h₂ := IdealSectionRestriction.pullback_inclusion f (specIdeal I) ⊤ ⊤
      (by simp) ((AffineIdealSections.equiv I).symm a)
    have htop : f.appLE ⊤ ⊤ (by simp) = f.appTop := f.appLE_eq_app
    rw [htop] at h₂
    have h₃ := AffineIdealSections.equiv_symm_inclusion I a
    exact (h₁.trans (hr a)).trans
      ((congrArg f.appTop h₃).symm.trans h₂.symm)
  exact (bijective_iff_of_square_m829 r
    (IdealSectionRestriction.pullback f (specIdeal I) ⊤ ⊤ (by simp))
    (AffineIdealSections.equiv I).symm (t.app ⊤)
    (AffineIdealSections.equiv I).symm.bijective ht hdiag).trans
      (IdealSectionRestriction.pullback_bijective_iff_comap f (specIdeal I) ⊤ ⊤
        (by simp) (by simp))
theorem power_bijective_iff_comap {R : Type} [CommRing R] {Y : Scheme.{0}}
    (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R)) [QuasiCompact f]
    (L : LineBundle Y) (ι : L.sheaf ⟶ structureSheaf Y)
    (hL : PresentsPullbackIdeal (specIdeal I) f L ι) (n : ℕ)
    (r : ↥(I^n : Ideal R) → Γ((L.pow n).sheaf,⊤))
    (hr : ∀ a : ↥(I^n : Ideal R), (idealPowerInclusion L ι n).app ⊤ (r a) =
      f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val)) :
    Function.Bijective r ↔ CanonicalRecoveryProperties.ComapBijective f (specIdeal (I^n)) ⊤ := by
  have hp : PresentsPullbackIdeal (specIdeal (I^n)) f (L.pow n) (idealPowerInclusion L ι n) := by
    rw [specIdeal_pow]
    exact PresentedIdealIso.idealPower_presents (specIdeal I) f L ι hL n
  exact bijective_iff_comap (I^n) f (L.pow n) (idealPowerInclusion L ι n) hp r hr
end PiExponent.CanonicalAffineRecovery
end
end OAI
end

-- 830 · IdealFiniteGenerators
section
namespace OAI
namespace PiExponent.IdealFiniteGenerators
theorem exists_generators {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : ∃ m : ℕ, ∃ a : Fin m → I,
      Ideal.span (Set.range fun j => (a j).val) = I := by
  obtain ⟨m,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian I)
  let a : Fin m → I := fun j => ⟨b j, by
    rw [← hb]
    exact Submodule.subset_span ⟨j,rfl⟩⟩
  exact ⟨m,a,hb⟩
end PiExponent.IdealFiniteGenerators
end OAI
end

-- 831 · AffineReesCanonicalRecovery
section
namespace OAI
noncomputable section
namespace PiExponent.AffineReesCanonicalRecovery
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.ReesGrading PiExponentSeshadri.IdealPullback
open CanonicalRecoveryProperties
theorem eventually_comap_bijective {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ComapBijective (projection I) (specIdeal (I^n)) ⊤ := by
  classical
  obtain ⟨m,a,ha⟩ := IdealFiniteGenerators.exists_generators I
  obtain ⟨N,hN⟩ := ReesSheafCechRecovery.eventually_recovery_and_cohomology I a ha
  refine ⟨N, ?_⟩
  intro n hn
  exact (CanonicalAffineRecovery.power_bijective_iff_comap I (projection I)
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I) n
    (ReesSheafCechRecovery.ordinaryGlobalSection I a ha n)
    (ReesSheafCechRecovery.ordinaryGlobalSection_inclusion I a ha n)).mp (hN n hn).1
end PiExponent.AffineReesCanonicalRecovery
end
end OAI
end

-- 832 · GlobalExceptionalComparison
section
namespace OAI
noncomputable section
namespace PiExponentSeshadri.BlowupGluing
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens)
public abbrev affineCenterIdeal :=
  (I.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩
@[simp] theorem affineRestrictionIso_hom_reesProjection :
    ((affineRestrictionIso I U).hom ≫ ReesGrading.projection (affineCenterIdeal I U)) =
      ((projection I) ∣_ U.1) ≫ U.1.toScheme.isoSpec.hom := by
  have h := congrArg (fun f => f ≫ U.1.toScheme.isoSpec.hom)
    (affineRestrictionIso_hom_projection I U)
  simpa only [AffineBlowup.projection, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] using h
public def restrictedExceptionalLineBundle :=
  (exceptionalLineBundle I).restrict ((projection I) ⁻¹ᵁ U.1).ι
public def restrictedExceptionalInclusion :
    (restrictedExceptionalLineBundle I U).sheaf ⟶
      structureSheaf (((projection I) ⁻¹ᵁ U.1).toScheme) :=
  InvertibleLocal.restrictedInclusion (exceptionalLineBundle I)
    (exceptionalInclusion I) ((projection I) ⁻¹ᵁ U.1).ι
public def affineExceptionalOnRestriction :=
  InvertibleLocal.restrictLineBundle
    (ReesGrading.exceptionalLineBundle (affineCenterIdeal I U))
    (affineRestrictionIso I U).hom
public def affineExceptionalInclusionOnRestriction :
    (affineExceptionalOnRestriction I U).sheaf ⟶
      structureSheaf (((projection I) ⁻¹ᵁ U.1).toScheme) :=
  InvertibleLocal.restrictedInclusion
    (ReesGrading.exceptionalLineBundle (affineCenterIdeal I U))
    (ReesGrading.exceptionalInclusion (affineCenterIdeal I U))
    (affineRestrictionIso I U).hom
theorem restrictedExceptional_presents :
    PresentsPullbackIdeal (IdealPullback.specIdeal (affineCenterIdeal I U))
      (((projection I) ∣_ U.1) ≫ U.1.toScheme.isoSpec.hom)
      (restrictedExceptionalLineBundle I U) (restrictedExceptionalInclusion I U) :=
  presents_post_toSpec _ _
    (presents_morphismRestrict _ _ (exceptional_presents I) U)
theorem affineExceptionalOnRestriction_presents :
    PresentsPullbackIdeal (IdealPullback.specIdeal (affineCenterIdeal I U))
      (((projection I) ∣_ U.1) ≫ U.1.toScheme.isoSpec.hom)
      (affineExceptionalOnRestriction I U) (affineExceptionalInclusionOnRestriction I U) := by
  have h := InvertibleLocal.presents_restrict_general _ _ _ _
    (ReesGrading.exceptional_presents (affineCenterIdeal I U))
    (affineRestrictionIso I U).hom
  rw [affineRestrictionIso_hom_reesProjection] at h
  exact h
public def exceptionalAffineIso :
    (restrictedExceptionalLineBundle I U).sheaf ≅
      (affineExceptionalOnRestriction I U).sheaf :=
  PiExponent.PresentedIdealIso.iso _ _ _ _ _ _
    (restrictedExceptional_presents I U) (affineExceptionalOnRestriction_presents I U)
@[simp] theorem exceptionalAffineIso_hom_inclusion :
    ((exceptionalAffineIso I U).hom ≫ affineExceptionalInclusionOnRestriction I U) =
      restrictedExceptionalInclusion I U :=
  PiExponent.PresentedIdealIso.iso_hom_inclusion _ _ _ _ _ _ _ _
public def exceptionalAffinePowerIso (n : ℕ) :
    ((restrictedExceptionalLineBundle I U).pow n).sheaf ≅
      ((affineExceptionalOnRestriction I U).pow n).sheaf :=
  (modulePowFunctor n).mapIso (exceptionalAffineIso I U)
@[simp] theorem exceptionalAffinePowerIso_hom_inclusion (n : ℕ) :
    ((exceptionalAffinePowerIso I U n).hom ≫
      modulePowMap (affineExceptionalInclusionOnRestriction I U) n) =
        modulePowMap (restrictedExceptionalInclusion I U) n := by
  change (modulePowMap (exceptionalAffineIso I U).hom n ≫
    modulePowMap (affineExceptionalInclusionOnRestriction I U) n) = _
  rw [← modulePowMap_comp, exceptionalAffineIso_hom_inclusion]
public def restrictedExceptionalPowerAffineIso (n : ℕ) :
    ((exceptionalLineBundle I).pow n).sheaf.restrict ((projection I) ⁻¹ᵁ U.1).ι ≅
      ((affineExceptionalOnRestriction I U).pow n).sheaf :=
  modulePowRestrict ((projection I) ⁻¹ᵁ U.1) (exceptionalLineBundle I).sheaf n ≪≫
    exceptionalAffinePowerIso I U n
end PiExponentSeshadri.BlowupGluing
end
end OAI
end

-- 833 · GlobalBlowupAffineSquare
section
namespace OAI
namespace PiExponentSeshadri.BlowupGluing
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens)
public def baseChart : Spec (CommRingCat.of Γ(U.1.toScheme, ⊤)) ⟶ X :=
  U.1.toScheme.isoSpec.inv ≫ U.1.ι
public def totalChart : ReesGrading.affineBlowup (affineCenterIdeal I U) ⟶ scheme I :=
  (affineRestrictionIso I U).inv ≫ ((projection I) ⁻¹ᵁ U.1).ι
public instance baseChart_isOpenImmersion : IsOpenImmersion (baseChart (X := X) U) := by
  dsimp [baseChart]
  infer_instance
public instance totalChart_isOpenImmersion : IsOpenImmersion (totalChart I U) := by
  dsimp [totalChart]
  infer_instance
@[simp] theorem totalChart_projection :
    (totalChart I U ≫ projection I) =
      ReesGrading.projection (affineCenterIdeal I U) ≫ baseChart U := by
  have he : ((affineRestrictionIso I U).inv ≫ ((projection I) ∣_ U.1)) =
      ReesGrading.projection (affineCenterIdeal I U) ≫ U.1.toScheme.isoSpec.inv := by
    apply (cancel_mono U.1.toScheme.isoSpec.hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← affineRestrictionIso_hom_reesProjection I U, Iso.inv_hom_id_assoc]
  rw [totalChart, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he,
    Category.assoc]
  rfl
@[simp] theorem baseChart_opensRange : (baseChart (X := X) U).opensRange = U.1 := by
  change (U.1.toScheme.isoSpec.inv ≫ U.1.ι).opensRange = U.1
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
@[simp] theorem totalChart_opensRange :
    (totalChart I U).opensRange = projection I ⁻¹ᵁ U.1 := by
  change ((affineRestrictionIso I U).inv ≫ ((projection I) ⁻¹ᵁ U.1).ι).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
@[simp] theorem center_comap_baseChart :
    I.comap (baseChart U) = IdealPullback.specIdeal (affineCenterIdeal I U) := by
  rw [baseChart, Scheme.IdealSheafData.comap_comp, IdealPullback.comap_isoSpec_inv]
end
end PiExponentSeshadri.BlowupGluing
end OAI
end

-- 834 · GlobalReesRecoveryComparison
section
namespace OAI
noncomputable section
namespace PiExponent.GlobalReesRecoveryComparison
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule
open GeometrySupport CanonicalRecoveryProperties
theorem ordinaryMap_bijective_iff_comap {X Y : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f] (I : X.IdealSheafData)
    (E : LineBundle Y) (ι : E.sheaf ⟶ structureSheaf Y)
    (hE : PresentsPullbackIdeal I f E ι) (n : ℕ) (U : X.Opens) :
    Function.Bijective ((ExceptionalRecoveryMap.ordinaryMap f I E ι hE n).app U) ↔
      Function.Bijective ((IdealPullbackMap.comap f (I^n)).app U) := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U))
  change Function.Bijective
    (((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U)) ∘
      ((IdealPullbackMap.comap f (I^n)).app U)) ↔ _
  exact hb.of_comp_iff' _
noncomputable local instance affineChartNoetherian {X : Scheme.{0}} [IsLocallyNoetherian X]
    (U : X.affineOpens) : IsNoetherianRing Γ(U.1.toScheme, ⊤) := by
  let : IsAffine U.1.toScheme := U.2
  exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U.1.toScheme⟩
public instance affineProjection_quasiCompact {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    QuasiCompact (PiExponentSeshadri.ReesGrading.projection
      (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)) := by infer_instance
theorem comap_app_bijective_iff_affine_raw {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (U : X.affineOpens) :
    ComapBijective (PiExponentSeshadri.BlowupGluing.projection I) J U.1 ↔
      ComapBijective (PiExponentSeshadri.ReesGrading.projection
        (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
        (J.comap (PiExponentSeshadri.BlowupGluing.baseChart U)) ⊤ :=
  CanonicalRecoveryProperties.comap_open_square
    (PiExponentSeshadri.BlowupGluing.projection I)
    (PiExponentSeshadri.BlowupGluing.baseChart U)
    (PiExponentSeshadri.BlowupGluing.totalChart I U)
    (PiExponentSeshadri.ReesGrading.projection
      (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
    (PiExponentSeshadri.BlowupGluing.totalChart_projection I U) J U.1 ⊤ ⊤
    (by simp only [Scheme.Hom.image_top_eq_opensRange,
      PiExponentSeshadri.BlowupGluing.baseChart_opensRange])
    (by simp only [Scheme.Hom.image_top_eq_opensRange,
      PiExponentSeshadri.BlowupGluing.totalChart_opensRange])
    (by simp)
theorem comap_app_bijective_iff_affine {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ) :
    ComapBijective (PiExponentSeshadri.BlowupGluing.projection I) (I^n) U.1 ↔
      ComapBijective (PiExponentSeshadri.ReesGrading.projection
        (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
        (PiExponentSeshadri.IdealPullback.specIdeal
          ((PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)^n)) ⊤ := by
  have hh := comap_app_bijective_iff_affine_raw I (I^n) U
  have he : (I^n).comap (PiExponentSeshadri.BlowupGluing.baseChart U) =
      PiExponentSeshadri.IdealPullback.specIdeal
        ((PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)^n) := by
    rw [PiExponentSeshadri.IdealPullback.comap_pow,
      PiExponentSeshadri.BlowupGluing.center_comap_baseChart,
      PiExponentSeshadri.IdealPullback.specIdeal_pow]
  exact hh.trans (iff_of_eq (congrArg (fun J => ComapBijective
    (PiExponentSeshadri.ReesGrading.projection
      (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)) J ⊤) he))
end PiExponent.GlobalReesRecoveryComparison
end
end OAI
end

-- 835 · GlobalReesCanonicalRecovery
section
namespace OAI
noncomputable section
namespace PiExponent.GlobalReesRecoveryComparison
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.BlowupGluing
open CanonicalRecoveryProperties
theorem eventually_ordinaryMap_app_bijective {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OrdinaryBijective (projection I) I (exceptionalLineBundle I)
        (exceptionalInclusion I) (exceptional_presents I) n U.1 := by
  let : IsAffine U.1.toScheme := U.2
  let : IsNoetherianRing Γ(U.1.toScheme,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U.1.toScheme⟩
  obtain ⟨N,hN⟩ := AffineReesCanonicalRecovery.eventually_comap_bijective (affineCenterIdeal I U)
  exact ⟨N, fun n hn => (ordinary_iff_comap (projection I) I
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I) n U.1).mpr
      ((comap_app_bijective_iff_affine I U n).mpr (hN n hn))⟩
end PiExponent.GlobalReesRecoveryComparison
end
end OAI
end

-- 836 · BlowupJetSurjectivityComplete
section
namespace OAI
namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
theorem eventual_blowup_jetRestriction_surjective
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact eventual_blowup_jetRestriction_surjective_of_affine_recovery p I A hample
    (fun U => GlobalReesRecoveryComparison.eventually_ordinaryMap_app_bijective I U)
end
end PiExponent.BlowupJetSurjectivity
end OAI
end

-- 837 · AdmissibleJetSurjectivity
section
namespace OAI
namespace PiExponent.AdmissibleJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry PiExponent.BlowupJetSurjectivity
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
theorem eventual_jetRestriction_surjective :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (jetRestriction (centerIdeal d) (hyperplane d) n) := by
  exact eventual_blowup_jetRestriction_surjective
    (compactificationStructureMap d) (centerIdeal d) (hyperplane d) (blowupBundle_ample d)
theorem eventually_jetRestriction_surjective :
    ∀ᶠ n in Filter.atTop, Function.Surjective
      (jetRestriction (centerIdeal d) (hyperplane d) n) := by
  obtain ⟨N,hN⟩ := eventual_jetRestriction_surjective d
  exact Filter.eventually_atTop.mpr ⟨N,hN⟩
end
end PiExponent.AdmissibleJetSurjectivity
end OAI
end

-- 838 · AdmissibleMatrixGeometry
section
namespace OAI
noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open AlgebraicGeometry CategoryTheory Filter
open PiExponentSeshadri.Geometry
open DeterminantContradiction AdmissibleBlowupGeometry AdmissibleJetPackets
variable {ν : ℝ} (d : FixedData ν)
theorem eventual_packets_of_eventual_jetRestriction
    (hjet : ∀ᶠ n : ℕ in atTop, Function.Surjective
      (BlowupJetSurjectivity.jetRestriction (centerIdeal d) (hyperplane d) n)) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (packetMap d n) := by
  obtain ⟨N,hN⟩ := WeightedGlobalSectionBound.eventual_admissible_supportBound d
  obtain ⟨e⟩ := actualFrame_exists d
  filter_upwards [hjet, eventually_ge_atTop N] with n hn hnN
  apply packetMap_surjective_of_family d n (sectionPolynomial d n e)
  · intro s
    exact hN n hnN e s
  · exact formalPackets_surjective_of_jetRestriction d n e hn
end PiExponent.AdmissibleMatrixInterpolation
end
end OAI
end

open Filter OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open scoped Topology
open OAI.PiExponent.AdmissibleMatrixInterpolation OAI.PiExponent.AdmissibleBlowupGeometry

theorem OMA.solution : OMA.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ν _ d
  exact eventual_packets_of_eventual_jetRestriction d
    (AdmissibleJetSurjectivity.eventually_jetRestriction_surjective d)
