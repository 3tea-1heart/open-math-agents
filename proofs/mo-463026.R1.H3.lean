import OMAReductions.R_mo_463026_R1

-- Step H3 of the reduction mo-463026.R1: every space homotopy equivalent to S1 x L(3,1)
-- satisfies the spin and zero signature conditions.
-- The first part of this file (singular homology, Mayer-Vietoris, spheres) is copied from the LTS Wiki, see the Source line.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/proofs/mo-109711.lean#L3806-L3850 (via LTS Wiki)

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology

open scoped Simplicial

namespace TopologyByExample

universe u v

abbrev SingularHomology (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)

section BasicHelpers

abbrev singularChainComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)

def singularHomologyMap (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    SingularHomology R X n ⟶ SingularHomology R Y n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)

@[simp]
theorem singularHomologyMap_id (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    singularHomologyMap R (ContinuousMap.id X) n = 𝟙 (SingularHomology R X n) :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_id (TopCat.of X)

theorem singularHomologyMap_comp (R : Type) [CommRing R] {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    singularHomologyMap R (g.comp f) n =
      singularHomologyMap R f n ≫ singularHomologyMap R g n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

theorem singularHomologyMap_congr_homotopic (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (n : ℕ) :
    singularHomologyMap R f n = singularHomologyMap R g n := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of R (ULift.{u} R)) n

def homotopyEquivSingularHomologyEquiv (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    SingularHomology R X n ≃ₗ[R] SingularHomology R Y n := by
  let iso : SingularHomology R X n ≅ SingularHomology R Y n :=
    { hom := singularHomologyMap R e.toFun n
      inv := singularHomologyMap R e.invFun n
      hom_inv_id := by
        rw [← singularHomologyMap_comp,
          singularHomologyMap_congr_homotopic R e.left_inv n, singularHomologyMap_id]
      inv_hom_id := by
        rw [← singularHomologyMap_comp,
          singularHomologyMap_congr_homotopic R e.right_inv n, singularHomologyMap_id] }
  exact iso.toLinearEquiv

theorem totallyDisconnected_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (SingularHomology R X n) := by
  have h0 : IsZero (SingularHomology R X n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) n
      (ModuleCat.of R (ULift.{u} R)) (TopCat.of X) (by omega)
  exact ⟨fun a b ↦ by
    have ha : a = 0 := by
      have hid := h0.eq_of_src (𝟙 (SingularHomology R X n)) 0
      simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f a) hid
    have hb : b = 0 := by
      have hid := h0.eq_of_src (𝟙 (SingularHomology R X n)) 0
      simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f b) hid
    rw [ha, hb]⟩

theorem contractible_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (SingularHomology R X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (PUnit.{u + 1})
  have : Subsingleton (SingularHomology R (PUnit.{u + 1}) n) :=
    totallyDisconnected_singularHomology_subsingleton R hn
  exact (homotopyEquivSingularHomologyEquiv R e n).toEquiv.subsingleton

def singularHomologyZeroAug (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    SingularHomology R X 0 →ₗ[R] R :=
  ULift.moduleEquiv.toLinearMap.comp
    (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of R (ULift.{u} R))).hom

def pathConnectedSingularHomologyZeroEquiv (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] :
    SingularHomology R X 0 ≃ₗ[R] R :=
  (asIso (TopCat.singularHomology₀ε (TopCat.of X)
    (ModuleCat.of R (ULift.{u} R)))).toLinearEquiv.trans ULift.moduleEquiv

@[simp]
theorem pathConnectedSingularHomologyZeroEquiv_apply (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x : SingularHomology R X 0) :
    pathConnectedSingularHomologyZeroEquiv R x = singularHomologyZeroAug R X x :=
  rfl

end BasicHelpers

section ConcreteChainComplex

def stdFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

abbrev ConcreteChain (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  C(stdSimplex ℝ (Fin (n + 1)), X) →₀ R

def concreteBoundary (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X (n + 1) →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) (1 : R))

@[simp]
theorem concreteBoundary_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 2)), X)) (r : R) :
    concreteBoundary R X n (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) r := by
  simp only [concreteBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

def concreteMapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R Y n :=
  Finsupp.lmapDomain R R (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) ↦ f.comp s)

@[simp]
theorem concreteMapChain_single (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    concreteMapChain R f n (Finsupp.single s r) = Finsupp.single (f.comp s) r :=
  Finsupp.mapDomain_single

theorem concreteMapChain_comp (R : Type) [CommRing R] {X : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    concreteMapChain R (g.comp f) n =
      (concreteMapChain R g n).comp (concreteMapChain R f n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp [ContinuousMap.comp_assoc]

theorem concreteBoundary_comp_mapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteBoundary R Y n).comp (concreteMapChain R f (n + 1)) =
      (concreteMapChain R f n).comp (concreteBoundary R X n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, concreteMapChain_single,
    concreteBoundary_single, map_sum, map_smul, ContinuousMap.comp_assoc]

theorem alternating_faces_cancel (R : Type) [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (n : ℕ) (f : Fin (n + 3) → Fin (n + 2) → M)
    (h : ∀ i j, f (i.succAbove j) (j.predAbove i) = f i j) :
    ∑ i, (-1 : R) ^ i.val • ∑ j, (-1 : R) ^ j.val • f i j = 0 := by
  simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ (fun p _ he ↦ Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst he))
    (fun _ ↦ Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    dsimp only
    rw [h]
    rcases lt_or_ge j.castSucc i with hij | hij
    · rw [Fin.succAbove_of_castSucc_lt _ _ hij, Fin.predAbove_of_castSucc_lt _ _ hij,
        Fin.val_castSucc, Fin.val_pred, show i.val + j.val = j.val + (i.val - 1) + 1 by omega,
        pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    · rw [Fin.succAbove_of_le_castSucc _ _ hij, Fin.predAbove_of_le_castSucc _ _ hij,
        Fin.val_succ, Fin.coe_castPred, show j.val + 1 + i.val = i.val + j.val + 1 by omega,
        pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · exact fun p ↦ Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
      (Fin.predAbove_predAbove_succAbove p.1 p.2)

theorem concreteBoundary_comp_concreteBoundary (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (concreteBoundary R X n).comp (concreteBoundary R X (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    concreteBoundary_single, map_sum, map_smul]
  have hpair : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)),
      (s.comp (stdFaceMap i)).comp (stdFaceMap j) =
        s.comp ⟨stdSimplex.map (i.succAbove ∘ j.succAbove), stdSimplex.continuous_map _⟩ := by
    intro i j
    ext t
    simp [stdFaceMap, stdSimplex.map_comp_apply]
  refine alternating_faces_cancel R n
    (fun i j ↦ Finsupp.single ((s.comp (stdFaceMap i)).comp (stdFaceMap j)) r) ?_
  intro i j
  rw [hpair, hpair]
  have he : (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
      i.succAbove ∘ j.succAbove := funext (Fin.succAbove_succAbove_succAbove_predAbove i j)
  simp only [he]

abbrev concreteSingularChainComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (ConcreteChain R X n)
  d i j :=
    if h : j + 1 = i then
      eqToHom (by rw [h]) ≫ ModuleCat.ofHom (concreteBoundary R X j)
    else 0
  shape i j hij := by
    have hne : ¬ (j + 1 = i) := fun h ↦ hij h
    simp [hne]
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij
    subst hjk
    simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    apply ModuleCat.hom_ext
    exact concreteBoundary_comp_concreteBoundary R X k

theorem concreteSingularChainComplex_d_succ (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (j : ℕ) :
    (concreteSingularChainComplex R X).d (j + 1) j =
      ModuleCat.ofHom (concreteBoundary R X j) := by
  simp [concreteSingularChainComplex]

def concreteSingularChainMap (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    concreteSingularChainComplex R X ⟶ concreteSingularChainComplex R Y where
  f n := ModuleCat.ofHom (concreteMapChain R f n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    rw [concreteSingularChainComplex_d_succ, concreteSingularChainComplex_d_succ]
    apply ModuleCat.hom_ext
    exact concreteBoundary_comp_mapChain R f j

theorem concreteSingularChainMap_f (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteSingularChainMap R f).f n = ModuleCat.ofHom (concreteMapChain R f n) := rfl

abbrev finsuppCofan (R : Type) [CommRing R] (J : Type u) :
    Cofan (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) :=
  Cofan.mk (ModuleCat.of R (J →₀ R)) fun i ↦
    ModuleCat.ofHom ((Finsupp.lsingle i).comp ULift.moduleEquiv.toLinearMap)

def isColimitFinsuppCofan (R : Type) [CommRing R] (J : Type u) :
    IsColimit (finsuppCofan R J) :=
  Cofan.IsColimit.mk (finsuppCofan R J)
    (fun s ↦ ModuleCat.ofHom (Finsupp.lsum R fun i ↦
      (s.inj i).hom.comp ULift.moduleEquiv.symm.toLinearMap))
    (fun s i ↦ by
      apply ModuleCat.hom_ext
      ext ⟨r⟩
      change (Finsupp.lsum R fun j ↦
          (s.inj j).hom.comp ULift.moduleEquiv.symm.toLinearMap) (Finsupp.single i r) =
        (s.inj i).hom (ULift.up r)
      rw [Finsupp.lsum_single]
      rfl)
    (fun s m hm ↦ by
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext fun r ↦ ?_
      have hi := congrArg
        (fun φ : ModuleCat.of R (ULift.{u} R) ⟶ s.pt ↦ φ.hom (ULift.up r)) (hm i)
      rw [ModuleCat.hom_comp] at hi
      change m.hom (Finsupp.single i r) =
        (Finsupp.lsum R fun j ↦
          (s.inj j).hom.comp ULift.moduleEquiv.symm.toLinearMap) (Finsupp.single i r)
      rw [Finsupp.lsum_single]
      exact hi)

def sigmaULiftIsoFinsupp (R : Type) [CommRing R] (J : Type u) :
    (∐ fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) ≅ ModuleCat.of R (J →₀ R) :=
  IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) (isColimitFinsuppCofan R J)

@[simp]
theorem sigmaULiftIsoFinsupp_hom_apply (R : Type) [CommRing R] (J : Type u) (i : J) (r : R) :
    (sigmaULiftIsoFinsupp R J).hom
      (Sigma.ι (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) i (ULift.up r)) =
      Finsupp.single i r := by
  have h := congrArg (fun φ : ModuleCat.of R (ULift.{u} R) ⟶ ModuleCat.of R (J →₀ R) ↦
    φ (ULift.up r))
    (IsColimit.comp_coconePointUniqueUpToIso_hom
      (coproductIsCoproduct (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)))
      (isColimitFinsuppCofan R J) ⟨i⟩)
  simpa [sigmaULiftIsoFinsupp] using h

@[simp]
theorem sigmaULiftIsoFinsupp_inv_single (R : Type) [CommRing R] (J : Type u) (i : J) (r : R) :
    (sigmaULiftIsoFinsupp R J).inv (Finsupp.single i r) =
      Sigma.ι (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) i (ULift.up r) := by
  have h := congrArg (sigmaULiftIsoFinsupp R J).inv (sigmaULiftIsoFinsupp_hom_apply R J i r)
  simpa using h.symm

def singularChainComplexIsoConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    singularChainComplex R X ≅ concreteSingularChainComplex R X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (sigmaULiftIsoFinsupp R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)) ≪≫
        LinearEquiv.toModuleIso
          (Finsupp.domLCongr (R := R) (M := R) (TopCat.toSSetObjEquiv (TopCat.of X) _)))
    (fun i j hij ↦ by
      change j + 1 = i at hij
      subst hij
      apply SSet.chainComplex_hom_ext
      intro x
      change (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
          ((sigmaULiftIsoFinsupp R _ ≪≫
            LinearEquiv.toModuleIso (Finsupp.domLCongr (R := R) (M := R)
              (TopCat.toSSetObjEquiv (TopCat.of X) _))).hom ≫
            (concreteSingularChainComplex R X).d (j + 1) j) =
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
          ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R (ULift.{u} R))).d
            (j + 1) j) ≫
          (sigmaULiftIsoFinsupp R _ ≪≫
            LinearEquiv.toModuleIso (Finsupp.domLCongr (R := R) (M := R)
              (TopCat.toSSetObjEquiv (TopCat.of X) _))).hom
      erw [SSet.ιChainComplex_d, Preadditive.sum_comp, concreteSingularChainComplex_d_succ]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨r⟩ ↦ ?_
      simp only [ModuleCat.hom_sum, Iso.trans_hom, LinearEquiv.toModuleIso_hom,
        SSet.ιChainComplex, LinearMap.sum_apply]
      erw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp]
      simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have h1 : ∀ (k : ℕ) (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
          (sigmaULiftIsoFinsupp R _).hom.hom
            ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) y).hom (ULift.up r)) =
            Finsupp.single y r :=
        fun _ y ↦ sigmaULiftIsoFinsupp_hom_apply R _ y r
      erw [h1 (j + 1) x, Finsupp.domLCongr_single, concreteBoundary_single]
      refine Finset.sum_congr (M := ConcreteChain R X j) rfl fun k _ ↦ ?_
      erw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, ModuleCat.hom_comp, ModuleCat.hom_comp]
      simp only [ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      erw [h1 j ((TopCat.toSSet.obj (TopCat.of X)).δ k x), Finsupp.domLCongr_single]
      have hδ : TopCat.toSSetObjEquiv (TopCat.of X) _
          ((TopCat.toSSet.obj (TopCat.of X)).δ k x) =
          (TopCat.toSSetObjEquiv (TopCat.of X) _ x).comp (stdFaceMap k) := by
        ext t
        exact TopCat.toSSetObjEquiv_δ_apply x k t
      rw [hδ, ← Int.cast_smul_eq_zsmul R]
      simp)

theorem singularChainComplexIsoConcrete_hom_f_ι_apply (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (r : R) :
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      (singularChainComplexIsoConcrete R X).hom.f n).hom (ULift.up r) =
      Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) _ x) r := by
  have h1 : (sigmaULiftIsoFinsupp R _).hom.hom
      ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) x).hom (ULift.up r)) =
      Finsupp.single x r :=
    sigmaULiftIsoFinsupp_hom_apply R _ x r
  change (Finsupp.domLCongr (R := R) (M := R) (TopCat.toSSetObjEquiv (TopCat.of X) _))
      ((sigmaULiftIsoFinsupp R _).hom.hom
        ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) x).hom (ULift.up r))) = _
  rw [h1, Finsupp.domLCongr_single]

theorem singularChainComplexIsoConcrete_naturality (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f) ≫
      (singularChainComplexIsoConcrete R Y).hom =
    (singularChainComplexIsoConcrete R X).hom ≫ concreteSingularChainMap R f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply SSet.chainComplex_hom_ext
  intro x
  change ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of R (ULift.{u} R))).f n) ≫
      ((singularChainComplexIsoConcrete R Y).hom).f n =
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      ((singularChainComplexIsoConcrete R X).hom).f n) ≫ (concreteSingularChainMap R f).f n
  rw [SSet.ι_chainComplexMap_f]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun ⟨r⟩ ↦ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, singularChainComplexIsoConcrete_hom_f_ι_apply,
    singularChainComplexIsoConcrete_hom_f_ι_apply]
  simp only [concreteSingularChainMap_f, ModuleCat.hom_ofHom, concreteMapChain_single]
  rfl

def singularHomologyIsoConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) :
    SingularHomology R X n ≅ (concreteSingularChainComplex R X).homology n :=
  HomologicalComplex.homologyMapIso (singularChainComplexIsoConcrete R X) n

end ConcreteChainComplex

theorem weights_stdFaceMap_apply {n : ℕ} (k : Fin (n + 2))
    (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 2)) :
    (stdFaceMap k t) j =
      ∑ i : Fin (n + 1), if k.succAbove i = j then t i else 0 := by
  change (stdSimplex.map k.succAbove t) j = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

theorem continuous_stdSimplex_weights_apply {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun u : stdSimplex ℝ (Fin (n + 1)) ↦ u i) :=
  (continuous_apply i).comp continuous_subtype_val

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology

open scoped Simplicial

namespace TopologyByExample

universe u v

section BarycentricSubdivision

def affineSimplexFun {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (t : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun j ↦ ∑ i, t i * w i j, fun j ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (stdSimplex.zero_le t i) (stdSimplex.zero_le (w i) j), by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
      exact stdSimplex.sum_eq_one t⟩

def affineSimplex {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (m + 1))) where
  toFun := affineSimplexFun w
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
      (continuous_stdSimplex_weights_apply i).mul continuous_const

@[simp]
theorem affineSimplex_weights_apply {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (m + 1)) :
    (affineSimplex w t) j = ∑ i : Fin (n + 1), t i * (w i) j := by
  rfl

@[simp]
theorem affineSimplex_single {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 1)) :
    affineSimplex w (stdSimplex.vertex k) = w k := by
  ext j
  rw [affineSimplex_weights_apply]
  simp only [stdSimplex.vertex_coe, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp]
theorem affineSimplex_stdVertex (n : ℕ) :
    affineSimplex (stdSimplex.vertex : Fin (n + 1) → stdSimplex ℝ (Fin (n + 1))) =
      ContinuousMap.id _ := by
  ext t j
  rw [affineSimplex_weights_apply]
  simp only [stdSimplex.vertex_coe, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ContinuousMap.id_apply]

theorem affineSimplex_comp_stdFaceMap {m n : ℕ} (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (affineSimplex w).comp (stdFaceMap k) = affineSimplex (w ∘ k.succAbove) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex_weights_apply, Function.comp_apply]
  simp_rw [weights_stdFaceMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem affineSimplex_comp_affineSimplex {m n p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1)))
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    (affineSimplex u).comp (affineSimplex w) = affineSimplex (fun i ↦ affineSimplex u (w i)) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex_weights_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

def barycenterOf {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    stdSimplex ℝ (Fin (m + 1)) :=
  affineSimplex w stdSimplex.barycenter

theorem barycenterOf_weights_apply {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (j : Fin (m + 1)) :
    (barycenterOf w) j = ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), (w i) j := by
  rw [barycenterOf, affineSimplex_weights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (↑(Fintype.card (Fin (n + 1))) : ℝ)⁻¹ * _ = _
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]

theorem affineSimplex_barycenterOf {m n p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1)))
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    affineSimplex u (barycenterOf w) = barycenterOf (fun i ↦ affineSimplex u (w i)) := by
  have h := ContinuousMap.congr_fun (affineSimplex_comp_affineSimplex u w) stdSimplex.barycenter
  exact h

abbrev AffineChain (R : Type) [CommRing R] (m n : ℕ) : Type :=
  (Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) →₀ R

def affineBoundary (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m (n + 1) →ₗ[R] AffineChain R m n :=
  Finsupp.lsum R fun w ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) (1 : R))

@[simp]
theorem affineBoundary_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineBoundary R m n (Finsupp.single w r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) r := by
  simp only [affineBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem affineBoundary_comp_affineBoundary (R : Type) [CommRing R] (m n : ℕ) :
    (affineBoundary R m n).comp (affineBoundary R m (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    affineBoundary_single, map_sum, map_smul]
  refine alternating_faces_cancel R n
    (fun i j ↦ Finsupp.single ((w ∘ i.succAbove) ∘ j.succAbove) r) ?_
  intro i j
  exact congrArg (fun g ↦ Finsupp.single (w ∘ g) r)
    (funext (Fin.succAbove_succAbove_succAbove_predAbove i j))

def evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m n →ₗ[R] ConcreteChain R (stdSimplex ℝ (Fin (m + 1))) n :=
  Finsupp.lmapDomain R R (affineSimplex (m := m) (n := n))

@[simp]
theorem evalAffine_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    evalAffine R m n (Finsupp.single w r) = Finsupp.single (affineSimplex w) r :=
  Finsupp.mapDomain_single

theorem concreteBoundary_comp_evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    (concreteBoundary R (stdSimplex ℝ (Fin (m + 1))) n).comp (evalAffine R m (n + 1)) =
      (evalAffine R m n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, evalAffine_single,
    concreteBoundary_single, affineBoundary_single, map_sum, map_smul,
    affineSimplex_comp_stdFaceMap]

def pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R p n :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)) ↦
    fun i ↦ affineSimplex u (w i))

@[simp]
theorem pushAff_single (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    pushAff R u n (Finsupp.single w r) =
      Finsupp.single (fun i ↦ affineSimplex u (w i)) r :=
  Finsupp.mapDomain_single

theorem evalAffine_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (evalAffine R p n).comp (pushAff R u n) =
      (concreteMapChain R (affineSimplex u) n).comp (evalAffine R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, evalAffine_single,
    concreteMapChain_single, affineSimplex_comp_affineSimplex]

theorem affineBoundary_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (affineBoundary R p n).comp (pushAff R u (n + 1)) =
      (pushAff R u n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, affineBoundary_single,
    map_sum, map_smul]
  rfl

def coneAff (R : Type) [CommRing R] (m : ℕ) (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R m (n + 1) :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)) ↦ Fin.cons b w)

@[simp]
theorem coneAff_single (R : Type) [CommRing R] (m : ℕ)
    (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    coneAff R m b n (Finsupp.single w r) = Finsupp.single (Fin.cons b w) r :=
  Finsupp.mapDomain_single

theorem pushAff_comp_coneAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1)))
    (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    (pushAff R u (n + 1)).comp (coneAff R m b n) =
      (coneAff R p (affineSimplex u b) n).comp (pushAff R u n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, coneAff_single, pushAff_single]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

def affineAug (R : Type) [CommRing R] (m : ℕ) : AffineChain R m 0 →ₗ[R] R :=
  Finsupp.lsum R fun _ ↦ LinearMap.id

@[simp]
theorem affineAug_single (R : Type) [CommRing R] (m : ℕ)
    (w : Fin 1 → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineAug R m (Finsupp.single w r) = r := by
  simp only [affineAug, Nat.reduceAdd, Finsupp.coe_lsum, LinearMap.id_coe, id_eq,
      Finsupp.sum_single_index]

theorem affineAug_comp_affineBoundary (R : Type) [CommRing R] (m : ℕ) :
    (affineAug R m).comp (affineBoundary R m 0) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      affineBoundary_single, Finsupp.smul_single, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
      Fin.succAbove_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, Nat.mod_succ,
      pow_one, neg_mul, Finsupp.single_neg, map_add, affineAug_single, map_neg, add_neg_cancel,
      LinearMap.zero_comp, LinearMap.zero_apply]

theorem affineBoundary_zero_coneAff (R : Type) [CommRing R] (m : ℕ)
    (b : stdSimplex ℝ (Fin (m + 1))) (c : AffineChain R m 0) :
    affineBoundary R m 0 (coneAff R m b 0 c) =
      c - affineAug R m c • Finsupp.single (fun _ : Fin 1 ↦ b) (1 : R) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy ↦ by
    simp only [map_add, hx, hy, add_smul]
    abel) fun w r ↦ ?_
  rw [coneAff_single, affineBoundary_single, Fin.sum_univ_two, affineAug_single]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  have h0 : Fin.cons b w ∘ (0 : Fin 2).succAbove = w := by
    funext i; fin_cases i; rfl
  have h1 : Fin.cons b w ∘ (1 : Fin 2).succAbove = fun _ ↦ b := by
    funext i; fin_cases i; rfl
  rw [h0, h1]

theorem affineBoundary_succ_coneAff (R : Type) [CommRing R] (m : ℕ)
    (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) (c : AffineChain R m (n + 1)) :
    affineBoundary R m (n + 1) (coneAff R m b (n + 1) c) =
      c - coneAff R m b n (affineBoundary R m n c) := by
  refine Finsupp.induction_linear c (by simp only [map_zero, sub_self]) (fun x y hx hy ↦ by
    simp only [map_add, hx, hy]
    abel) fun w r ↦ ?_
  rw [coneAff_single, affineBoundary_single, Fin.sum_univ_succ, affineBoundary_single, map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, map_smul, coneAff_single, ← sub_eq_add_neg]
  have h0 : Fin.cons b w ∘ (0 : Fin (n + 3)).succAbove = w := by
    funext i; simp only [Fin.succAbove_zero, Function.comp_apply, Fin.cons_succ]
  have hs : ∀ j : Fin (n + 2),
      Fin.cons b w ∘ j.succ.succAbove = Fin.cons b (w ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Fin.succAbove_ne_zero_zero, Fin.cons_zero]
    · intro k
      simp only [Function.comp_apply, Fin.cons_succ]
      have hsub : j.succ.succAbove k.succ = (j.succAbove k).succ := by
        simp only [Fin.succAbove]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Fin.castSucc_lt_iff_succ_le.mpr (by
            have := Fin.lt_def.mp h1; simp [Fin.le_def] at *; omega))
        · exfalso; exact h1 (by
            have := Fin.lt_def.mp h2; simp [Fin.lt_def] at *; omega)
        · rfl
      rw [hsub, Fin.cons_succ]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs j]

private theorem mem_support_finset_sum {α ι M : Type*} [AddCommMonoid M]
    {S : Finset ι} {f : ι → α →₀ M} {x : α} (hx : x ∈ (∑ i ∈ S, f i).support) :
    ∃ i ∈ S, x ∈ (f i).support := by
  by_contra h
  push Not at h
  have h0 : (∑ i ∈ S, f i) x = 0 := by
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero]
    intro i hi
    exact Finsupp.notMem_support_iff.mp (h i hi)
  exact Finsupp.mem_support_iff.mp hx h0

def sdAff (R : Type) [CommRing R] (m : ℕ) :
    ∀ n : ℕ, AffineChain R m n →ₗ[R] AffineChain R m n :=
  fun n ↦ match n with
  | 0 => LinearMap.id
  | n + 1 =>
      Finsupp.lsum R fun w ↦
        LinearMap.smulRight (LinearMap.id (R := R) (M := R))
          (coneAff R m (barycenterOf w) n (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))))

@[simp]
theorem sdAff_zero (R : Type) [CommRing R] (m : ℕ) :
    sdAff R m 0 = LinearMap.id := rfl

theorem sdAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    sdAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) n
        (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp only [sdAff, affineBoundary_single, Finsupp.smul_single, smul_eq_mul, mul_one, map_sum,
      Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq, zero_smul,
      Finsupp.sum_single_index]

theorem affineBoundary_comp_sdAff (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    (affineBoundary R m n).comp (sdAff R m (n + 1)) =
      (sdAff R m n).comp (affineBoundary R m n) := by
  induction n with
  | zero =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, sdAff_zero,
        LinearMap.id_apply, map_smul, affineBoundary_zero_coneAff]
      have haug : affineAug R m (affineBoundary R m 0 (Finsupp.single w 1)) = 0 :=
        LinearMap.congr_fun (affineAug_comp_affineBoundary R m) (Finsupp.single w 1)
      rw [haug, zero_smul, sub_zero, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, map_smul,
        affineBoundary_succ_coneAff]
      have hdd : affineBoundary R m n (sdAff R m (n + 1)
          (affineBoundary R m (n + 1) (Finsupp.single w 1))) = 0 := by
        have h1 := LinearMap.congr_fun ih (affineBoundary R m (n + 1) (Finsupp.single w 1))
        have h2 := LinearMap.congr_fun
          (affineBoundary_comp_affineBoundary R m n) (Finsupp.single w 1)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
        rw [h1, h2, map_zero]
      rw [hdd, map_zero, sub_zero, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul,
        mul_one]

theorem pushAff_comp_sdAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (pushAff R u n).comp (sdAff R m n) = (sdAff R p n).comp (pushAff R u n) := by
  induction n with
  | zero =>
      simp only [Nat.reduceAdd, sdAff, LinearMap.comp_id, LinearMap.id_comp]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, pushAff_single,
        map_smul]
      congr 1
      have h1 := LinearMap.congr_fun (pushAff_comp_coneAff R u (barycenterOf w) n)
        (sdAff R m n (affineBoundary R m n (Finsupp.single w 1)))
      have h2 := LinearMap.congr_fun ih (affineBoundary R m n (Finsupp.single w 1))
      have h3 := LinearMap.congr_fun (affineBoundary_comp_pushAff R u n) (Finsupp.single w 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h1 h2 h3
      rw [h1, h2, ← h3, affineSimplex_barycenterOf]

def homotopyAff (R : Type) [CommRing R] (m : ℕ) :
    ∀ n : ℕ, AffineChain R m n →ₗ[R] AffineChain R m (n + 1) :=
  fun n ↦ match n with
  | 0 => 0
  | n + 1 =>
      Finsupp.lsum R fun w ↦
        LinearMap.smulRight (LinearMap.id (R := R) (M := R))
          (coneAff R m (barycenterOf w) (n + 1)
            (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
              homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1))))

theorem homotopyAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    homotopyAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) (n + 1)
        (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
          homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp only [homotopyAff, affineBoundary_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_sum, map_sub, coneAff_single, Finsupp.coe_lsum, LinearMap.coe_smulRight,
      LinearMap.id_coe, id_eq, zero_smul, Finsupp.sum_single_index]

theorem homotopyAff_identity (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    (affineBoundary R m (n + 1)).comp (homotopyAff R m (n + 1)) +
      (homotopyAff R m n).comp (affineBoundary R m n) =
    LinearMap.id - sdAff R m (n + 1) := by
  induction n with
  | zero =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Finsupp.lsingle_apply]
      rw [homotopyAff_succ_single]
      have h0_zero : homotopyAff R m 0 = 0 := rfl
      rw [h0_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, sub_zero, map_smul,
        affineBoundary_succ_coneAff]
      have h0 :
          affineBoundary R m 0 (Finsupp.single w 1 - sdAff R m 1 (Finsupp.single w 1)) = 0 := by
        rw [map_sub]
        have hsd := LinearMap.congr_fun (affineBoundary_comp_sdAff R m 0) (Finsupp.single w 1)
        simp only [LinearMap.comp_apply, sdAff_zero, LinearMap.id_apply] at hsd
        rw [hsd, sub_self]
      rw [h0, map_zero, sub_zero, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
        ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Finsupp.lsingle_apply, homotopyAff_succ_single, map_smul,
        affineBoundary_succ_coneAff]
      have hinner : affineBoundary R m (n + 1)
          (Finsupp.single w 1 - sdAff R m (n + 2) (Finsupp.single w 1) -
            homotopyAff R m (n + 1) (affineBoundary R m (n + 1) (Finsupp.single w 1))) = 0 := by
        rw [map_sub, map_sub]
        have hsd := LinearMap.congr_fun (affineBoundary_comp_sdAff R m (n + 1)) (Finsupp.single w 1)
        have hih := LinearMap.congr_fun ih (affineBoundary R m (n + 1) (Finsupp.single w 1))
        have hdd := LinearMap.congr_fun (affineBoundary_comp_affineBoundary R m n)
          (Finsupp.single w 1)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.zero_apply] at hsd hih hdd
        rw [hdd, map_zero, add_zero] at hih
        rw [hsd, hih, sub_self]
      rw [hinner, map_zero, sub_zero, smul_sub, smul_sub]
      have hr1 : r • Finsupp.single w (1 : R) = Finsupp.single w r := by simp only [
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [← map_smul, ← map_smul, ← map_smul, hr1]
      abel

theorem pushAff_comp_homotopyAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (pushAff R u (n + 1)).comp (homotopyAff R m n) =
      (homotopyAff R p n).comp (pushAff R u n) := by
  induction n with
  | zero =>
      simp only [Nat.reduceAdd, homotopyAff, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, homotopyAff_succ_single,
        pushAff_single, map_smul]
      congr 1
      have h1 := LinearMap.congr_fun (pushAff_comp_coneAff R u (barycenterOf w) (n + 1))
        (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
          homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1)))
      have hsd := LinearMap.congr_fun (pushAff_comp_sdAff R u (n + 1)) (Finsupp.single w 1)
      have hih := LinearMap.congr_fun ih (affineBoundary R m n (Finsupp.single w 1))
      have hbd := LinearMap.congr_fun (affineBoundary_comp_pushAff R u n) (Finsupp.single w 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h1 hsd hih hbd
      rw [h1, map_sub (pushAff R u (n + 1)), map_sub (pushAff R u (n + 1)), pushAff_single, hsd,
        hih, ← hbd, affineSimplex_barycenterOf]

def simplexDist {m : ℕ} (x y : stdSimplex ℝ (Fin (m + 1))) : ℝ :=
  dist (fun j ↦ x j) (fun j ↦ y j)

theorem simplexDist_le_iff {m : ℕ} {x y : stdSimplex ℝ (Fin (m + 1))} {d : ℝ} (hd : 0 ≤ d) :
    simplexDist x y ≤ d ↔ ∀ j : Fin (m + 1), |x j - y j| ≤ d := by
  simp only [simplexDist, dist_pi_le_iff hd, Real.dist_eq]

def HasMesh {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (d : ℝ) : Prop :=
  ∀ i j : Fin (n + 1), simplexDist (w i) (w j) ≤ d

def InSimplexHull {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (p : stdSimplex ℝ (Fin (m + 1))) : Prop :=
  ∃ t : stdSimplex ℝ (Fin (n + 1)), affineSimplex w t = p

theorem simplexDist_affineSimplex_le {m n : ℕ} {w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))}
    {d : ℝ} (hd : 0 ≤ d) (hw : HasMesh w d) (t₁ t₂ : stdSimplex ℝ (Fin (n + 1))) :
    simplexDist (affineSimplex w t₁) (affineSimplex w t₂) ≤ d := by
  rw [simplexDist_le_iff hd]
  intro k
  rw [affineSimplex_weights_apply, affineSimplex_weights_apply]
  have hdiff :
      (∑ i : Fin (n + 1), t₁ i * (w i) k) -
        (∑ j : Fin (n + 1), t₂ j * (w j) k) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (t₁ i * t₂ j) * ((w i) k - (w j) k) := by
    have h1 : ∑ i : Fin (n + 1), t₁ i * (w i) k =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t₁ i * t₂ j) * (w i) k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htot := stdSimplex.sum_eq_one t₂
      calc t₁ i * (w i) k
          = (t₁ i * (∑ j, t₂ j)) * (w i) k := by rw [htot, mul_one]
        _ = ∑ j, (t₁ i * t₂ j) * (w i) k := by
            rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∑ j : Fin (n + 1), t₂ j * (w j) k =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t₁ i * t₂ j) * (w j) k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htot := stdSimplex.sum_eq_one t₁
      calc t₂ j * (w j) k
          = ((∑ i, t₁ i) * t₂ j) * (w j) k := by rw [htot, one_mul]
        _ = ∑ i, (t₁ i * t₂ j) * (w j) k := by
            rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  calc |∑ i, ∑ j, (t₁ i * t₂ j) * ((w i) k - (w j) k)|
      ≤ ∑ i, |∑ j, (t₁ i * t₂ j) * ((w i) k - (w j) k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(t₁ i * t₂ j) * ((w i) k - (w j) k)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (t₁ i * t₂ j) * d := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (stdSimplex.zero_le t₁ i) (stdSimplex.zero_le t₂ j))]
        exact mul_le_mul_of_nonneg_left ((simplexDist_le_iff hd).mp (hw i j) k)
          (mul_nonneg (stdSimplex.zero_le t₁ i) (stdSimplex.zero_le t₂ j))
    _ = d := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, stdSimplex.sum_eq_one t₂, mul_one,
          stdSimplex.sum_eq_one t₁, one_mul]

theorem simplexDist_barycenterOf_le {m n : ℕ} {w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))}
    {d : ℝ} (hd : 0 ≤ d) (hw : HasMesh w d) {p : stdSimplex ℝ (Fin (m + 1))}
    (hp : InSimplexHull w p) :
    simplexDist (barycenterOf w) p ≤ ((n : ℝ) / (n + 1 : ℝ)) * d := by
  have hfrac_nonneg : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) * d :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) hd
  
  have hvertex : ∀ i : Fin (n + 1),
      simplexDist (barycenterOf w) (w i) ≤ ((n : ℝ) / (n + 1 : ℝ)) * d := by
    intro i
    rw [simplexDist_le_iff hfrac_nonneg]
    intro k
    rw [barycenterOf_weights_apply]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiff :
        (n + 1 : ℝ)⁻¹ * (∑ j : Fin (n + 1), (w j) k) - (w i) k =
        (n + 1 : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, ((w j) k - (w i) k) := by
      have hcard : (∑ _ : Fin (n + 1), (w i) k) = (n + 1 : ℝ) * (w i) k := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
      have hsum_sub :
          (∑ j : Fin (n + 1), (w j) k) - (n + 1 : ℝ) * (w i) k =
          ∑ j ∈ Finset.univ.erase i, ((w j) k - (w i) k) := by
        rw [← hcard, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          sub_self, zero_add]
      rw [← hsum_sub, mul_sub, inv_mul_cancel_left₀ (ne_of_gt hpos)]
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    calc (n + 1 : ℝ)⁻¹ * |∑ j ∈ Finset.univ.erase i, ((w j) k - (w i) k)|
        ≤ (n + 1 : ℝ)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, |(w j) k - (w i) k| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n + 1 : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.erase i, d := by
          gcongr with j _
          exact (simplexDist_le_iff hd).mp (hw j i) k
      _ = ((n : ℝ) / (n + 1 : ℝ)) * d := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, div_eq_inv_mul]
          ring
  rcases hp with ⟨t, rfl⟩
  rw [simplexDist_le_iff hfrac_nonneg]
  intro k
  rw [affineSimplex_weights_apply]
  have hdiff :
      (barycenterOf w) k - (∑ i : Fin (n + 1), t i * (w i) k) =
      ∑ i : Fin (n + 1), t i * ((barycenterOf w) k - (w i) k) := by
    have h1 : (barycenterOf w) k =
        ∑ i : Fin (n + 1), t i * (barycenterOf w) k := by
      rw [← Finset.sum_mul, stdSimplex.sum_eq_one t, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdiff]
  calc |∑ i, t i * ((barycenterOf w) k - (w i) k)|
      ≤ ∑ i, |t i * ((barycenterOf w) k - (w i) k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t i * (((n : ℝ) / (n + 1 : ℝ)) * d) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (stdSimplex.zero_le t i)]
        exact mul_le_mul_of_nonneg_left ((simplexDist_le_iff hfrac_nonneg).mp (hvertex i) k)
          (stdSimplex.zero_le t i)
    _ = ((n : ℝ) / (n + 1 : ℝ)) * d := by
        rw [← Finset.sum_mul, stdSimplex.sum_eq_one t, one_mul]

theorem sdAff_support_props (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    ∀ (w u : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))),
      u ∈ (sdAff R m n (Finsupp.single w 1)).support →
      (∀ a : Fin (n + 1), InSimplexHull w (u a)) ∧
      (∀ d : ℝ, 0 ≤ d → HasMesh w d → HasMesh u (((n : ℝ) / (n + 1 : ℝ)) * d)) := by
  induction n with
  | zero =>
      intro w u hu
      simp only [sdAff_zero, LinearMap.id_apply] at hu
      have hwu : w = u := by
        by_contra hne
        have : (Finsupp.single w (1 : R)) u = 0 := Finsupp.single_eq_of_ne (Ne.symm hne)
        exact Finsupp.mem_support_iff.mp hu this
      subst hwu
      refine ⟨fun a ↦ ⟨stdSimplex.vertex a, affineSimplex_single w a⟩, fun d _ _ i j ↦ ?_⟩
      fin_cases i; fin_cases j
      simp only [simplexDist, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, dist_self,
          CharP.cast_eq_zero, zero_add, div_one, zero_mul, Std.le_refl]
  | succ n ih =>
      intro w u hu
      classical
      rw [sdAff_succ_single, one_smul, affineBoundary_single, map_sum, map_sum] at hu
      obtain ⟨k, _, hk⟩ := mem_support_finset_sum hu
      rw [map_smul, map_smul] at hk
      have hk' := Finsupp.support_smul hk
      change u ∈ (Finsupp.mapDomain (Fin.cons (barycenterOf w))
        (sdAff R m n (Finsupp.single (w ∘ k.succAbove) 1))).support at hk'
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk')
      have ih' := ih (w ∘ k.succAbove) u' hu'
      have hface_hull : ∀ p, InSimplexHull (w ∘ k.succAbove) p → InSimplexHull w p := by
        rintro p ⟨t, rfl⟩
        refine ⟨stdFaceMap k t, ?_⟩
        exact ContinuousMap.congr_fun (affineSimplex_comp_stdFaceMap w k) t
      refine ⟨fun a ↦ ?_, fun d hd hw i j ↦ ?_⟩
      · refine Fin.cases ?_ ?_ a
        · exact ⟨stdSimplex.barycenter, rfl⟩
        · intro a'
          exact hface_hull (u' a') (ih'.1 a')
      · have hface_mesh : HasMesh (w ∘ k.succAbove) d :=
          fun a b ↦ hw (k.succAbove a) (k.succAbove b)
        have hfrac :
            (n : ℝ) / (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero, simplexDist, dist_self]
          positivity
        · intro j'
          simpa only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_one,
              ge_iff_le] using simplexDist_barycenterOf_le hd hw (hface_hull (u' j') (ih'.1 j'))
        · intro i'
          have hsymm : simplexDist (u' i') (barycenterOf w) =
              simplexDist (barycenterOf w) (u' i') := dist_comm _ _
          simpa only [Fin.cons_succ, Fin.cons_zero, hsymm, Nat.cast_add, Nat.cast_one,
              ge_iff_le] using simplexDist_barycenterOf_le hd hw (hface_hull (u' i') (ih'.1 i'))
        · intro i' j'
          simpa using (ih'.2 d hd hface_mesh _ _).trans
            (mul_le_mul_of_nonneg_right hfrac hd)

theorem sdAff_pow_support_mesh (R : Type) [CommRing R] (m n : ℕ) (k : ℕ) :
    ∀ (w u : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))),
      u ∈ (((sdAff R m n) ^ k) (Finsupp.single w 1)).support →
      ∀ d : ℝ, 0 ≤ d → HasMesh w d → HasMesh u (((n : ℝ) / (n + 1 : ℝ)) ^ k * d) := by
  induction k with
  | zero =>
      intro w u hu d _ hw
      simp only [pow_zero] at hu
      have hwu : w = u := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hu (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hwu
      simpa only [pow_zero, one_mul] using hw
  | succ k ih =>
      intro w u hu d hd hw
      rw [pow_succ', Module.End.mul_apply] at hu
      have hexp : ((sdAff R m n) ^ k) (Finsupp.single w 1) =
          ∑ v ∈ (((sdAff R m n) ^ k) (Finsupp.single w 1)).support,
            (((sdAff R m n) ^ k) (Finsupp.single w 1) v) • Finsupp.single v (1 : R) := by
        conv_lhs => rw [← Finsupp.sum_single (((sdAff R m n) ^ k) (Finsupp.single w 1))]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hexp, map_sum] at hu
      obtain ⟨v, hv, hvu⟩ := mem_support_finset_sum hu
      rw [map_smul] at hvu
      have hvu' := Finsupp.support_smul hvu
      have hv_mesh := ih w v hv d hd hw
      have hd' : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k * d :=
        mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) k) hd
      have hu_mesh := (sdAff_support_props R m n v u hvu').2 _ hd' hv_mesh
      intro i j
      calc simplexDist (u i) (u j)
          ≤ ((n : ℝ) / (n + 1 : ℝ)) * (((n : ℝ) / (n + 1 : ℝ)) ^ k * d) := hu_mesh i j
        _ = ((n : ℝ) / (n + 1 : ℝ)) ^ (k + 1) * d := by rw [pow_succ']; ring

def sdSingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single stdSimplex.vertex 1))))

theorem sdSingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    sdSingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single stdSimplex.vertex 1))) := by
  simp only [sdSingular, Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq,
      zero_smul, Finsupp.sum_single_index]

theorem sdSingular_zero (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    sdSingular R X 0 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      sdSingular_single, sdAff_zero, LinearMap.id_coe, id_eq, evalAffine_single,
      affineSimplex_stdVertex, concreteMapChain_single, ContinuousMap.comp_id, Finsupp.smul_single,
      smul_eq_mul, mul_one, LinearMap.id_comp]

theorem concreteBoundary_comp_sdSingular (R : Type) [CommRing R] (X : Type u)
    [TopologicalSpace X] (n : ℕ) :
    (concreteBoundary R X n).comp (sdSingular R X (n + 1)) =
      (sdSingular R X n).comp (concreteBoundary R X n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdSingular_single,
    concreteBoundary_single, map_smul, map_sum]
  rw [← LinearMap.comp_apply, concreteBoundary_comp_mapChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (concreteBoundary _ _ _), concreteBoundary_comp_evalAffine,
    LinearMap.comp_apply, ← LinearMap.comp_apply (affineBoundary _ _ _),
    affineBoundary_comp_sdAff,
    LinearMap.comp_apply, affineBoundary_single, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul]
  have hface : (stdSimplex.vertex : Fin (n + 2) → _) ∘ i.succAbove =
      fun j ↦
        affineSimplex (fun k ↦ stdSimplex.vertex (i.succAbove k)) (stdSimplex.vertex j) := by
    funext j; simp only [Function.comp_apply, affineSimplex_single]
  have haff_face :
      affineSimplex (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) =
      stdFaceMap i := by
    have h := affineSimplex_comp_stdFaceMap (stdSimplex.vertex : Fin (n + 2) → _) i
    rw [affineSimplex_stdVertex, ContinuousMap.id_comp] at h
    exact h.symm
  have hpush : sdAff R (n + 1) n (Finsupp.single (stdSimplex.vertex ∘ i.succAbove) (1 : R)) =
      pushAff R (fun k ↦ stdSimplex.vertex (i.succAbove k)) n
        (sdAff R n n (Finsupp.single stdSimplex.vertex 1)) := by
    have h := LinearMap.congr_fun
      (pushAff_comp_sdAff R
        (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) n)
      (Finsupp.single stdSimplex.vertex 1)
    simp only [LinearMap.comp_apply, pushAff_single] at h
    rw [hface]
    exact h.symm
  rw [hpush]
  have hev := LinearMap.congr_fun
    (evalAffine_comp_pushAff R
      (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) n)
    (sdAff R n n (Finsupp.single stdSimplex.vertex 1))
  simp only [LinearMap.comp_apply] at hev
  rw [hev, haff_face, concreteMapChain_comp, LinearMap.comp_apply, smul_comm]

def homotopySingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))))

theorem homotopySingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    homotopySingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))) := by
  simp only [homotopySingular, Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq,
      zero_smul, Finsupp.sum_single_index]

theorem homotopySingular_identity (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) :
    (concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1)) +
      (homotopySingular R X n).comp (concreteBoundary R X n) =
    LinearMap.id - sdSingular R X (n + 1) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Finsupp.lsingle_apply, homotopySingular_single, concreteBoundary_single, sdSingular_single,
    map_smul, map_sum]
  rw [← LinearMap.comp_apply, concreteBoundary_comp_mapChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (concreteBoundary _ _ _), concreteBoundary_comp_evalAffine,
    LinearMap.comp_apply]
  
  have hsecond :
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        (r • concreteMapChain R (s.comp (stdFaceMap i)) (n + 1)
          (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1)))) =
      r • concreteMapChain R s (n + 1)
        (evalAffine R (n + 1) (n + 1)
          (homotopyAff R (n + 1) n (affineBoundary R (n + 1) n
            (Finsupp.single stdSimplex.vertex 1)))) := by
    rw [affineBoundary_single, map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul]
    have hface : (stdSimplex.vertex : Fin (n + 2) → _) ∘ i.succAbove =
        fun j ↦
          affineSimplex (fun k ↦ stdSimplex.vertex (i.succAbove k)) (stdSimplex.vertex j) := by
      funext j; simp only [Function.comp_apply, affineSimplex_single]
    have haff_face :
        affineSimplex (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) =
        stdFaceMap i := by
      have h := affineSimplex_comp_stdFaceMap (stdSimplex.vertex : Fin (n + 2) → _) i
      rw [affineSimplex_stdVertex, ContinuousMap.id_comp] at h
      exact h.symm
    have hpush : homotopyAff R (n + 1) n
          (Finsupp.single (stdSimplex.vertex ∘ i.succAbove) (1 : R)) =
        pushAff R (fun k ↦ stdSimplex.vertex (i.succAbove k)) (n + 1)
          (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1)) := by
      have h := LinearMap.congr_fun
        (pushAff_comp_homotopyAff R
          (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) n)
        (Finsupp.single stdSimplex.vertex 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h
      rw [hface]
      exact h.symm
    rw [hpush]
    have hev := LinearMap.congr_fun
      (evalAffine_comp_pushAff R
        (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k))
        (n + 1))
      (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))
    simp only [LinearMap.comp_apply] at hev
    rw [hev, haff_face, concreteMapChain_comp, LinearMap.comp_apply, smul_comm]
  rw [hsecond, ← smul_add, ← map_add, ← map_add]
  have hid := LinearMap.congr_fun (homotopyAff_identity R (n + 1) n)
    (Finsupp.single stdSimplex.vertex 1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at hid
  rw [hid, map_sub, map_sub, evalAffine_single, affineSimplex_stdVertex, concreteMapChain_single,
    ContinuousMap.comp_id, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

def homotopySingularIter (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n k : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  ∑ j ∈ Finset.range k, (homotopySingular R X n).comp ((sdSingular R X n) ^ j)

theorem concreteBoundary_comp_sdSingular_pow (R : Type) [CommRing R] (X : Type u)
    [TopologicalSpace X] (n k : ℕ) :
    (concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ k) =
      ((sdSingular R X n) ^ k).comp (concreteBoundary R X n) := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.id_comp]
  | succ k ih =>
      calc (concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ (k + 1))
          = ((concreteBoundary R X n).comp (sdSingular R X (n + 1))).comp
              ((sdSingular R X (n + 1)) ^ k) := by
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
        _ = (sdSingular R X n).comp
              ((concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ k)) := by
            rw [concreteBoundary_comp_sdSingular, LinearMap.comp_assoc]
        _ = (sdSingular R X n).comp
              (((sdSingular R X n) ^ k).comp (concreteBoundary R X n)) := by
            rw [ih]
        _ = ((sdSingular R X n) ^ (k + 1)).comp (concreteBoundary R X n) := by
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]

theorem homotopySingularIter_identity (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n k : ℕ) :
    (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
      (homotopySingularIter R X n k).comp (concreteBoundary R X n) =
    LinearMap.id - (sdSingular R X (n + 1)) ^ k := by
  induction k with
  | zero =>
      simp only [homotopySingularIter, Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero,
        LinearMap.zero_comp, add_zero, pow_zero, Module.End.one_eq_id]
      exact (sub_self
        (LinearMap.id : ConcreteChain R X (n + 1) →ₗ[R] ConcreteChain R X (n + 1))).symm
  | succ k ih =>
      simp only [homotopySingularIter, Finset.sum_range_succ, LinearMap.comp_add,
        LinearMap.add_comp]
      have hterm :
          (concreteBoundary R X (n + 1)).comp
              ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
            ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
              (concreteBoundary R X n) =
          (sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1) := by
        calc (concreteBoundary R X (n + 1)).comp
                ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n)
            = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1))).comp
                ((sdSingular R X (n + 1)) ^ k) +
              (homotopySingular R X n).comp
                (((sdSingular R X n) ^ k).comp (concreteBoundary R X n)) := by
              simp only [LinearMap.comp_assoc]
          _ = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1))).comp
                ((sdSingular R X (n + 1)) ^ k) +
              ((homotopySingular R X n).comp (concreteBoundary R X n)).comp
                ((sdSingular R X (n + 1)) ^ k) := by
              rw [← concreteBoundary_comp_sdSingular_pow, ← LinearMap.comp_assoc]
          _ = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1)) +
                (homotopySingular R X n).comp (concreteBoundary R X n)).comp
                ((sdSingular R X (n + 1)) ^ k) := by
              rw [LinearMap.add_comp]
          _ = (LinearMap.id - sdSingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k) := by
              rw [homotopySingular_identity]
          _ = (sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1) := by
              rw [LinearMap.sub_comp, LinearMap.id_comp, pow_succ', Module.End.mul_eq_comp]
      change (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
          (concreteBoundary R X (n + 1)).comp
            ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
          ((homotopySingularIter R X n k).comp (concreteBoundary R X n) +
            ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
              (concreteBoundary R X n)) = _
      calc (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
            (concreteBoundary R X (n + 1)).comp
              ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
            ((homotopySingularIter R X n k).comp (concreteBoundary R X n) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n))
          = ((concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
              (homotopySingularIter R X n k).comp (concreteBoundary R X n)) +
            ((concreteBoundary R X (n + 1)).comp
                ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n)) := by abel
        _ = (LinearMap.id - (sdSingular R X (n + 1)) ^ k) +
            ((sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1)) := by
            rw [ih, hterm]
        _ = LinearMap.id - (sdSingular R X (n + 1)) ^ (k + 1) := by abel

theorem sdSingular_pow_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n k : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((sdSingular R X n) ^ k) (Finsupp.single s 1) =
      concreteMapChain R s n
        (evalAffine R n n (((sdAff R n n) ^ k) (Finsupp.single stdSimplex.vertex 1))) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      generalize ((sdAff R n n) ^ k) (Finsupp.single stdSimplex.vertex (1 : R)) = c
      refine Finsupp.induction_linear c (by simp only [map_zero]) (fun a b ha hb ↦ by
        simp only [map_add, ha, hb]) fun w r ↦ ?_
      rw [evalAffine_single, concreteMapChain_single, sdSingular_single]
      have hpush := LinearMap.congr_fun (pushAff_comp_sdAff R w n)
        (Finsupp.single stdSimplex.vertex 1)
      simp only [LinearMap.comp_apply, pushAff_single] at hpush
      have hw : (fun i ↦ affineSimplex w (stdSimplex.vertex i)) = w := by
        funext i; simp only [affineSimplex_single]
      rw [hw] at hpush
      rw [show Finsupp.single w r = r • Finsupp.single w (1 : R) by simp, map_smul, map_smul,
        map_smul, ← hpush]
      have hev := LinearMap.congr_fun (evalAffine_comp_pushAff R w n)
        (sdAff R n n (Finsupp.single stdSimplex.vertex 1))
      simp only [LinearMap.comp_apply] at hev
      rw [hev, concreteMapChain_comp, LinearMap.comp_apply]

def IsSmallSimplex {X : Type u} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) : Prop :=
  Set.range s ⊆ U ∨ Set.range s ⊆ V

theorem isSmallSimplex_comp {X : Type u} [TopologicalSpace X] {U V : Set X} {m n : ℕ}
    {s : C(stdSimplex ℝ (Fin (n + 1)), X)} (hs : IsSmallSimplex U V s)
    (g : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) :
    IsSmallSimplex U V (s.comp g) := by
  have hsub : Set.range (s.comp g) ⊆ Set.range s := by
    rintro _ ⟨t, rfl⟩
    exact ⟨g t, rfl⟩
  rcases hs with hU | hV
  · exact Or.inl (hsub.trans hU)
  · exact Or.inr (hsub.trans hV)

theorem sdSingular_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (sdSingular R X n c).support, IsSmallSimplex U V t := by
  classical
  intro t ht
  have hexp : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rfl
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [sdSingular_single] at hts
  have hts' := Finsupp.support_smul hts
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hts')
  exact isSmallSimplex_comp (hc s hs) g

theorem homotopySingular_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (homotopySingular R X n c).support, IsSmallSimplex U V t := by
  classical
  intro t ht
  have hexp : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rfl
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [homotopySingular_single] at hts
  have hts' := Finsupp.support_smul hts
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hts')
  exact isSmallSimplex_comp (hc s hs) g

theorem sdSingular_pow_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} (k : ℕ) {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (((sdSingular R X n) ^ k) c).support, IsSmallSimplex U V t := by
  induction k with
  | zero => exact hc
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact sdSingular_preserves_small R ih

theorem homotopySingularIter_preserves_small (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} {n k : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (homotopySingularIter R X n k c).support, IsSmallSimplex U V t := by
  intro t ht
  simp only [homotopySingularIter, LinearMap.sum_apply, LinearMap.comp_apply] at ht
  obtain ⟨j, _, htj⟩ := mem_support_finset_sum ht
  exact homotopySingular_preserves_small R (sdSingular_pow_preserves_small R j hc) t htj

theorem exists_sdSingular_pow_small_single (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ k : ℕ, ∀ t ∈ (((sdSingular R X n) ^ k) (Finsupp.single s 1)).support,
      IsSmallSimplex U V t := by
  classical
  let emb : stdSimplex ℝ (Fin (n + 1)) → (Fin (n + 1) → ℝ) := fun x j ↦ x j
  have hemb : Topology.IsEmbedding emb :=
    IsEmbedding.subtypeVal
  have hS_compact : IsCompact (Set.range emb) := isCompact_range hemb.continuous
  obtain ⟨AU, hAU_open, hAU_eq⟩ := hemb.isOpen_iff.mp (hU.preimage s.continuous)
  obtain ⟨AV, hAV_open, hAV_eq⟩ := hemb.isOpen_iff.mp (hV.preimage s.continuous)
  have hcover : Set.range emb ⊆ ⋃ b : Bool, if b then AU else AV := by
    rintro _ ⟨x, rfl⟩
    have hx : s x ∈ U ∪ V := by rw [hUV]; exact Set.mem_univ _
    simp only [Set.mem_iUnion]
    rcases hx with hxU | hxV
    · refine ⟨true, ?_⟩
      have : x ∈ emb ⁻¹' AU := by rw [hAU_eq]; exact hxU
      simpa only [↓reduceIte, mem_preimage] using this
    · refine ⟨false, ?_⟩
      have : x ∈ emb ⁻¹' AV := by rw [hAV_eq]; exact hxV
      simpa only [Bool.false_eq_true, ↓reduceIte, mem_preimage] using this
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hS_compact
    (fun b : Bool ↦ by cases b <;> assumption) hcover
  
  have hratio_lt : ((n : ℝ) / (n + 1 : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hratio_nonneg : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) :=
    div_nonneg (Nat.cast_nonneg n) (by positivity)
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((n : ℝ) / (n + 1 : ℝ)) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨k, fun t ht ↦ ?_⟩
  rw [sdSingular_pow_single] at ht
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg)
  have hstd_mesh :
      HasMesh (stdSimplex.vertex : Fin (n + 1) → stdSimplex ℝ (Fin (n + 1))) 1 := by
    intro i j
    rw [simplexDist_le_iff zero_le_one]
    intro l
    simp only [stdSimplex.vertex_coe, Pi.single_apply]
    split_ifs <;> norm_num
  have hu_mesh : HasMesh u (((n : ℝ) / (n + 1 : ℝ)) ^ k * 1) :=
    sdAff_pow_support_mesh R n n k stdSimplex.vertex u hu 1 zero_le_one hstd_mesh
  have hball : Set.range (emb ∘ affineSimplex u) ⊆ Metric.ball (emb (u 0)) δ := by
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_ball]
    have hdist : simplexDist (affineSimplex u x) (affineSimplex u (stdSimplex.vertex 0)) ≤
        ((n : ℝ) / (n + 1 : ℝ)) ^ k * 1 :=
      simplexDist_affineSimplex_le
        (mul_nonneg (pow_nonneg hratio_nonneg k) zero_le_one) hu_mesh x (stdSimplex.vertex 0)
    rw [affineSimplex_single] at hdist
    calc dist (emb (affineSimplex u x)) (emb (u 0))
        = simplexDist (affineSimplex u x) (u 0) := rfl
      _ ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k * 1 := hdist
      _ < δ := by linarith
  obtain ⟨b, hb⟩ := hleb (emb (u 0)) ⟨u 0, rfl⟩
  cases b with
  | true =>
      refine Or.inl ?_
      rintro _ ⟨x, rfl⟩
      have hx : emb (affineSimplex u x) ∈ AU := hb (hball ⟨x, rfl⟩)
      have hx' : affineSimplex u x ∈ emb ⁻¹' AU := hx
      rw [hAU_eq] at hx'
      exact hx'
  | false =>
      refine Or.inr ?_
      rintro _ ⟨x, rfl⟩
      have hx : emb (affineSimplex u x) ∈ AV := hb (hball ⟨x, rfl⟩)
      have hx' : affineSimplex u x ∈ emb ⁻¹' AV := hx
      rw [hAV_eq] at hx'
      exact hx'

theorem exists_sdSingular_pow_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (c : ConcreteChain R X n) :
    ∃ k : ℕ, ∀ t ∈ (((sdSingular R X n) ^ k) c).support, IsSmallSimplex U V t := by
  classical
  choose K hK using fun s : C(stdSimplex ℝ (Fin (n + 1)), X) ↦
    exists_sdSingular_pow_small_single R hU hV hUV s
  let m : ℕ := c.support.sup K
  refine ⟨m, fun t ht ↦ ?_⟩
  have hexp : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [map_smul] at hts
  have hts' := Finsupp.support_smul hts
  have hle : K s ≤ m := Finset.le_sup hs
  have hpow : ((sdSingular R X n) ^ m) (Finsupp.single s 1) =
      ((sdSingular R X n) ^ (m - K s)) (((sdSingular R X n) ^ (K s)) (Finsupp.single s 1)) := by
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow] at hts'
  exact sdSingular_pow_preserves_small R (m - K s) (hK s) t hts'

abbrev SmallSimplex {X : Type u} [TopologicalSpace X] (U V : Set X) (n : ℕ) : Type u :=
  { s : C(stdSimplex ℝ (Fin (n + 1)), X) // IsSmallSimplex U V s }

abbrev SmallChain (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Type u :=
  SmallSimplex U V n →₀ R

def smallChainIncl (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : SmallChain R U V n →ₗ[R] ConcreteChain R X n :=
  Finsupp.lmapDomain R R (Subtype.val : SmallSimplex U V n → _)

theorem smallChainIncl_injective (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Function.Injective (smallChainIncl R U V n) :=
  Finsupp.mapDomain_injective Subtype.val_injective

theorem mem_range_smallChainIncl_iff (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (c : ConcreteChain R X n) :
    c ∈ LinearMap.range (smallChainIncl R U V n) ↔
      ∀ s ∈ c.support, IsSmallSimplex U V s := by
  classical
  constructor
  · rintro ⟨a, rfl⟩ s hs
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact ht
  · intro hc
    let a : SmallChain R U V n :=
      Finsupp.comapDomain Subtype.val c (Subtype.val_injective.injOn)
    refine ⟨a, ?_⟩
    ext s
    by_cases hs : IsSmallSimplex U V s
    · have h1 : smallChainIncl R U V n a s = a ⟨s, hs⟩ := by
        change (Finsupp.mapDomain Subtype.val a) (Subtype.val (⟨s, hs⟩ : SmallSimplex U V n)) =
          a (⟨s, hs⟩ : SmallSimplex U V n)
        exact Finsupp.mapDomain_apply Subtype.val_injective a ⟨s, hs⟩
      rw [h1]
      exact Finsupp.comapDomain_apply _ _ _ _
    · have hc0 : c s = 0 := by
        by_contra hne
        exact hs (hc s (Finsupp.mem_support_iff.mpr hne))
      rw [hc0]
      by_contra hne
      obtain ⟨⟨t, ht⟩, _, hts⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
      exact hs (hts ▸ ht)

def smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : SmallChain R U V (n + 1) →ₗ[R] SmallChain R U V n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        Finsupp.single
          (⟨s.val.comp (stdFaceMap i), isSmallSimplex_comp s.property (stdFaceMap i)⟩ :
          SmallSimplex U V n) (1 : R))

@[simp]
theorem smallBoundary_single (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (s : SmallSimplex U V (n + 1)) (r : R) :
    smallBoundary R U V n (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        Finsupp.single
          (⟨s.val.comp (stdFaceMap i), isSmallSimplex_comp s.property (stdFaceMap i)⟩ :
          SmallSimplex U V n) r := by
  simp only [smallBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem smallChainIncl_comp_smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (smallChainIncl R U V n).comp (smallBoundary R U V n) =
      (concreteBoundary R X n).comp (smallChainIncl R U V (n + 1)) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, smallBoundary_single,
    smallChainIncl, Finsupp.lmapDomain_apply, map_sum, map_smul, Finsupp.mapDomain_single,
    concreteBoundary_single]

theorem smallBoundary_comp_smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (smallBoundary R U V n).comp (smallBoundary R U V (n + 1)) = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  apply smallChainIncl_injective R U V n
  rw [LinearMap.zero_apply, map_zero]
  have h1 := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V n)
    (smallBoundary R U V (n + 1) c)
  have h2 := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V (n + 1)) c
  have h3 := LinearMap.congr_fun (concreteBoundary_comp_concreteBoundary R X n)
    (smallChainIncl R U V (n + 2) c)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

abbrev smallSingularChainComplex (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) : ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (SmallChain R U V n)
  d i j :=
    if h : j + 1 = i then
      eqToHom (by rw [h]) ≫ ModuleCat.ofHom (smallBoundary R U V j)
    else 0
  shape i j hij := by
    have hne : ¬ (j + 1 = i) := fun h ↦ hij h
    simp only [hne, ↓reduceDIte]
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij
    subst hjk
    simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    apply ModuleCat.hom_ext
    exact smallBoundary_comp_smallBoundary R U V k

theorem smallSingularChainComplex_d_succ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (j : ℕ) :
    (smallSingularChainComplex R U V).d (j + 1) j =
      ModuleCat.ofHom (smallBoundary R U V j) := by
  simp [smallSingularChainComplex]

def smallChainInclusion (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) :
    smallSingularChainComplex R U V ⟶ concreteSingularChainComplex R X where
  f n := ModuleCat.ofHom (smallChainIncl R U V n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    rw [smallSingularChainComplex_d_succ, concreteSingularChainComplex_d_succ]
    apply ModuleCat.hom_ext
    exact (smallChainIncl_comp_smallBoundary R U V j).symm

@[simp] lemma smallChainInclusion_f (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (smallChainInclusion R U V).f n = ModuleCat.ofHom (smallChainIncl R U V n) := rfl

private theorem chainComplex_d_eq_left {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) {i i' j : ℕ} (h : i = i') :
    K.d i j = eqToHom (congrArg K.X h) ≫ K.d i' j := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]

private theorem chainComplex_d_eq_right {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) {i j j' : ℕ} (h : j = j') :
    K.d i j = K.d i j' ≫ eqToHom (congrArg K.X h.symm) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]

private theorem chainComplex_sc_f_eq {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) (n : ℕ) :
    (K.sc n).f = eqToHom (congrArg K.X (by simp : (ComplexShape.down ℕ).prev n = n + 1)) ≫
      K.d (n + 1) n :=
  chainComplex_d_eq_left K (by simp)

private theorem chainComplex_sc_g_eq {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) (m : ℕ) :
    (K.sc (m + 1)).g =
      K.d (m + 1) m ≫
        eqToHom (congrArg K.X (by simp only [ChainComplex.next_nat_succ])) :=
  chainComplex_d_eq_right K (by simp only [ChainComplex.next_nat_succ])

private theorem smallChainInclusion_fMod_compat (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (a : LinearMap.ker ((smallSingularChainComplex R U V).sc n).g.hom) :
    (((smallSingularChainComplex R U V).sc n).moduleCatHomologyIso.inv ≫
      HomologicalComplex.homologyMap (smallChainInclusion R U V) n ≫
      ((concreteSingularChainComplex R X).sc n).moduleCatHomologyIso.hom)
      (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨((smallChainInclusion R U V).f n) a.val, by

        let K := smallSingularChainComplex R U V
        let L := concreteSingularChainComplex R X
        let ι : K ⟶ L := smallChainInclusion R U V
        let q := (ComplexShape.down ℕ).next n
        have hcomm := congrArg (fun m : K.X n ⟶ L.X q ↦ m a.val) (ι.comm n q)
        have ha : (K.sc n).g a.val = 0 := a.property
        change (ι.f n ≫ L.d n q) a.val = 0
        rw [hcomm]
        change (ι.f q) ((K.sc n).g a.val) = 0
        rw [ha]
        exact map_zero (ι.f q).hom⟩ := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  let ι : K ⟶ L := smallChainInclusion R U V
  let eK := (K.sc n).moduleCatHomologyIso
  let eL := (L.sc n).moduleCatHomologyIso
  let fMod : (K.sc n).moduleCatLeftHomologyData.H ⟶ (L.sc n).moduleCatLeftHomologyData.H :=
    eK.inv ≫ HomologicalComplex.homologyMap ι n ≫ eL.hom
  let sMap : K.sc n ⟶ L.sc n := (HomologicalComplex.shortComplexFunctor _ _ n).map ι
  have hcomm1 : (K.sc n).moduleCatLeftHomologyData.π ≫ fMod =
      (K.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap sMap ≫
        (L.sc n).moduleCatCyclesIso.hom ≫ (L.sc n).moduleCatLeftHomologyData.π := by
    dsimp only [fMod, eK, eL]
    change (K.sc n).moduleCatLeftHomologyData.π ≫ (K.sc n).moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap sMap ≫ (L.sc n).moduleCatHomologyIso.hom = _
    rw [← ShortComplex.moduleCatCyclesIso_inv_π_assoc]
    simp only [ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  change ((K.sc n).moduleCatLeftHomologyData.π ≫ fMod) a = _
  rw [hcomm1]
  simp only [ConcreteCategory.comp_apply]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  have hi_mor :
      (K.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap sMap ≫
          (L.sc n).moduleCatCyclesIso.hom ≫ (L.sc n).moduleCatLeftHomologyData.i =
        (K.sc n).moduleCatLeftHomologyData.i ≫ sMap.τ₂ := by
    rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
  have hi := congrArg (fun m ↦ m a) hi_mor
  simp only [ConcreteCategory.comp_apply] at hi
  exact hi

private theorem smallChainInclusion_fMod_injective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    Function.Injective
      (((smallSingularChainComplex R U V).sc n).moduleCatHomologyIso.inv ≫
        HomologicalComplex.homologyMap (smallChainInclusion R U V) n ≫
        ((concreteSingularChainComplex R X).sc n).moduleCatHomologyIso.hom) := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  let ι : K ⟶ L := smallChainInclusion R U V
  intro x₁ x₂ hx
  refine Submodule.Quotient.induction_on _ x₁ (fun a₁ ↦
    Submodule.Quotient.induction_on _ x₂ (fun a₂ ↦ ?_)) hx
  intro hEq
  rw [smallChainInclusion_fMod_compat, smallChainInclusion_fMod_compat] at hEq
  replace hEq := (Submodule.Quotient.eq _).mp hEq
  rcases hEq with ⟨w, hw⟩
  have hw_val : (L.sc n).f w = (ι.f n) (a₁.val - a₂.val) := by
    have h := congrArg Subtype.val hw
    change (L.sc n).f w = (ι.f n) a₁.val - (ι.f n) a₂.val at h
    erw [← map_sub] at h
    exact h
  let w' : ConcreteChain R X (n + 1) :=
    (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).prev n) ⟶ L.X (n + 1)) w
  have hdw' : concreteBoundary R X n w' = smallChainIncl R U V n (a₁.val - a₂.val) := by
    have hfL := congrArg (fun m ↦ m w) (chainComplex_sc_f_eq L n)
    rw [concreteSingularChainComplex_d_succ] at hfL
    exact hfL.symm.trans hw_val
  obtain ⟨k, hk⟩ := exists_sdSingular_pow_small R hU hV hUV w'
  obtain ⟨wSmall, hwSmall⟩ := (mem_range_smallChainIncl_iff R U V (n + 1) _).2 hk
  have hz_mem : a₁.val - a₂.val ∈ LinearMap.range (smallBoundary R U V n) := by
    cases n with
    | zero =>
        refine ⟨wSmall, ?_⟩
        apply smallChainIncl_injective R U V 0
        have hbd := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V 0) wSmall
        have hsd := LinearMap.congr_fun (concreteBoundary_comp_sdSingular_pow R X 0 k) w'
        simp only [LinearMap.comp_apply, sdSingular_zero] at hbd hsd
        rw [← Module.End.one_eq_id, one_pow, Module.End.one_apply] at hsd
        rw [hbd, hwSmall, hsd, hdw']
    | succ m =>
        have hsmall_z : ∀ s ∈ (smallChainIncl R U V (m + 1) (a₁.val - a₂.val)).support,
            IsSmallSimplex U V s :=
          (mem_range_smallChainIncl_iff R U V (m + 1) _).1 ⟨a₁.val - a₂.val, rfl⟩
        have hsmall_Dz : ∀ s ∈ (homotopySingularIter R X (m + 1) k
            (smallChainIncl R U V (m + 1) (a₁.val - a₂.val))).support,
            IsSmallSimplex U V s :=
          homotopySingularIter_preserves_small R hsmall_z
        obtain ⟨dSmall, hdSmall⟩ :=
          (mem_range_smallChainIncl_iff R U V (m + 2) _).2 hsmall_Dz
        refine ⟨wSmall + dSmall, ?_⟩
        apply smallChainIncl_injective R U V (m + 1)
        have hbd := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V (m + 1))
          (wSmall + dSmall)
        have hsd := LinearMap.congr_fun
          (concreteBoundary_comp_sdSingular_pow R X (m + 1) k) w'
        have hht := LinearMap.congr_fun (homotopySingularIter_identity R X m k)
          (smallChainIncl R U V (m + 1) (a₁.val - a₂.val))
        have hdz0 :
            concreteBoundary R X m (smallChainIncl R U V (m + 1) (a₁.val - a₂.val)) = 0 := by
          have hsub : (K.sc (m + 1)).g (a₁.val - a₂.val) = 0 := by
            rw [map_sub, LinearMap.mem_ker.1 a₁.property, LinearMap.mem_ker.1 a₂.property,
              sub_self]
          have hgK := congrArg (fun m' ↦ m' (a₁.val - a₂.val)) (chainComplex_sc_g_eq K m)
          rw [hsub] at hgK
          have hdiff0 : (K.d (m + 1) m) (a₁.val - a₂.val) = 0 := by
            have hinv :
                (eqToHom (by simp) : K.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ K.X m)
                ((K.d (m + 1) m ≫ eqToHom (by simp)) (a₁.val - a₂.val)) = 0 := by
              erw [← hgK, map_zero]
            have hcomp :
                (K.d (m + 1) m ≫
                  (eqToHom (by simp only [ChainComplex.next_nat_succ]) :
                    K.X m ⟶ K.X ((ComplexShape.down ℕ).next (m + 1))) ≫
                  (eqToHom (by simp) : K.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ K.X m))
                    (a₁.val - a₂.val) = 0 := hinv
            simpa only [HomologicalComplex.shortComplexFunctor_obj_X₂,
                HomologicalComplex.shortComplexFunctor_obj_X₃,
                HomologicalComplex.shortComplexFunctor_obj_g, ChainComplex.next_nat_succ,
                Nat.add_left_cancel_iff, map_sub, eqToHom_trans, eqToHom_refl,
                Category.comp_id] using hcomp
          rw [smallSingularChainComplex_d_succ] at hdiff0
          have hcb := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V m)
            (a₁.val - a₂.val)
          exact hcb.symm.trans ((congrArg (smallChainIncl R U V m) (show smallBoundary R U V m (a₁.val - a₂.val) = 0 from hdiff0)).trans (map_zero _))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply] at hbd hsd hht
        rw [hdz0, map_zero, add_zero] at hht
        rw [hbd, map_add, map_add, hwSmall, hdSmall, hsd, hdw', hht]
        abel
  rcases hz_mem with ⟨uSmall, huSmall⟩
  refine (Submodule.Quotient.eq _).mpr ?_
  let u' : (K.sc n).X₁ :=
    (eqToHom (by simp) : K.X (n + 1) ⟶ K.X ((ComplexShape.down ℕ).prev n)) uSmall
  refine ⟨u', ?_⟩
  apply Subtype.ext
  have hcomp :
      ((eqToHom (by simp) : K.X (n + 1) ⟶ K.X ((ComplexShape.down ℕ).prev n)) ≫
        (K.sc n).f) = K.d (n + 1) n := by
    erw [chainComplex_sc_f_eq K n, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp]
  have hfK := congrArg (fun m ↦ m uSmall) hcomp
  rw [smallSingularChainComplex_d_succ] at hfK
  exact hfK.trans huSmall

private theorem smallChainInclusion_fMod_surjective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    Function.Surjective
      (((smallSingularChainComplex R U V).sc n).moduleCatHomologyIso.inv ≫
        HomologicalComplex.homologyMap (smallChainInclusion R U V) n ≫
        ((concreteSingularChainComplex R X).sc n).moduleCatHomologyIso.hom) := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  intro y
  refine Submodule.Quotient.induction_on _ y fun b ↦ ?_
  let bVal : ConcreteChain R X n := b.val
  obtain ⟨k, hk⟩ := exists_sdSingular_pow_small R hU hV hUV bVal
  obtain ⟨zSmall, hzSmall⟩ := (mem_range_smallChainIncl_iff R U V n _).2 hk
  have hz_ker : zSmall ∈ LinearMap.ker (K.sc n).g.hom := by
    change (K.sc n).g zSmall = 0
    cases n with
    | zero =>
        have hshape : (K.sc 0).g = 0 := K.shape 0 _ (by simp)
        rw [hshape]; rfl
    | succ m =>
        have hb0 : concreteBoundary R X m bVal = 0 := by
          have hgL := congrArg (fun m' ↦ m' b.val) (chainComplex_sc_g_eq L m)
          rw [LinearMap.mem_ker.1 b.property] at hgL
          have hinv :
              (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m)
              ((L.d (m + 1) m ≫ eqToHom (by simp)) b.val) = 0 := by
            erw [← hgL, map_zero]
          have hcomp :
              (L.d (m + 1) m ≫
                (eqToHom (by simp) : L.X m ⟶ L.X ((ComplexShape.down ℕ).next (m + 1))) ≫
                (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m))
                  b.val = 0 := hinv
          have h1 : (L.d (m + 1) m) bVal = 0 := by simpa only [eqToHom_trans, eqToHom_refl,
              Category.comp_id, HomologicalComplex.shortComplexFunctor_obj_X₂,
              HomologicalComplex.shortComplexFunctor_obj_X₃,
              HomologicalComplex.shortComplexFunctor_obj_g, ChainComplex.next_nat_succ,
              Nat.add_left_cancel_iff] using hcomp
          rw [concreteSingularChainComplex_d_succ] at h1
          exact h1
        have hsm0 : smallBoundary R U V m zSmall = 0 := by
          apply smallChainIncl_injective R U V m
          have hcb := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V m) zSmall
          have hsd := LinearMap.congr_fun (concreteBoundary_comp_sdSingular_pow R X m k) bVal
          simp only [LinearMap.comp_apply] at hcb hsd
          rw [hcb, hzSmall, hsd, hb0, map_zero, map_zero]
        have hgK := congrArg (fun m' ↦ m' zSmall) (chainComplex_sc_g_eq K m)
        rw [smallSingularChainComplex_d_succ] at hgK
        change (K.sc (m + 1)).g zSmall = 0
        rw [hgK]
        change (eqToHom (by simp) : K.X m ⟶ _) (smallBoundary R U V m zSmall) = 0
        rw [hsm0, map_zero] <;> rfl
  refine ⟨Submodule.Quotient.mk ⟨zSmall, hz_ker⟩, ?_⟩
  rw [smallChainInclusion_fMod_compat]
  refine (Submodule.Quotient.eq _).mpr ?_
  cases n with
  | zero =>
      refine ⟨0, ?_⟩
      apply Subtype.ext
      simp only [map_zero, ZeroMemClass.coe_zero, AddSubgroupClass.coe_sub]
      have hsd : ((sdSingular R X 0) ^ k) bVal = bVal := by
        rw [sdSingular_zero, ← Module.End.one_eq_id, one_pow, Module.End.one_apply]
      change 0 = smallChainIncl R U V 0 zSmall - bVal
      rw [hzSmall, hsd, sub_self]
  | succ m =>
      have hb0 : concreteBoundary R X m bVal = 0 := by
        have hgL := congrArg (fun m' ↦ m' b.val) (chainComplex_sc_g_eq L m)
        rw [LinearMap.mem_ker.1 b.property] at hgL
        have hinv : (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m)
            ((L.d (m + 1) m ≫ eqToHom (by simp only [ChainComplex.next_nat_succ])) b.val) = 0 := by
          erw [← hgL, map_zero]
        have hcomp :
            (L.d (m + 1) m ≫
              (eqToHom (by simp) : L.X m ⟶ L.X ((ComplexShape.down ℕ).next (m + 1))) ≫
              (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m))
                b.val = 0 := hinv
        have h1 : (L.d (m + 1) m) bVal = 0 := by simpa only [eqToHom_trans, eqToHom_refl,
            Category.comp_id, HomologicalComplex.shortComplexFunctor_obj_X₂,
            HomologicalComplex.shortComplexFunctor_obj_X₃,
            HomologicalComplex.shortComplexFunctor_obj_g, ChainComplex.next_nat_succ,
            Nat.add_left_cancel_iff] using hcomp
        rw [concreteSingularChainComplex_d_succ] at h1
        exact h1
      have hht := LinearMap.congr_fun (homotopySingularIter_identity R X m k) bVal
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hht
      rw [hb0, map_zero, add_zero] at hht
      let w : ConcreteChain R X (m + 2) := -(homotopySingularIter R X (m + 1) k bVal)
      let w' : (L.sc (m + 1)).X₁ :=
        (eqToHom (congrArg L.X (by simp only [ChainComplex.prev, Nat.reduceEqDiff]))) w
      refine ⟨w', ?_⟩
      apply Subtype.ext
      have hcomp :
          (eqToHom (congrArg L.X (by simp only [ChainComplex.prev, Nat.reduceEqDiff])) ≫
            (L.sc (m + 1)).f) = L.d (m + 2) (m + 1) := by
        erw [chainComplex_sc_f_eq L (m + 1), ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      have hfL := congrArg (fun m' ↦ m' w) hcomp
      rw [concreteSingularChainComplex_d_succ] at hfL
      change (L.sc (m + 1)).f w' = smallChainIncl R U V (m + 1) zSmall - bVal
      rw [show (L.sc (m + 1)).f w' = concreteBoundary R X (m + 1) w from hfL]
      change concreteBoundary R X (m + 1) (-(homotopySingularIter R X (m + 1) k bVal)) =
        smallChainIncl R U V (m + 1) zSmall - bVal
      rw [map_neg, hht, hzSmall, neg_sub]

theorem isIso_smallChainInclusion_homology (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n) := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  let ι : K ⟶ L := smallChainInclusion R U V
  have hbij : Function.Bijective (HomologicalComplex.homologyMap ι n).hom := by
    let eK := (K.sc n).moduleCatHomologyIso
    let eL := (L.sc n).moduleCatHomologyIso
    let fMod : (K.sc n).moduleCatLeftHomologyData.H ⟶ (L.sc n).moduleCatLeftHomologyData.H :=
      eK.inv ≫ HomologicalComplex.homologyMap ι n ≫ eL.hom
    have hfMod_bij : Function.Bijective fMod :=
      ⟨smallChainInclusion_fMod_injective R hU hV hUV n,
        smallChainInclusion_fMod_surjective R hU hV hUV n⟩
    have hEq : HomologicalComplex.homologyMap ι n = eK.hom ≫ fMod ≫ eL.inv := by
      have aux {A B C D : ModuleCat.{u} R} (a : A ≅ B) (b : C ≅ D) (f : A ⟶ C) :
          f = a.hom ≫ (a.inv ≫ f ≫ b.hom) ≫ b.inv := by simp
      exact aux eK eL (HomologicalComplex.homologyMap ι n)
    rw [hEq]
    have heK : Function.Bijective eK.hom.hom := eK.toLinearEquiv.bijective
    have heL : Function.Bijective eL.inv.hom := eL.symm.toLinearEquiv.bijective
    exact heL.comp (hfMod_bij.comp heK)
  let eqv := LinearEquiv.ofBijective (HomologicalComplex.homologyMap ι n).hom hbij
  refine ⟨⟨ModuleCat.ofHom eqv.symm.toLinearMap, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext
    ext x
    exact eqv.symm_apply_apply x
  · apply ModuleCat.hom_ext
    ext x
    exact eqv.apply_symm_apply x

end BarycentricSubdivision

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology

open scoped Simplicial

namespace TopologyByExample

universe u v

section MayerVietoris

theorem singularHomologyZeroAug_naturality (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : SingularHomology R X 0) :
    singularHomologyZeroAug R Y (singularHomologyMap R f 0 x) = singularHomologyZeroAug R X x := by
  let SX := TopCat.toSSet.obj (TopCat.of X)
  let SY := TopCat.toSSet.obj (TopCat.of Y)
  let φ : SX ⟶ SY := TopCat.toSSet.map (TopCat.ofHom f)
  let M : ModuleCat.{u} R := ModuleCat.of R (ULift.{u} R)
  have hmor :
      HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0 ≫ SY.homology₀ε M =
        SX.homology₀ε M := by
    have hshape : (SX.chainComplex M).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
      (SX.chainComplex M).shape 0 _ (by simp)
    have : IsIso ((SX.chainComplex M).iCycles 0) :=
      ShortComplex.isIso_iCycles ((SX.chainComplex M).sc 0) hshape
    rw [← cancel_epi ((SX.chainComplex M).homologyπ 0),
      ← cancel_epi (inv ((SX.chainComplex M).iCycles 0))]
    apply SSet.chainComplex_hom_ext
    intro s
    have hlift : SX.ιChainComplex s ≫ inv ((SX.chainComplex M).iCycles 0) =
        (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) := by
      rw [← cancel_mono ((SX.chainComplex M).iCycles 0), Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, HomologicalComplex.liftCycles_i]
    calc SX.ιChainComplex s ≫ inv ((SX.chainComplex M).iCycles 0) ≫
            (SX.chainComplex M).homologyπ 0 ≫
            HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0 ≫ SY.homology₀ε M
        = (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
            ((SX.chainComplex M).homologyπ 0 ≫
              HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0) ≫
            SY.homology₀ε M := by
          simp only [← Category.assoc, hlift]
      _ = (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
            HomologicalComplex.cyclesMap (SSet.chainComplexMap φ M) 0 ≫
            (SY.chainComplex M).homologyπ 0 ≫ SY.homology₀ε M := by
          rw [HomologicalComplex.homologyπ_naturality]
          simp only [Category.assoc]
      _ = (SY.chainComplex M).liftCycles (SY.ιChainComplex (φ.app _ s)) 0 (by simp) (by simp) ≫
            (SY.chainComplex M).homologyπ 0 ≫ SY.homology₀ε M := by
          have hl : (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
              HomologicalComplex.cyclesMap (SSet.chainComplexMap φ M) 0 =
              (SY.chainComplex M).liftCycles (SY.ιChainComplex (φ.app _ s)) 0
                (by simp) (by simp) := by
            rw [← cancel_mono ((SY.chainComplex M).iCycles 0), Category.assoc,
              HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
              HomologicalComplex.liftCycles_i, SSet.ι_chainComplexMap_f]
          rw [← Category.assoc, hl]
      _ = 𝟙 M := SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε SY M (φ.app _ s)
      _ = (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
            (SX.chainComplex M).homologyπ 0 ≫ SX.homology₀ε M :=
          (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε SX M s).symm
      _ = SX.ιChainComplex s ≫ inv ((SX.chainComplex M).iCycles 0) ≫
            (SX.chainComplex M).homologyπ 0 ≫ SX.homology₀ε M := by
          simp only [← Category.assoc, hlift]
  have hx := congrArg
    (fun m : SingularHomology R X 0 ⟶ M ↦ ULift.moduleEquiv (R := R) (m x)) hmor
  change ULift.moduleEquiv (R := R)
    ((HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0 ≫
    SY.homology₀ε M) x) = ULift.moduleEquiv (R := R) (SX.homology₀ε M x)
  exact hx

theorem singularHomologyIsoConcrete_naturality (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ULift.{u} R))).map
        (TopCat.ofHom f) ≫ (singularHomologyIsoConcrete R Y n).hom =
      (singularHomologyIsoConcrete R X n).hom ≫
        HomologicalComplex.homologyMap (concreteSingularChainMap R f) n := by
  dsimp only [singularHomologyIsoConcrete, HomologicalComplex.homologyMapIso]
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)) n ≫
      HomologicalComplex.homologyMap (singularChainComplexIsoConcrete R Y).hom n =
    HomologicalComplex.homologyMap (singularChainComplexIsoConcrete R X).hom n ≫
      HomologicalComplex.homologyMap (concreteSingularChainMap R f) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    singularChainComplexIsoConcrete_naturality]

abbrev prodChainComplex {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (K.X n × L.X n)
  d i j := ModuleCat.ofHom ((K.d i j).hom.prodMap (L.d i j).hom)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply Prod.ext
    · change (K.d i j).hom a = 0
      rw [K.shape i j h]; rfl
    · change (L.d i j).hom b = 0
      rw [L.shape i j h]; rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply Prod.ext
    · exact congrArg (fun m : K.X i ⟶ K.X k ↦ m a) (K.d_comp_d i j k)
    · exact congrArg (fun m : L.X i ⟶ L.X k ↦ m b) (L.d_comp_d i j k)

def prodChainFst {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainComplex K L ⟶ K where
  f n := ModuleCat.ofHom (LinearMap.fst R (K.X n) (L.X n))
  comm' _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl

def prodChainSnd {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainComplex K L ⟶ L where
  f n := ModuleCat.ofHom (LinearMap.snd R (K.X n) (L.X n))
  comm' _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl

def prodChainInl {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    K ⟶ prodChainComplex K L where
  f n := ModuleCat.ofHom (LinearMap.inl R (K.X n) (L.X n))
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Prod.ext
    · rfl
    · simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        LinearMap.coe_inl, Function.comp_apply, LinearMap.prodMap_apply, map_zero]

def prodChainInr {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    L ⟶ prodChainComplex K L where
  f n := ModuleCat.ofHom (LinearMap.inr R (K.X n) (L.X n))
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    apply Prod.ext
    · simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        LinearMap.coe_inr, Function.comp_apply, LinearMap.prodMap_apply, map_zero]
    · rfl

private theorem prodChainInl_fst {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInl K L ≫ prodChainFst K L = 𝟙 K := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl

private theorem prodChainInl_snd {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInl K L ≫ prodChainSnd K L = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl

private theorem prodChainInr_fst {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInr K L ≫ prodChainFst K L = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; rfl

private theorem prodChainInr_snd {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInr K L ≫ prodChainSnd K L = 𝟙 L := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; rfl

private theorem prodChain_total {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainFst K L ≫ prodChainInl K L + prodChainSnd K L ≫ prodChainInr K L =
      𝟙 (prodChainComplex K L) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b⟩
  apply Prod.ext
  · simp only [prodChainFst, prodChainInl, prodChainSnd, prodChainInr,
      HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, ModuleCat.hom_add,
      ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.add_apply, LinearMap.coe_comp,
      LinearMap.coe_inl, LinearMap.coe_fst, Function.comp_apply, LinearMap.coe_inr,
      LinearMap.coe_snd, Prod.mk_add_mk, add_zero, zero_add, HomologicalComplex.id_f,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq]
  · simp only [prodChainFst, prodChainInl, prodChainSnd, prodChainInr,
      HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, ModuleCat.hom_add,
      ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.add_apply, LinearMap.coe_comp,
      LinearMap.coe_inl, LinearMap.coe_fst, Function.comp_apply, LinearMap.coe_inr,
      LinearMap.coe_snd, Prod.mk_add_mk, add_zero, zero_add, HomologicalComplex.id_f,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq]

def prodChainComplexHomologyEquiv {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (prodChainComplex K L).homology n ≃ₗ[R] K.homology n × L.homology n where
  toFun x := (HomologicalComplex.homologyMap (prodChainFst K L) n x,
    HomologicalComplex.homologyMap (prodChainSnd K L) n x)
  map_add' x y := by simp only [map_add, Prod.mk_add_mk]
  map_smul' r x := by simp only [map_smul, RingHom.id_apply, Prod.smul_mk]
  invFun p := HomologicalComplex.homologyMap (prodChainInl K L) n p.1 +
    HomologicalComplex.homologyMap (prodChainInr K L) n p.2
  left_inv x := by
    have h := congrArg (fun m : (prodChainComplex K L).homology n ⟶ _ ↦ m x)
      (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
          ← HomologicalComplex.homologyMap_add, prodChain_total,
          HomologicalComplex.homologyMap_id] :
        HomologicalComplex.homologyMap (prodChainFst K L) n ≫
            HomologicalComplex.homologyMap (prodChainInl K L) n +
          HomologicalComplex.homologyMap (prodChainSnd K L) n ≫
            HomologicalComplex.homologyMap (prodChainInr K L) n = 𝟙 _)
    simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply, ModuleCat.hom_id, LinearMap.id_coe, id_eq] using h
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · have h1 := congrArg (fun m : K.homology n ⟶ _ ↦ m a)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInl_fst,
            HomologicalComplex.homologyMap_id] :
          HomologicalComplex.homologyMap (prodChainInl K L) n ≫
            HomologicalComplex.homologyMap (prodChainFst K L) n = 𝟙 _)
      have h2 := congrArg (fun m : L.homology n ⟶ _ ↦ m b)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInr_fst,
            HomologicalComplex.homologyMap_zero] :
          HomologicalComplex.homologyMap (prodChainInr K L) n ≫
            HomologicalComplex.homologyMap (prodChainFst K L) n = 0)
      simp only [map_add]
      change (HomologicalComplex.homologyMap (prodChainInl K L) n ≫
          HomologicalComplex.homologyMap (prodChainFst K L) n) a +
        (HomologicalComplex.homologyMap (prodChainInr K L) n ≫
          HomologicalComplex.homologyMap (prodChainFst K L) n) b = a
      simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_id,
          LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply,
          add_zero] using congrArg₂ (· + ·) h1 h2
    · have h1 := congrArg (fun m : K.homology n ⟶ _ ↦ m a)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInl_snd,
            HomologicalComplex.homologyMap_zero] :
          HomologicalComplex.homologyMap (prodChainInl K L) n ≫
            HomologicalComplex.homologyMap (prodChainSnd K L) n = 0)
      have h2 := congrArg (fun m : L.homology n ⟶ _ ↦ m b)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInr_snd,
            HomologicalComplex.homologyMap_id] :
          HomologicalComplex.homologyMap (prodChainInr K L) n ≫
            HomologicalComplex.homologyMap (prodChainSnd K L) n = 𝟙 _)
      simp only [map_add]
      change (HomologicalComplex.homologyMap (prodChainInl K L) n ≫
          HomologicalComplex.homologyMap (prodChainSnd K L) n) a +
        (HomologicalComplex.homologyMap (prodChainInr K L) n ≫
          HomologicalComplex.homologyMap (prodChainSnd K L) n) b = b
      simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
          zero_add] using congrArg₂ (· + ·) h1 h2

def mvInclUVToU {X : Type u} [TopologicalSpace X] (U V : Set X) :
    C((U ∩ V : Set X), (U : Set X)) :=
  ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩

def mvInclUVToV {X : Type u} [TopologicalSpace X] (U V : Set X) :
    C((U ∩ V : Set X), (V : Set X)) :=
  ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩

def mvInclUToX {X : Type u} [TopologicalSpace X] (U : Set X) : C((U : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def mvInclVToX {X : Type u} [TopologicalSpace X] (V : Set X) : C((V : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private theorem concreteMapChain_injective (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (concreteMapChain R f n) := by
  have hcomp : Function.Injective (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) ↦ f.comp s) := by
    intro s₁ s₂ h
    ext t
    exact hf (congrArg (fun g : C(_, Y) ↦ g t) h)
  intro a b hab
  ext s
  have h1 := congrArg (fun c : ConcreteChain R Y n ↦ c (f.comp s)) hab
  change Finsupp.mapDomain (fun t ↦ f.comp t) a (f.comp s) =
    Finsupp.mapDomain (fun t ↦ f.comp t) b (f.comp s) at h1
  rwa [Finsupp.mapDomain_apply hcomp,
    Finsupp.mapDomain_apply hcomp] at h1

def smallMapFromU (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : ConcreteChain R (U : Set X) n →ₗ[R] SmallChain R U V n :=
  Finsupp.lmapDomain R R fun s ↦
    ⟨(mvInclUToX U).comp s, Or.inl (by rintro _ ⟨t, rfl⟩; exact (s t).property)⟩

def smallMapFromV (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : ConcreteChain R (V : Set X) n →ₗ[R] SmallChain R U V n :=
  Finsupp.lmapDomain R R fun s ↦
    ⟨(mvInclVToX V).comp s, Or.inr (by rintro _ ⟨t, rfl⟩; exact (s t).property)⟩

private theorem smallChainIncl_comp_smallMapFromU (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (smallChainIncl R U V n).comp (smallMapFromU R U V n) =
      concreteMapChain R (mvInclUToX U) n := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext
  intro r
  simp only [smallChainIncl, smallMapFromU, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, concreteMapChain]

private theorem smallChainIncl_comp_smallMapFromV (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (smallChainIncl R U V n).comp (smallMapFromV R U V n) =
      concreteMapChain R (mvInclVToX V) n := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext
  intro r
  simp only [smallChainIncl, smallMapFromV, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, concreteMapChain]

private theorem smallMapFromV_injective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Injective (smallMapFromV R U V n) := by
  intro a b hab
  apply concreteMapChain_injective R (f := mvInclVToX V) Subtype.val_injective n
  rw [← smallChainIncl_comp_smallMapFromV R U V n]
  simp only [LinearMap.comp_apply, hab]

def smallMapFromUChainMap (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) :
    concreteSingularChainComplex R (U : Set X) ⟶ smallSingularChainComplex R U V where
  f n := ModuleCat.ofHom (smallMapFromU R U V n)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply smallChainIncl_injective R U V j
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    change ((smallChainIncl R U V j).comp (smallBoundary R U V j)) (smallMapFromU R U V (j + 1) a) =
      ((smallChainIncl R U V j).comp (smallMapFromU R U V j)) (concreteBoundary R (U : Set X) j a)
    rw [smallChainIncl_comp_smallBoundary, smallChainIncl_comp_smallMapFromU,
      LinearMap.comp_apply,
      show smallChainIncl R U V (j + 1) (smallMapFromU R U V (j + 1) a) =
        concreteMapChain R (mvInclUToX U) (j + 1) a from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromU R U V (j + 1)) a]
    exact LinearMap.congr_fun (concreteBoundary_comp_mapChain R (mvInclUToX U) j) a

def smallMapFromVChainMap (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) :
    concreteSingularChainComplex R (V : Set X) ⟶ smallSingularChainComplex R U V where
  f n := ModuleCat.ofHom (smallMapFromV R U V n)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply smallChainIncl_injective R U V j
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    change ((smallChainIncl R U V j).comp (smallBoundary R U V j)) (smallMapFromV R U V (j + 1) a) =
      ((smallChainIncl R U V j).comp (smallMapFromV R U V j)) (concreteBoundary R (V : Set X) j a)
    rw [smallChainIncl_comp_smallBoundary, smallChainIncl_comp_smallMapFromV,
      LinearMap.comp_apply,
      show smallChainIncl R U V (j + 1) (smallMapFromV R U V (j + 1) a) =
        concreteMapChain R (mvInclVToX V) (j + 1) a from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromV R U V (j + 1)) a]
    exact LinearMap.congr_fun (concreteBoundary_comp_mapChain R (mvInclVToX V) j) a

private theorem smallMapFromUChainMap_comp_incl (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) :
    smallMapFromUChainMap R U V ≫ smallChainInclusion R U V =
      concreteSingularChainMap R (mvInclUToX U) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  exact smallChainIncl_comp_smallMapFromU R U V n

private theorem smallMapFromVChainMap_comp_incl (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) :
    smallMapFromVChainMap R U V ≫ smallChainInclusion R U V =
      concreteSingularChainMap R (mvInclVToX V) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  exact smallChainIncl_comp_smallMapFromV R U V n

abbrev mayerVietorisShortComplex (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) where
  X₁ := concreteSingularChainComplex R (U ∩ V : Set X)
  X₂ := prodChainComplex (concreteSingularChainComplex R (U : Set X))
    (concreteSingularChainComplex R (V : Set X))
  X₃ := smallSingularChainComplex R U V
  f := concreteSingularChainMap R (mvInclUVToU U V) ≫ prodChainInl _ _ -
    concreteSingularChainMap R (mvInclUVToV U V) ≫ prodChainInr _ _
  g := prodChainFst _ _ ≫ smallMapFromUChainMap R U V +
    prodChainSnd _ _ ≫ smallMapFromVChainMap R U V
  zero := by
    rw [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (prodChainInl _ _), ← Category.assoc (prodChainInl _ _),
      ← Category.assoc (prodChainInr _ _), ← Category.assoc (prodChainInr _ _),
      prodChainInl_fst, prodChainInl_snd, prodChainInr_fst, prodChainInr_snd,
      Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero,
      Limits.zero_comp, Limits.comp_zero, zero_add, Category.id_comp]
    rw [sub_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply smallChainIncl_injective R U V n
    have hcomp1 : (mvInclUToX U).comp (mvInclUVToU U V) =
        (mvInclVToX V).comp (mvInclUVToV U V) := rfl
    change smallChainIncl R U V n
        (smallMapFromU R U V n (concreteMapChain R (mvInclUVToU U V) n c)) =
      smallChainIncl R U V n
        (smallMapFromV R U V n (concreteMapChain R (mvInclUVToV U V) n c))
    rw [show smallChainIncl R U V n (smallMapFromU R U V n _) =
        concreteMapChain R (mvInclUToX U) n (concreteMapChain R (mvInclUVToU U V) n c) from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromU R U V n) _,
      show smallChainIncl R U V n (smallMapFromV R U V n _) =
        concreteMapChain R (mvInclVToX V) n (concreteMapChain R (mvInclUVToV U V) n c) from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromV R U V n) _,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← concreteMapChain_comp, ← concreteMapChain_comp, hcomp1]

theorem mayerVietorisShortExact (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) : (mayerVietorisShortComplex R U V).ShortExact := by
  classical
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ModuleCat.shortComplex_shortExact
  · 
    intro ⟨a, b⟩
    constructor
    · intro hgab
      have hab_eq : smallMapFromU R U V n a = -smallMapFromV R U V n b :=
        eq_neg_of_add_eq_zero_left hgab
      have hinc_eq : concreteMapChain R (mvInclUToX U) n a =
          -concreteMapChain R (mvInclVToX V) n b := by
        have h := congrArg (smallChainIncl R U V n) hab_eq
        rw [map_neg,
          show smallChainIncl R U V n (smallMapFromU R U V n a) =
            concreteMapChain R (mvInclUToX U) n a from
            LinearMap.congr_fun (smallChainIncl_comp_smallMapFromU R U V n) a,
          show smallChainIncl R U V n (smallMapFromV R U V n b) =
            concreteMapChain R (mvInclVToX V) n b from
            LinearMap.congr_fun (smallChainIncl_comp_smallMapFromV R U V n) b] at h
        exact h
      have hinjU : Function.Injective
          (fun s : C(stdSimplex ℝ (Fin (n + 1)), (U : Set X)) ↦ (mvInclUToX U).comp s) := by
        intro s₁ s₂ h
        ext t
        exact congrArg (fun g : C(_, X) ↦ g t) h
      have hsuppV : ∀ s ∈ a.support, ∀ t, (s t).val ∈ V := by
        intro s hs
        have hne : concreteMapChain R (mvInclUToX U) n a ((mvInclUToX U).comp s) ≠ 0 := by
          change Finsupp.mapDomain (fun u ↦ (mvInclUToX U).comp u) a ((mvInclUToX U).comp s) ≠ 0
          rw [Finsupp.mapDomain_apply hinjU]
          exact Finsupp.mem_support_iff.mp hs
        rw [hinc_eq] at hne
        have hne' : concreteMapChain R (mvInclVToX V) n b ((mvInclUToX U).comp s) ≠ 0 := by
          simpa only [ne_eq, Finsupp.coe_neg, Pi.neg_apply, neg_eq_zero] using hne
        have hmem : (mvInclUToX U).comp s ∈ (concreteMapChain R (mvInclVToX V) n b).support :=
          Finsupp.mem_support_iff.mpr hne'
        obtain ⟨sV, _, hsV⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
        intro t
        have ht : (sV t).val = (s t).val := congrArg (fun g : C(_, X) ↦ g t) hsV
        exact ht ▸ (sV t).property
      have hinjUV : Function.Injective
          (fun s : C(stdSimplex ℝ (Fin (n + 1)), (U ∩ V : Set X)) ↦
            (mvInclUVToU U V).comp s) := by
        intro s₁ s₂ h
        ext t
        exact congrArg (fun g : C(_, (U : Set X)) ↦ (g t).val) h
      let c : ConcreteChain R (U ∩ V : Set X) n :=
        Finsupp.comapDomain (fun s ↦ (mvInclUVToU U V).comp s) a hinjUV.injOn
      refine ⟨c, ?_⟩
      have hca : concreteMapChain R (mvInclUVToU U V) n c = a := by
        ext s
        by_cases hs : s ∈ a.support
        · let sUV : C(stdSimplex ℝ (Fin (n + 1)), (U ∩ V : Set X)) :=
            ⟨fun t ↦ ⟨(s t).val, (s t).property, hsuppV s hs t⟩,
              Continuous.subtype_mk (continuous_subtype_val.comp s.continuous) _⟩
          have hs_eq : s = (mvInclUVToU U V).comp sUV := by ext t; rfl
          rw [hs_eq]
          change Finsupp.mapDomain (fun u ↦ (mvInclUVToU U V).comp u) c
              ((mvInclUVToU U V).comp sUV) = a ((mvInclUVToU U V).comp sUV)
          rw [Finsupp.mapDomain_apply hinjUV]
          exact Finsupp.comapDomain_apply _ _ _ _
        · have ha0 : a s = 0 := Finsupp.notMem_support_iff.mp hs
          rw [ha0]
          by_contra hne
          have hmem : s ∈ (concreteMapChain R (mvInclUVToU U V) n c).support :=
            Finsupp.mem_support_iff.mpr hne
          obtain ⟨sUV, hsUV, hEq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
          have hc0 : c sUV = 0 := by
            change Finsupp.comapDomain (fun u ↦ (mvInclUVToU U V).comp u) a hinjUV.injOn sUV = 0
            rw [Finsupp.comapDomain_apply, hEq, ha0]
          exact Finsupp.mem_support_iff.mp hsUV hc0
      have hcb : -concreteMapChain R (mvInclUVToV U V) n c = b := by
        apply smallMapFromV_injective R U V n
        have hzero : smallMapFromU R U V n (concreteMapChain R (mvInclUVToU U V) n c) +
            smallMapFromV R U V n (-concreteMapChain R (mvInclUVToV U V) n c) = 0 := by
          have hz := congrArg (fun m : (mayerVietorisShortComplex R U V).X₁.X n ⟶ _ ↦ m c)
            (congrArg (fun h ↦ h.f n) (mayerVietorisShortComplex R U V).zero)
          simpa [prodChainInl, prodChainInr, prodChainFst, prodChainSnd,
            smallMapFromUChainMap, smallMapFromVChainMap, concreteSingularChainMap] using! hz
        rw [hca] at hzero
        exact add_left_cancel (hzero.trans hgab.symm)
      apply Prod.ext
      · change concreteMapChain R (mvInclUVToU U V) n c - 0 = a
        rwa [sub_zero]
      · change 0 - concreteMapChain R (mvInclUVToV U V) n c = b
        rwa [zero_sub]
    · rintro ⟨c, hc⟩
      rw [← hc]
      exact congrArg (fun m : (mayerVietorisShortComplex R U V).X₁.X n ⟶ _ ↦ m c)
        (congrArg (fun h ↦ h.f n) (mayerVietorisShortComplex R U V).zero)
  · 
    intro c₁ c₂ h
    have h1 : concreteMapChain R (mvInclUVToU U V) n c₁ =
        concreteMapChain R (mvInclUVToU U V) n c₂ := by
      have hf := congrArg Prod.fst h
      change concreteMapChain R (mvInclUVToU U V) n c₁ - 0 =
        concreteMapChain R (mvInclUVToU U V) n c₂ - 0 at hf
      simpa only [sub_zero] using hf
    exact concreteMapChain_injective R (f := mvInclUVToU U V)
      (Set.inclusion_injective Set.inter_subset_left) n h1
  · 
    intro z
    let g := ((mayerVietorisShortComplex R U V).map
      (HomologicalComplex.eval _ _ n)).g
    change ∃ p, g.hom p = z
    refine Finsupp.induction_linear z ⟨0, map_zero g.hom⟩
      (fun z₁ z₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦
        ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂] <;> rfl⟩) ?_
    intro ⟨s, hs⟩ r
    rcases hs with hsU | hsV
    · let sU : C(stdSimplex ℝ (Fin (n + 1)), (U : Set X)) :=
        ⟨fun t ↦ ⟨s t, hsU (Set.mem_range_self t)⟩, Continuous.subtype_mk s.continuous _⟩
      refine ⟨(Finsupp.single sU r, 0), ?_⟩
      change smallMapFromU R U V n (Finsupp.single sU r) + smallMapFromV R U V n 0 =
        Finsupp.single ⟨s, Or.inl hsU⟩ r
      simp only [map_zero, add_zero, smallMapFromU, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      rfl
    · let sV : C(stdSimplex ℝ (Fin (n + 1)), (V : Set X)) :=
        ⟨fun t ↦ ⟨s t, hsV (Set.mem_range_self t)⟩, Continuous.subtype_mk s.continuous _⟩
      refine ⟨(0, Finsupp.single sV r), ?_⟩
      change smallMapFromU R U V n 0 + smallMapFromV R U V n (Finsupp.single sV r) =
        Finsupp.single ⟨s, Or.inr hsV⟩ r
      simp only [map_zero, zero_add, smallMapFromV, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      rfl

def mayerVietorisIn (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U ∩ V : Set X) n →ₗ[R]
      SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n :=
  (singularHomologyMap R (mvInclUVToU U V) n).hom.prod
    (-(singularHomologyMap R (mvInclUVToV U V) n).hom)

@[simp]
theorem mayerVietorisIn_apply (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (x : SingularHomology R (U ∩ V : Set X) n) :
    mayerVietorisIn R U V n x =
      (singularHomologyMap R (mvInclUVToU U V) n x,
        -singularHomologyMap R (mvInclUVToV U V) n x) :=
  rfl

def mayerVietorisOut (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n →ₗ[R]
      SingularHomology R X n :=
  (singularHomologyMap R (mvInclUToX U) n).hom.coprod
    (singularHomologyMap R (mvInclVToX V) n).hom

@[simp]
theorem mayerVietorisOut_apply (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : SingularHomology R (U : Set X) n)
    (b : SingularHomology R (V : Set X) n) :
    mayerVietorisOut R U V n (a, b) =
      singularHomologyMap R (mvInclUToX U) n a + singularHomologyMap R (mvInclVToX V) n b :=
  rfl

private def mvEquivX₁ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U ∩ V : Set X) n ≃ₗ[R]
      (mayerVietorisShortComplex R U V).X₁.homology n :=
  (singularHomologyIsoConcrete R (U ∩ V : Set X) n).toLinearEquiv

private def mvEquivX₂ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n) ≃ₗ[R]
      (mayerVietorisShortComplex R U V).X₂.homology n :=
  ((singularHomologyIsoConcrete R (U : Set X) n).toLinearEquiv.prodCongr
    (singularHomologyIsoConcrete R (V : Set X) n).toLinearEquiv).trans
    (prodChainComplexHomologyEquiv _ _ n).symm

private def mvEquivX₃ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    SingularHomology R X n ≃ₗ[R] (mayerVietorisShortComplex R U V).X₃.homology n :=
  haveI : IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n) :=
    isIso_smallChainInclusion_homology R hU hV hUV n
  (singularHomologyIsoConcrete R X n).toLinearEquiv.trans
    (asIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n)).symm.toLinearEquiv

def mayerVietorisBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    SingularHomology R X (n + 1) →ₗ[R] SingularHomology R (U ∩ V : Set X) n :=
  haveI : IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) (n + 1)) :=
    isIso_smallChainInclusion_homology R hU hV hUV (n + 1)
  ((singularHomologyIsoConcrete R (U ∩ V : Set X) n).symm.toLinearEquiv.toLinearMap.comp
    ((mayerVietorisShortExact R U V).δ (n + 1) n (by simp)).hom).comp
    (((singularHomologyIsoConcrete R X (n + 1)).toLinearEquiv.trans
      (asIso (HomologicalComplex.homologyMap (smallChainInclusion R U V)
        (n + 1))).symm.toLinearEquiv).toLinearMap)

private theorem mvEquiv_comm_f (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (x : SingularHomology R (U ∩ V : Set X) n) :
    mvEquivX₂ R U V n (mayerVietorisIn R U V n x) =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).f n
        (mvEquivX₁ R U V n x) := by
  have h1 : (singularHomologyIsoConcrete R (U : Set X) n).hom
      (singularHomologyMap R (mvInclUVToU U V) n x) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToU U V)) n
        ((singularHomologyIsoConcrete R (U ∩ V : Set X) n).hom x) :=
    congrArg (fun m ↦ m x) (singularHomologyIsoConcrete_naturality R (mvInclUVToU U V) n)
  have h2 : (singularHomologyIsoConcrete R (V : Set X) n).hom
      (singularHomologyMap R (mvInclUVToV U V) n x) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToV U V)) n
        ((singularHomologyIsoConcrete R (U ∩ V : Set X) n).hom x) :=
    congrArg (fun m ↦ m x) (singularHomologyIsoConcrete_naturality R (mvInclUVToV U V) n)
  dsimp only [mvEquivX₂, mvEquivX₁, mayerVietorisShortComplex]
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [mayerVietorisIn_apply, Iso.toLinearEquiv_apply, map_neg, h1, h2]
  change HomologicalComplex.homologyMap (prodChainInl _ _) n
      (HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToU U V)) n _) +
    HomologicalComplex.homologyMap (prodChainInr _ _) n
      (-HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToV U V)) n _) = _
  rw [map_neg, ← sub_eq_add_neg]
  have hmap :
      HomologicalComplex.homologyMap
        (concreteSingularChainMap R (mvInclUVToU U V) ≫ prodChainInl _ _ -
          concreteSingularChainMap R (mvInclUVToV U V) ≫ prodChainInr _ _) n =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToU U V)) n ≫
        HomologicalComplex.homologyMap (prodChainInl _ _) n -
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToV U V)) n ≫
        HomologicalComplex.homologyMap (prodChainInr _ _) n := by
    rw [sub_eq_add_neg, HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_neg,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, ← sub_eq_add_neg]
  rw [hmap]
  rfl

private theorem mvEquiv_comm_g (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (p : SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n) :
    mvEquivX₃ R hU hV hUV n (mayerVietorisOut R U V n p) =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).g n
        (mvEquivX₂ R U V n p) := by
  have : IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n) :=
    isIso_smallChainInclusion_homology R hU hV hUV n
  apply (asIso
    (HomologicalComplex.homologyMap (smallChainInclusion R U V) n)).toLinearEquiv.injective
  rcases p with ⟨a, b⟩
  have h1 : (singularHomologyIsoConcrete R X n).hom
      (singularHomologyMap R (mvInclUToX U) n a) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n
        ((singularHomologyIsoConcrete R (U : Set X) n).hom a) :=
    congrArg (fun m ↦ m a) (singularHomologyIsoConcrete_naturality R (mvInclUToX U) n)
  have h2 : (singularHomologyIsoConcrete R X n).hom
      (singularHomologyMap R (mvInclVToX V) n b) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n
        ((singularHomologyIsoConcrete R (V : Set X) n).hom b) :=
    congrArg (fun m ↦ m b) (singularHomologyIsoConcrete_naturality R (mvInclVToX V) n)
  have hLHS :
      (asIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n)).toLinearEquiv
        (mvEquivX₃ R hU hV hUV n (mayerVietorisOut R U V n (a, b))) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n
        ((singularHomologyIsoConcrete R (U : Set X) n).hom a) +
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n
        ((singularHomologyIsoConcrete R (V : Set X) n).hom b) := by
    dsimp only [mvEquivX₃]
    rw [LinearEquiv.trans_apply]
    simp only [Iso.toLinearEquiv_apply, Iso.symm_hom, Iso.inv_hom_id_apply,
      mayerVietorisOut_apply, map_add, h1, h2]
  rw [hLHS]
  have hcomp :
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).g n ≫
        HomologicalComplex.homologyMap (smallChainInclusion R U V) n =
      HomologicalComplex.homologyMap (prodChainFst _ _) n ≫
        HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n +
      HomologicalComplex.homologyMap (prodChainSnd _ _) n ≫
        HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_add]
    congr 1
    dsimp only [mayerVietorisShortComplex]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      smallMapFromUChainMap_comp_incl, smallMapFromVChainMap_comp_incl]
  have hRHS := congrArg (fun m ↦ m (mvEquivX₂ R U V n (a, b))) hcomp
  have hp : prodChainComplexHomologyEquiv _ _ n (mvEquivX₂ R U V n (a, b)) =
      ((singularHomologyIsoConcrete R (U : Set X) n).hom a,
        (singularHomologyIsoConcrete R (V : Set X) n).hom b) := by
    dsimp only [mvEquivX₂]
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hfst : HomologicalComplex.homologyMap (prodChainFst _ _) n (mvEquivX₂ R U V n (a, b)) =
      (singularHomologyIsoConcrete R (U : Set X) n).hom a := congrArg Prod.fst hp
  have hsnd : HomologicalComplex.homologyMap (prodChainSnd _ _) n (mvEquivX₂ R U V n (a, b)) =
      (singularHomologyIsoConcrete R (V : Set X) n).hom b := congrArg Prod.snd hp
  change _ = (HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).g n ≫
    HomologicalComplex.homologyMap (smallChainInclusion R U V) n) (mvEquivX₂ R U V n (a, b))
  rw [hRHS]
  change _ = HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n
      (HomologicalComplex.homologyMap (prodChainFst _ _) n (mvEquivX₂ R U V n (a, b))) +
    HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n
      (HomologicalComplex.homologyMap (prodChainSnd _ _) n (mvEquivX₂ R U V n (a, b)))
  rw [hfst, hsnd]

private theorem mvEquiv_comm_δ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (x : SingularHomology R X (n + 1)) :
    mvEquivX₁ R U V n (mayerVietorisBoundary R hU hV hUV n x) =
      ((mayerVietorisShortExact R U V).δ (n + 1) n (by simp))
        (mvEquivX₃ R hU hV hUV (n + 1) x) := by
  dsimp only [mayerVietorisBoundary, mvEquivX₁, mvEquivX₃]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Iso.toLinearEquiv_apply,
    Iso.symm_hom, Iso.inv_hom_id_apply]

private theorem function_exact_of_shortComplex_exact {R : Type} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.Exact)
    (eA : A ≃ₗ[R] S.X₁) (eB : B ≃ₗ[R] S.X₂) (eC : C ≃ₗ[R] S.X₃)
    (hf : ∀ a, eB (f a) = S.f (eA a))
    (hg : ∀ b, eC (g b) = S.g (eB b)) :
    Function.Exact f g := by
  have hex : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  intro b
  constructor
  · intro hgb
    have h1 : S.g (eB b) = 0 := by rw [← hg b, hgb, map_zero]
    obtain ⟨a', ha'⟩ := (hex (eB b)).mp h1
    refine ⟨eA.symm a', ?_⟩
    apply eB.injective
    rw [hf, LinearEquiv.apply_symm_apply, ha']
  · rintro ⟨a, rfl⟩
    apply eC.injective
    rw [hg, hf, map_zero]
    exact (hex (S.f (eA a))).mpr ⟨eA a, rfl⟩

theorem mayerVietoris_exact_right (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisOut R U V (n + 1)) (mayerVietorisBoundary R hU hV hUV n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₃ (n + 1) n (by simp))
    (mvEquivX₂ R U V (n + 1)) (mvEquivX₃ R hU hV hUV (n + 1)) (mvEquivX₁ R U V n)
    (mvEquiv_comm_g R hU hV hUV (n + 1)) (mvEquiv_comm_δ R hU hV hUV n)

theorem mayerVietoris_exact_left (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisBoundary R hU hV hUV n) (mayerVietorisIn R U V n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₁ (n + 1) n (by simp))
    (mvEquivX₃ R hU hV hUV (n + 1)) (mvEquivX₁ R U V n) (mvEquivX₂ R U V n)
    (mvEquiv_comm_δ R hU hV hUV n) (mvEquiv_comm_f R U V n)

theorem mayerVietoris_exact_mid (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisIn R U V n) (mayerVietorisOut R U V n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₂ n)
    (mvEquivX₁ R U V n) (mvEquivX₂ R U V n) (mvEquivX₃ R hU hV hUV n)
    (mvEquiv_comm_f R U V n) (mvEquiv_comm_g R hU hV hUV n)

def mayerVietorisIsoOfContractibleCover (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)]
    {n : ℕ} (hn : 1 ≤ n) :
    SingularHomology R X (n + 1) ≃ₗ[R] SingularHomology R (U ∩ V : Set X) n :=
  LinearEquiv.ofBijective (mayerVietorisBoundary R hU hV hUV n) ⟨by
    intro x y hxy
    have h0 : mayerVietorisBoundary R hU hV hUV n (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    obtain ⟨p, hp⟩ := (mayerVietoris_exact_right R hU hV hUV n (x - y)).mp h0
    have : Subsingleton (SingularHomology R (U : Set X) (n + 1)) :=
      contractible_singularHomology_subsingleton R (by omega)
    have : Subsingleton (SingularHomology R (V : Set X) (n + 1)) :=
      contractible_singularHomology_subsingleton R (by omega)
    have hp0 : p = 0 := Subsingleton.elim p 0
    rw [hp0, map_zero] at hp
    exact sub_eq_zero.mp hp.symm, by
    intro y
    have : Subsingleton (SingularHomology R (U : Set X) n) :=
      contractible_singularHomology_subsingleton R hn
    have : Subsingleton (SingularHomology R (V : Set X) n) :=
      contractible_singularHomology_subsingleton R hn
    have hy0 : mayerVietorisIn R U V n y = 0 := Subsingleton.elim _ _
    exact (mayerVietoris_exact_left R hU hV hUV n y).mp hy0⟩

theorem mayerVietoris_boundary_zero_injective_of_contractible_cover (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)] :
    Function.Injective (mayerVietorisBoundary R hU hV hUV 0) := by
  intro x y hxy
  have h0 : mayerVietorisBoundary R hU hV hUV 0 (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨p, hp⟩ := (mayerVietoris_exact_right R hU hV hUV 0 (x - y)).mp h0
  have : Subsingleton (SingularHomology R (U : Set X) 1) :=
    contractible_singularHomology_subsingleton R le_rfl
  have : Subsingleton (SingularHomology R (V : Set X) 1) :=
    contractible_singularHomology_subsingleton R le_rfl
  have hp0 : p = 0 := Subsingleton.elim p 0
  rw [hp0, map_zero] at hp
  exact sub_eq_zero.mp hp.symm

def mayerVietorisH1EquivKerOfContractibleCover (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)] :
    SingularHomology R X 1 ≃ₗ[R] LinearMap.ker (mayerVietorisIn R U V 0) :=
  LinearEquiv.ofBijective
    ((mayerVietorisBoundary R hU hV hUV 0).codRestrict (LinearMap.ker (mayerVietorisIn R U V 0))
      fun x ↦ (mayerVietoris_exact_left R hU hV hUV 0 _).mpr ⟨x, rfl⟩)
    ⟨fun x y h ↦ mayerVietoris_boundary_zero_injective_of_contractible_cover R hU hV hUV
        (congrArg Subtype.val h),
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx⟩ := (mayerVietoris_exact_left R hU hV hUV 0 y).mp hy
        exact ⟨x, Subtype.ext hx⟩⟩

theorem mayerVietoris_trivial_H1_of_pathConnected_inter (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)]
    [PathConnectedSpace (U ∩ V : Set X)] :
    Subsingleton (SingularHomology R X 1) := by
  have : Subsingleton (LinearMap.ker (mayerVietorisIn R U V 0)) := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
    have ha0 : a = 0 := by
      have hfst := congrArg Prod.fst ha
      simp only [mayerVietorisIn_apply, Prod.fst_zero] at hfst
      have haug := congrArg (singularHomologyZeroAug R (U : Set X)) hfst
      rw [singularHomologyZeroAug_naturality, map_zero] at haug
      exact (pathConnectedSingularHomologyZeroEquiv R).injective
        (by simpa only [pathConnectedSingularHomologyZeroEquiv_apply, map_zero] using haug)
    have hb0 : b = 0 := by
      have hfst := congrArg Prod.fst hb
      simp only [mayerVietorisIn_apply, Prod.fst_zero] at hfst
      have haug := congrArg (singularHomologyZeroAug R (U : Set X)) hfst
      rw [singularHomologyZeroAug_naturality, map_zero] at haug
      exact (pathConnectedSingularHomologyZeroEquiv R).injective
        (by simpa only [pathConnectedSingularHomologyZeroEquiv_apply, map_zero] using haug)
    change a = b
    rw [ha0, hb0]
  exact (mayerVietorisH1EquivKerOfContractibleCover R hU hV hUV).toEquiv.subsingleton

end MayerVietoris

section SphereHomology

abbrev EuclSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

theorem euclSphere_norm_sq {k : ℕ} (x : EuclSphere k) :
    ∑ i : Fin (k + 1), (x.val i) ^ 2 = 1 := by
  have h1 : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) x.val
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [h1, one_pow] at h2
  exact h2.symm

theorem euclSphere_mem_iff {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 1))) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↔
      ∑ i : Fin (k + 1), (v i) ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) v
  simp only [Real.norm_eq_abs, sq_abs] at h2
  constructor
  · intro h; rw [← h2, h, one_pow]
  · intro h
    have hsq : ‖v‖ ^ 2 = 1 := h2.trans h
    nlinarith [norm_nonneg v]

def euclSphereZeroHomeomorphBool : EuclSphere 0 ≃ₜ Bool where
  toFun x := decide (0 ≤ x.val 0)
  invFun b := ⟨WithLp.toLp 2 (fun _ ↦ if b then (1 : ℝ) else -1), by
    rw [euclSphere_mem_iff]
    cases b <;> simp⟩
  left_inv x := by
    have hx : (x.val 0) ^ 2 = 1 := by simpa only [Nat.reduceAdd, Fin.isValue, sq_eq_one_iff,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using euclSphere_norm_sq x
    have hcases : x.val 0 = 1 ∨ x.val 0 = -1 := sq_eq_one_iff.mp hx
    apply Subtype.ext
    ext i
    fin_cases i
    rcases hcases with h1 | h2
    · simp only [Nat.reduceAdd, Fin.isValue, h1, zero_le_one, decide_true, ↓reduceIte, Fin.zero_eta]
    · simp only [Nat.reduceAdd, Fin.isValue, h2, Left.nonneg_neg_iff, decide_eq_true_eq,
        Fin.zero_eta, ite_eq_right_iff, isEmpty_Prop, not_le, zero_lt_one, IsEmpty.forall_iff]
  right_inv b := by cases b <;> simp
  continuous_toFun := by
    rw [continuous_discrete_rng]
    intro b
    have hcont : Continuous (fun x : EuclSphere 0 ↦ x.val 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
    cases b
    · have heq : (fun x : EuclSphere 0 ↦ decide (0 ≤ x.val 0)) ⁻¹' {false} =
          (fun x : EuclSphere 0 ↦ x.val 0) ⁻¹' Set.Iio 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_le,
          Set.mem_Iio]
      rw [heq]
      exact isOpen_Iio.preimage hcont
    · have heq : (fun x : EuclSphere 0 ↦ decide (0 ≤ x.val 0)) ⁻¹' {true} =
          (fun x : EuclSphere 0 ↦ x.val 0) ⁻¹' Set.Ioi (-1 : ℝ) := by
        ext x
        have hx : (x.val 0) ^ 2 = 1 := by simpa only [Nat.reduceAdd, Fin.isValue, sq_eq_one_iff,
            Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton] using euclSphere_norm_sq x
        rcases sq_eq_one_iff.mp hx with h | h <;> simp [h]
      rw [heq]
      exact isOpen_Ioi.preimage hcont
  continuous_invFun := continuous_of_discreteTopology

private def euclSphereSouthPole (k : ℕ) : EuclSphere (k + 1) :=
  ⟨WithLp.toLp 2 (fun i : Fin (k + 2) ↦ if i = Fin.last (k + 1) then (-1 : ℝ) else 0), by
    rw [euclSphere_mem_iff]
    simp⟩

def euclSphereLower (k : ℕ) : Set (EuclSphere (k + 1)) :=
  {x | x.val (Fin.last (k + 1)) < 1}

def euclSphereUpper (k : ℕ) : Set (EuclSphere (k + 1)) :=
  {x | -1 < x.val (Fin.last (k + 1))}

theorem isOpen_euclSphereLower (k : ℕ) : IsOpen (euclSphereLower k) :=
  isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
    continuous_subtype_val) continuous_const

theorem isOpen_euclSphereUpper (k : ℕ) : IsOpen (euclSphereUpper k) :=
  isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
      continuous_subtype_val)

theorem euclSphereLower_union_upper (k : ℕ) :
    euclSphereLower k ∪ euclSphereUpper k = Set.univ := by
  ext x
  simp only [Set.mem_union, euclSphereLower, euclSphereUpper, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  by_contra h
  push Not at h
  linarith

theorem euclSphereLower_contractible (k : ℕ) :
    ContractibleSpace (euclSphereLower k : Set (EuclSphere (k + 1))) := by
  let s₀ : (euclSphereLower k : Set (EuclSphere (k + 1))) :=
    ⟨euclSphereSouthPole k, by simp [euclSphereLower, euclSphereSouthPole]⟩
  let w : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) →
      EuclideanSpace ℝ (Fin (k + 2)) :=
    fun p ↦ (1 - (p.1 : ℝ)) • p.2.val.val + (p.1 : ℝ) • (euclSphereSouthPole k).val
  have hw_cont : Continuous w := by
    have ht : Continuous (fun p : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) ↦
        (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun p : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) ↦
        p.2.val.val) := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ht).smul hx).add (ht.smul continuous_const)
  have hw_ne : ∀ p, w p ≠ 0 := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ h0
    have hlast : (1 - t) * x.val (Fin.last (k + 1)) - t = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 2)) ↦ v (Fin.last (k + 1))) h0
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
        ↓reduceIte, mul_neg, mul_one, PiLp.zero_apply] at h
      linarith
    have hother : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → (1 - t) * x.val i = 0 := by
      intro i hi
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 2)) ↦ v i) h0
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
        hi, ↓reduceIte, mul_zero, add_zero, PiLp.zero_apply] at h
      exact h
    by_cases ht1' : t = 1
    · subst ht1'; linarith
    · have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht1')
      have hxother : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → x.val i = 0 := by
        intro i hi
        exact (mul_eq_zero.mp (hother i hi)).resolve_left (ne_of_gt h1mt)
      have hsq : (x.val (Fin.last (k + 1))) ^ 2 = 1 := by
        have hsum := euclSphere_norm_sq x
        rw [Fin.sum_univ_castSucc] at hsum
        have hzero : ∑ i : Fin (k + 1), (x.val i.castSucc) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hxother i.castSucc (Fin.castSucc_ne_last i), zero_pow (by norm_num)]
        linarith
      have hxlt : x.val (Fin.last (k + 1)) < 1 := hxU
      rcases sq_eq_one_iff.mp hsq with h1 | hneg1
      · linarith
      · rw [hneg1] at hlast
        linarith
  have hw_mem : ∀ p,
      (‖w p‖⁻¹ • w p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := by
    intro p
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne p))]
  have hw_lower : ∀ p, (‖w p‖⁻¹ • w p) (Fin.last (k + 1)) < 1 := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩
    have hpos : 0 < ‖w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩‖ := norm_pos_iff.mpr (hw_ne _)
    change ‖w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩‖⁻¹ *
      w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) < 1
    rw [inv_mul_lt_iff₀ hpos, mul_one]
    by_contra hge
    push Not at hge
    have hnormsq : ‖w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩‖ ^ 2 =
        (∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2) +
          (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1))) ^ 2 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 2) ↦ ℝ)
        (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩)
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [h, Fin.sum_univ_castSucc]
    have hsum_nonneg :
        0 ≤ ∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_le :
        ∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 ≤ 0 := by
      nlinarith
    have hsum0 :
        ∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 = 0 :=
      le_antisymm hsum_le hsum_nonneg
    have hw_zero : ∀ i : Fin (k + 1), w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc = 0 := by
      intro i
      have hsq0 : (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    have hw_last : w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) =
        (1 - t) * x.val (Fin.last (k + 1)) - t := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
        ↓reduceIte, mul_neg, mul_one]
      ring
    by_cases ht1' : t = 1
    · have hval : w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) = -1 := by
        rw [hw_last, ht1']; ring
      linarith
    · have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht1')
      have hxother : ∀ i : Fin (k + 1), x.val i.castSucc = 0 := by
        intro i
        have hi := hw_zero i
        simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
          Fin.castSucc_ne_last i, ↓reduceIte, mul_zero, add_zero] at hi
        exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt h1mt)
      have hsq : (x.val (Fin.last (k + 1))) ^ 2 = 1 := by
        have hsum := euclSphere_norm_sq x
        rw [Fin.sum_univ_castSucc] at hsum
        have hz : ∑ i : Fin (k + 1), (x.val i.castSucc) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hxother i, zero_pow (by norm_num)]
        linarith
      have hxlt : x.val (Fin.last (k + 1)) < 1 := hxU
      rcases sq_eq_one_iff.mp hsq with h1 | hneg1
      · linarith
      · have hval : w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) = -1 := by
          rw [hw_last, hneg1]; ring
        linarith
  have hH_cont :
      Continuous (fun p : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) ↦
      (⟨⟨‖w p‖⁻¹ • w p, hw_mem p⟩, hw_lower p⟩ :
        (euclSphereLower k : Set (EuclSphere (k + 1))))) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (hw_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hw_ne p)).smul hw_cont
  let H : ContinuousMap.Homotopy
      (ContinuousMap.id (euclSphereLower k : Set (EuclSphere (k + 1))))
      (ContinuousMap.const _ s₀) :=
    { toFun := fun p ↦ ⟨⟨‖w p‖⁻¹ • w p, hw_mem p⟩, hw_lower p⟩
      continuous_toFun := hH_cont
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hw0 : w (0, x) = x.val.val := by simp only [Icc.coe_zero, sub_zero, one_smul,
            zero_smul, add_zero, w]
        change ‖w (0, x)‖⁻¹ • w (0, x) = x.val.val
        rw [hw0, mem_sphere_zero_iff_norm.mp x.val.property, inv_one, one_smul]
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hw1 : w (1, x) = (euclSphereSouthPole k).val := by simp only [Icc.coe_one, sub_self,
            zero_smul, one_smul, zero_add, w]
        change ‖w (1, x)‖⁻¹ • w (1, x) = (euclSphereSouthPole k).val
        rw [hw1, mem_sphere_zero_iff_norm.mp (euclSphereSouthPole k).property, inv_one, one_smul] }
  refine ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ s₀
    left_inv := ⟨H.symm⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

private def euclSphereLowerHomeomorphUpper (k : ℕ) :
    (euclSphereLower k : Set (EuclSphere (k + 1))) ≃ₜ
      (euclSphereUpper k : Set (EuclSphere (k + 1))) where
  toFun x := ⟨⟨-x.val.val, by simp [mem_sphere_zero_iff_norm.mp x.val.property]⟩,
    by
      have hx : x.val.val (Fin.last (k + 1)) < 1 := x.property
      simp only [euclSphereUpper, Set.mem_ofPred_eq, PiLp.neg_apply]; linarith⟩
  invFun y := ⟨⟨-y.val.val, by simp [mem_sphere_zero_iff_norm.mp y.val.property]⟩,
    by
      have hy : -1 < y.val.val (Fin.last (k + 1)) := y.property
      simp only [euclSphereLower, Set.mem_ofPred_eq, PiLp.neg_apply]; linarith⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact neg_neg x.val.val
  right_inv y := by apply Subtype.ext; apply Subtype.ext; exact neg_neg y.val.val
  continuous_toFun := Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val).neg _) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val).neg _) _

theorem euclSphereUpper_contractible (k : ℕ) :
    ContractibleSpace (euclSphereUpper k : Set (EuclSphere (k + 1))) :=
  have : ContractibleSpace (euclSphereLower k : Set (EuclSphere (k + 1))) :=
    euclSphereLower_contractible k
  (euclSphereLowerHomeomorphUpper k).symm.contractibleSpace

def euclSphereInterHomotopyEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv
      ((euclSphereLower k ∩ euclSphereUpper k : Set (EuclSphere (k + 1))) : Type)
      (EuclSphere k) := by
  let ISet := (euclSphereLower k ∩ euclSphereUpper k : Set (EuclSphere (k + 1)))
  let proj : ISet → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin (k + 1) ↦ x.val.val i.castSucc)
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) i.castSucc).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  have hproj_norm_sq : ∀ x : ISet,
      ‖proj x‖ ^ 2 = 1 - (x.val.val (Fin.last (k + 1))) ^ 2 := by
    intro x
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) (proj x)
    simp only [Real.norm_eq_abs, sq_abs, proj] at h1
    have h2 := euclSphere_norm_sq x.val
    rw [Fin.sum_univ_castSucc] at h2
    linarith
  have hproj_pos : ∀ x : ISet, 0 < ‖proj x‖ := by
    intro x
    have hsq : 0 < ‖proj x‖ ^ 2 := by
      rw [hproj_norm_sq x]
      have hlt : x.val.val (Fin.last (k + 1)) < 1 := x.property.1
      have hgt : -1 < x.val.val (Fin.last (k + 1)) := x.property.2
      nlinarith
    nlinarith [norm_nonneg (proj x)]
  have hproj_mem : ∀ x : ISet,
      ‖proj x‖⁻¹ • proj x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    intro x
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (ne_of_gt (hproj_pos x))]
  let toFun : C(ISet, EuclSphere k) :=
    ⟨fun x ↦ ⟨‖proj x‖⁻¹ • proj x, hproj_mem x⟩,
      Continuous.subtype_mk
        ((hproj_cont.norm.inv₀ fun x ↦ ne_of_gt (hproj_pos x)).smul hproj_cont) _⟩
  have hsnoc_mem : ∀ y : EuclSphere k,
      WithLp.toLp 2 (Fin.snoc (fun i : Fin (k + 1) ↦ y.val i) (0 : ℝ)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := by
    intro y
    rw [euclSphere_mem_iff, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact euclSphere_norm_sq y
  have hsnoc_inter : ∀ y : EuclSphere k,
      (⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin (k + 1) ↦ y.val i) (0 : ℝ)), hsnoc_mem y⟩ :
        EuclSphere (k + 1)) ∈ euclSphereLower k ∩ euclSphereUpper k := by
    intro y
    simp only [Set.mem_inter_iff, euclSphereLower, euclSphereUpper, Set.mem_ofPred_eq,
      Fin.snoc_last]
    constructor <;> norm_num
  let invFun : C(EuclSphere k, ISet) :=
    ⟨fun y ↦
        ⟨⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin (k + 1) ↦ y.val i) (0 : ℝ)), hsnoc_mem y⟩,
        hsnoc_inter y⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _) _
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact continuous_const
      · simp only [Fin.snoc_castSucc]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) j).comp
          continuous_subtype_val⟩
  have hright : toFun.comp invFun = ContinuousMap.id _ := by
    ext y
    have hp : proj (invFun y) = y.val := by
      ext i
      simp only [ContinuousMap.coe_mk, Fin.snoc_castSucc, invFun, proj]
    change (‖proj (invFun y)‖⁻¹ • proj (invFun y)) _ = y.val _
    rw [hp, mem_sphere_zero_iff_norm.mp y.property, inv_one, one_smul]
  
  let v : unitInterval × ISet → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun p ↦ WithLp.toLp 2
      (Fin.snoc (fun i : Fin (k + 1) ↦ p.2.val.val i.castSucc)
        ((1 - (p.1 : ℝ)) * p.2.val.val (Fin.last (k + 1))))
  have hv_cont : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    · simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) j.castSucc).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hv_norm_sq : ∀ p : unitInterval × ISet,
      ‖v p‖ ^ 2 =
        ‖proj p.2‖ ^ 2 + ((1 - (p.1 : ℝ)) * p.2.val.val (Fin.last (k + 1))) ^ 2 := by
    intro p
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 2) ↦ ℝ) (v p)
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [h1, Fin.sum_univ_castSucc]
    have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) (proj p.2)
    simp only [Real.norm_eq_abs, sq_abs, proj] at h2
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← h2]
  have hv_pos : ∀ p : unitInterval × ISet, 0 < ‖v p‖ := by
    intro p
    have hp := hproj_pos p.2
    have hsq : 0 < ‖v p‖ ^ 2 := by rw [hv_norm_sq p]; nlinarith
    nlinarith [norm_nonneg (v p)]
  have hv_mem : ∀ p : unitInterval × ISet,
      ‖v p‖⁻¹ • v p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := by
    intro p
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (ne_of_gt (hv_pos p))]
  have hv_inter : ∀ p : unitInterval × ISet,
      (⟨‖v p‖⁻¹ • v p, hv_mem p⟩ : EuclSphere (k + 1)) ∈
        euclSphereLower k ∩ euclSphereUpper k := by
    intro p
    have hpos : 0 < ‖v p‖ := hv_pos p
    have hlast_sq : (v p (Fin.last (k + 1))) ^ 2 < ‖v p‖ ^ 2 := by
      have hp := hproj_pos p.2
      rw [hv_norm_sq p]
      simp only [v, Fin.snoc_last]
      nlinarith
    have habs : |v p (Fin.last (k + 1))| < ‖v p‖ := by
      have h1 : |v p (Fin.last (k + 1))| ^ 2 < ‖v p‖ ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (v p (Fin.last (k + 1)))]
    have hlt1 : ‖v p‖⁻¹ * v p (Fin.last (k + 1)) < 1 := by
      rw [inv_mul_lt_iff₀ hpos, mul_one]
      exact lt_of_le_of_lt (le_abs_self _) habs
    have hgt1 : -1 < ‖v p‖⁻¹ * v p (Fin.last (k + 1)) := by
      have hneg : -(‖v p‖) < v p (Fin.last (k + 1)) := (abs_lt.mp habs).1
      rw [lt_inv_mul_iff₀ hpos]
      linarith
    exact ⟨hlt1, hgt1⟩
  have hH_cont : Continuous (fun p : unitInterval × ISet ↦
      (⟨⟨‖v p‖⁻¹ • v p, hv_mem p⟩, hv_inter p⟩ : ISet)) :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((hv_cont.norm.inv₀ fun p ↦ ne_of_gt (hv_pos p)).smul hv_cont) _) _
  let H : ContinuousMap.Homotopy (ContinuousMap.id ISet) (invFun.comp toFun) :=
    { toFun := fun p ↦ ⟨⟨‖v p‖⁻¹ • v p, hv_mem p⟩, hv_inter p⟩
      continuous_toFun := hH_cont
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hv0 : v (0, x) = x.val.val := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Icc.coe_zero, sub_zero, one_mul, Fin.snoc_last, v]
          · simp only [Icc.coe_zero, sub_zero, one_mul, Fin.snoc_castSucc, v]
        change ‖v (0, x)‖⁻¹ • v (0, x) = x.val.val
        rw [hv0, mem_sphere_zero_iff_norm.mp x.val.property, inv_one, one_smul]
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hv1_norm : ‖v (1, x)‖ = ‖proj x‖ := by
          have hsq : ‖v (1, x)‖ ^ 2 = ‖proj x‖ ^ 2 := by
            rw [hv_norm_sq (1, x)]; simp only [Icc.coe_one, sub_self, zero_mul, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          nlinarith [norm_nonneg (v (1, x)), norm_nonneg (proj x)]
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change ‖v (1, x)‖⁻¹ * v (1, x) (Fin.last (k + 1)) = _
          simp only [Icc.coe_one, sub_self, zero_mul, Fin.snoc_last, mul_zero,
              ContinuousMap.comp_apply, ContinuousMap.coe_mk, v, invFun]
        · change ‖v (1, x)‖⁻¹ * v (1, x) j.castSucc = _
          rw [hv1_norm]
          simp [v, invFun, toFun, proj] }
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := ⟨H.symm⟩
      right_inv := by rw [hright] }

theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) [PathConnectedSpace Y] : PathConnectedSpace X := by
  have hne : Nonempty X := ⟨e.invFun (Classical.arbitrary Y)⟩
  refine ⟨hne, fun x y ↦ ?_⟩
  have h1 : Joined (e.toFun x) (e.toFun y) := PathConnectedSpace.joined _ _
  have h2 : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
    h1.map e.invFun.continuous
  have hL : Joined (e.invFun (e.toFun x)) x := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{
      toFun := fun t ↦ H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.map_zero_left x
      target' := H.map_one_left x }⟩
  have hR : Joined (e.invFun (e.toFun y)) y := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{
      toFun := fun t ↦ H (t, y)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.map_zero_left y
      target' := H.map_one_left y }⟩
  exact (hL.symm.trans h2).trans hR

theorem euclSphere_pathConnected (k : ℕ) : PathConnectedSpace (EuclSphere (k + 1)) := by
  have : ContractibleSpace (euclSphereLower k : Set (EuclSphere (k + 1))) :=
    euclSphereLower_contractible k
  have : ContractibleSpace (euclSphereUpper k : Set (EuclSphere (k + 1))) :=
    euclSphereUpper_contractible k
  let z : EuclSphere (k + 1) :=
    ⟨WithLp.toLp 2 (fun i : Fin (k + 2) ↦ if i = 0 then (1 : ℝ) else 0), by
      rw [euclSphere_mem_iff]; simp⟩
  have hzU : z ∈ euclSphereLower k := by
    have h0ne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; have := congrArg Fin.val h; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod,
          Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false] at this
    simp only [euclSphereLower, mem_ofPred_eq, h0ne.symm, ↓reduceIte, zero_lt_one, z]
  have hzV : z ∈ euclSphereUpper k := by
    have h0ne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; have := congrArg Fin.val h; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod,
          Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false] at this
    simp only [euclSphereUpper, mem_ofPred_eq, h0ne.symm, ↓reduceIte, Left.neg_neg_iff,
        zero_lt_one, z]
  have hjoin : ∀ x : EuclSphere (k + 1), Joined z x := by
    intro x
    have hx : x ∈ euclSphereLower k ∨ x ∈ euclSphereUpper k := by
      have := euclSphereLower_union_upper k
      rw [← Set.mem_union, this]
      trivial
    rcases hx with hxU | hxV
    · exact (PathConnectedSpace.joined
        (⟨z, hzU⟩ : (euclSphereLower k : Set (EuclSphere (k + 1))))
        ⟨x, hxU⟩).map continuous_subtype_val
    · exact (PathConnectedSpace.joined
        (⟨z, hzV⟩ : (euclSphereUpper k : Set (EuclSphere (k + 1))))
        ⟨x, hxV⟩).map continuous_subtype_val
  exact ⟨⟨z⟩, fun x y ↦ (hjoin x).symm.trans (hjoin y)⟩

theorem singularHomology_euclSphere_subsingleton (R : Type) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, m ≠ 0 → m ≠ k → Subsingleton (SingularHomology R (EuclSphere k) m) := by
  induction k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ k ih =>
      cases k with
      | zero =>
          intro m hm0 hm1
          have : ContractibleSpace (euclSphereLower 0 : Set (EuclSphere 1)) :=
            euclSphereLower_contractible 0
          have : ContractibleSpace (euclSphereUpper 0 : Set (EuclSphere 1)) :=
            euclSphereUpper_contractible 0
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          have hn : 1 ≤ n := by omega
          let e := (mayerVietorisIsoOfContractibleCover R (isOpen_euclSphereLower 0)
            (isOpen_euclSphereUpper 0) (euclSphereLower_union_upper 0) hn).trans
            (homotopyEquivSingularHomologyEquiv R
              ((euclSphereInterHomotopyEquiv 0).trans
                euclSphereZeroHomeomorphBool.toHomotopyEquiv) n)
          have : Subsingleton (SingularHomology R Bool n) :=
            totallyDisconnected_singularHomology_subsingleton R hn
          exact e.toEquiv.subsingleton
      | succ k =>
          intro m hm0 hmk
          have : ContractibleSpace (euclSphereLower (k + 1) : Set (EuclSphere (k + 2))) :=
            euclSphereLower_contractible (k + 1)
          have : ContractibleSpace (euclSphereUpper (k + 1) : Set (EuclSphere (k + 2))) :=
            euclSphereUpper_contractible (k + 1)
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          by_cases hn0 : n = 0
          · subst hn0
            have : PathConnectedSpace (EuclSphere (k + 1)) := euclSphere_pathConnected k
            have : PathConnectedSpace
                ((euclSphereLower (k + 1) ∩ euclSphereUpper (k + 1) :
                  Set (EuclSphere (k + 2))) : Type) :=
              pathConnectedSpace_of_homotopyEquiv (euclSphereInterHomotopyEquiv (k + 1))
            exact mayerVietoris_trivial_H1_of_pathConnected_inter R (isOpen_euclSphereLower (k + 1))
              (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1))
          · have hn : 1 ≤ n := by omega
            let e := (mayerVietorisIsoOfContractibleCover R (isOpen_euclSphereLower (k + 1))
              (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1)) hn).trans
              (homotopyEquivSingularHomologyEquiv R (euclSphereInterHomotopyEquiv (k + 1)) n)
            have : Subsingleton (SingularHomology R (EuclSphere (k + 1)) n) :=
              ih (by omega) n hn0 (by omega)
            exact e.toEquiv.subsingleton

end SphereHomology

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace TopologyByExample

section ChainInterface

variable (R : Type) [CommRing R]

/-- the chain `z` represents the homology class `x` -/
def IsClassOf {X : Type u} [TopologicalSpace X] {n : ℕ}
    (z : ConcreteChain R X (n + 1)) (x : SingularHomology R X (n + 1)) : Prop :=
  ∃ c : (concreteSingularChainComplex R X).cycles (n + 1),
    (concreteSingularChainComplex R X).iCycles (n + 1) c = z ∧
    (concreteSingularChainComplex R X).homologyπ (n + 1) c =
      (singularHomologyIsoConcrete R X (n + 1)).hom x

variable {R}
variable {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y] {n : ℕ}

theorem concrete_d_apply (n : ℕ) (z : ConcreteChain R X (n + 1)) :
    (concreteSingularChainComplex R X).d (n + 1) n z = concreteBoundary R X n z := by
  rw [concreteSingularChainComplex_d_succ]; rfl

theorem IsClassOf.isCycle {z : ConcreteChain R X (n + 1)} {x : SingularHomology R X (n + 1)}
    (h : IsClassOf R z x) : concreteBoundary R X n z = 0 := by
  obtain ⟨c, hc, -⟩ := h
  rw [← concrete_d_apply, ← hc]
  have := congrArg (fun m => m.hom c)
    ((concreteSingularChainComplex R X).iCycles_d (n + 1) n)
  exact this

theorem exists_isClassOf (x : SingularHomology R X (n + 1)) :
    ∃ z : ConcreteChain R X (n + 1), IsClassOf R z x := by
  have hs : Function.Surjective ((concreteSingularChainComplex R X).homologyπ (n + 1)) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨c, hc⟩ := hs ((singularHomologyIsoConcrete R X (n + 1)).hom x)
  exact ⟨_, c, rfl, hc⟩

theorem exists_class_of_cycle (z : ConcreteChain R X (n + 1))
    (hz : concreteBoundary R X n z = 0) : ∃ x, IsClassOf R z x := by
  let K := concreteSingularChainComplex R X
  let φ : ModuleCat.of R (ULift.{u} R) ⟶ K.X (n + 1) :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton R (ConcreteChain R X (n + 1)) z).comp
      (ULift.moduleEquiv (R := R) (M := R)).toLinearMap)
  have hφ : φ ≫ K.d (n + 1) n = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change K.d (n + 1) n (r.down • z) = 0
    rw [map_smul]
    have : K.d (n + 1) n z = 0 := by rw [concrete_d_apply, hz]
    rw [this, smul_zero]
  let c := K.liftCycles φ n (by simp) hφ (ULift.up 1)
  have hc : K.iCycles (n + 1) c = z := by
    have := congrArg (fun m => m.hom (ULift.up (1 : R))) (K.liftCycles_i φ n (by simp) hφ)
    refine Eq.trans this ?_
    change (1 : R) • z = z
    rw [one_smul]
  refine ⟨(singularHomologyIsoConcrete R X (n + 1)).inv (K.homologyπ (n + 1) c), c, hc, ?_⟩
  have := congrArg (fun m => m.hom (K.homologyπ (n + 1) c))
    (singularHomologyIsoConcrete R X (n + 1)).inv_hom_id
  exact this.symm

theorem IsClassOf.sub {z z' : ConcreteChain R X (n + 1)} {x x' : SingularHomology R X (n + 1)}
    (h : IsClassOf R z x) (h' : IsClassOf R z' x') : IsClassOf R (z - z') (x - x') := by
  obtain ⟨c, hc, hx⟩ := h
  obtain ⟨c', hc', hx'⟩ := h'
  exact ⟨c - c', by rw [map_sub, hc, hc'], by rw [map_sub, hx, hx', map_sub]⟩

theorem IsClassOf.eq_zero_iff {z : ConcreteChain R X (n + 1)}
    {x : SingularHomology R X (n + 1)} (h : IsClassOf R z x) :
    x = 0 ↔ ∃ w : ConcreteChain R X (n + 2), concreteBoundary R X (n + 1) w = z := by
  let K := concreteSingularChainComplex R X
  obtain ⟨c, hc, hx⟩ := h
  have hinj : Function.Injective (singularHomologyIsoConcrete R X (n + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hiinj : Function.Injective (K.iCycles (n + 1)) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h0 : x = 0 ↔ K.homologyπ (n + 1) c = 0 := by
    rw [hx]
    constructor
    · rintro rfl; exact map_zero _
    · intro h; exact hinj (by rw [h, map_zero])
  rw [h0]
  have hex : (ShortComplex.mk (K.toCycles (n + 2) (n + 1)) (K.homologyπ (n + 1))
      (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n + 2) (n + 1) (by simp))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hex c h
    refine ⟨w, ?_⟩
    rw [← concrete_d_apply, ← hc, ← hw]
    have := congrArg (fun m => m.hom w) (K.toCycles_i (n + 2) (n + 1))
    exact this.symm
  · rintro ⟨w, hw⟩
    have hcw : K.toCycles (n + 2) (n + 1) w = c := by
      apply hiinj
      rw [hc, ← hw, ← concrete_d_apply]
      have := congrArg (fun m => m.hom w) (K.toCycles_i (n + 2) (n + 1))
      exact this
    rw [← hcw]
    have := congrArg (fun m => m.hom w) (K.toCycles_comp_homologyπ (n + 2) (n + 1))
    exact this

theorem IsClassOf.map (f : C(X, Y)) {z : ConcreteChain R X (n + 1)}
    {x : SingularHomology R X (n + 1)} (h : IsClassOf R z x) :
    IsClassOf R (concreteMapChain R f (n + 1) z) (singularHomologyMap R f (n + 1) x) := by
  obtain ⟨c, hc, hx⟩ := h
  refine ⟨HomologicalComplex.cyclesMap (concreteSingularChainMap R f) (n + 1) c, ?_, ?_⟩
  · have := congrArg (fun m => m.hom c)
      (HomologicalComplex.cyclesMap_i (concreteSingularChainMap R f) (n + 1))
    refine Eq.trans this ?_
    change (concreteSingularChainMap R f).f (n + 1)
      ((concreteSingularChainComplex R X).iCycles (n + 1) c) = _
    rw [hc]; rfl
  · have h1 := congrArg (fun m => m.hom c)
      (HomologicalComplex.homologyπ_naturality (concreteSingularChainMap R f) (n + 1))
    have h2 := congrArg (fun m => m.hom x) (singularHomologyIsoConcrete_naturality R f (n + 1))
    refine Eq.trans h1.symm ?_
    refine Eq.trans ?_ h2.symm
    change HomologicalComplex.homologyMap (concreteSingularChainMap R f) (n + 1)
      ((concreteSingularChainComplex R X).homologyπ (n + 1) c) = _
    rw [hx]; rfl

theorem exists_boundary_of_subsingleton [Subsingleton (SingularHomology R X (n + 1))]
    (z : ConcreteChain R X (n + 1)) (hz : concreteBoundary R X n z = 0) :
    ∃ w : ConcreteChain R X (n + 2), concreteBoundary R X (n + 1) w = z := by
  obtain ⟨x, hx⟩ := exists_class_of_cycle z hz
  exact hx.eq_zero_iff.1 (Subsingleton.elim _ _)

theorem subsingleton_of_boundary
    (h : ∀ z : ConcreteChain R X (n + 1), concreteBoundary R X n z = 0 →
      ∃ w : ConcreteChain R X (n + 2), concreteBoundary R X (n + 1) w = z) :
    Subsingleton (SingularHomology R X (n + 1)) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : SingularHomology R X (n + 1), x = 0 := by
    intro x
    obtain ⟨z, hz⟩ := exists_isClassOf x
    exact hz.eq_zero_iff.2 (h z hz.isCycle)
  rw [key x, key y]

/-- homotopic maps: chain-level consequence -/
theorem exists_boundary_sub_of_homotopic_id {f : C(X, X)} (hf : f.Homotopic (ContinuousMap.id X))
    (z : ConcreteChain R X (n + 1)) (hz : concreteBoundary R X n z = 0) :
    ∃ w : ConcreteChain R X (n + 2),
      concreteBoundary R X (n + 1) w = concreteMapChain R f (n + 1) z - z := by
  obtain ⟨x, hx⟩ := exists_class_of_cycle z hz
  have h1 := (hx.map f).sub hx
  refine h1.eq_zero_iff.1 ?_
  rw [singularHomologyMap_congr_homotopic R hf, singularHomologyMap_id]
  simp

end ChainInterface

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace TopologyByExample

section CircleProduct

variable (R : Type) [CommRing R]

theorem subsingleton_homology_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    Subsingleton (SingularHomology R X n) := by
  have h1 : IsEmpty (C(stdSimplex ℝ (Fin (n + 1)), X)) :=
    ⟨fun f => isEmptyElim (f (stdSimplex.vertex 0))⟩
  have h2 : Subsingleton (ConcreteChain R X n) := inferInstance
  have h3 : IsZero ((concreteSingularChainComplex R X).X n) :=
    ModuleCat.isZero_of_subsingleton _
  have h4 : IsZero ((concreteSingularChainComplex R X).homology n) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ h3
  have h5 : IsZero (SingularHomology R X n) := h4.of_iso (singularHomologyIsoConcrete R X n)
  exact ModuleCat.subsingleton_of_isZero h5

/-- the part of a product over a subset of the first factor -/
def fstPreimageHomeo {A Y : Type u} [TopologicalSpace A] [TopologicalSpace Y] (s : Set A) :
    ↥(Prod.fst ⁻¹' s : Set (A × Y)) ≃ₜ s × Y where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_snd_equiv (S : Type u) [TopologicalSpace S] [ContractibleSpace S]
    (Y : Type u) [TopologicalSpace Y] :
    ∃ e : ContinuousMap.HomotopyEquiv (S × Y) Y, e.toFun = ⟨Prod.snd, continuous_snd⟩ := by
  obtain ⟨p, hp⟩ := id_nullhomotopic S
  refine ⟨{ toFun := ⟨Prod.snd, continuous_snd⟩
            invFun := ⟨fun y => (p, y), by fun_prop⟩
            left_inv := ?_
            right_inv := ?_ }, rfl⟩
  · have := (hp.symm).prodMap (ContinuousMap.Homotopic.refl (ContinuousMap.id Y))
    exact this
  · exact ContinuousMap.Homotopic.refl (ContinuousMap.id Y)

theorem exists_snd_equiv_preimage {A Y : Type u} [TopologicalSpace A] [TopologicalSpace Y]
    (s : Set A) [ContractibleSpace s] :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(Prod.fst ⁻¹' s : Set (A × Y)) Y,
      e.toFun = ⟨fun p => p.1.2, by fun_prop⟩ := by
  obtain ⟨e, he⟩ := exists_snd_equiv s Y
  refine ⟨(fstPreimageHomeo s).toHomotopyEquiv.trans e, ?_⟩
  ext p
  change e.toFun (fstPreimageHomeo s p) = _
  rw [he]; rfl

variable {R}

theorem bool_prod_diff_ne_zero {Y : Type} [TopologicalSpace Y] {n : ℕ}
    {c : SingularHomology R Y n} (hc : c ≠ 0) :
    singularHomologyMap R (⟨fun y => (true, y), by fun_prop⟩ : C(Y, Bool × Y)) n c -
      singularHomologyMap R (⟨fun y => (false, y), by fun_prop⟩ : C(Y, Bool × Y)) n c ≠ 0 := by
  intro h0
  let U : Set (Bool × Y) := Prod.fst ⁻¹' {true}
  let V : Set (Bool × Y) := Prod.fst ⁻¹' {false}
  have hU : IsOpen U := (isOpen_discrete _).preimage continuous_fst
  have hV : IsOpen V := (isOpen_discrete _).preimage continuous_fst
  have hUV : U ∪ V = Set.univ := by
    ext ⟨b, y⟩
    cases b <;> simp [U, V]
  have hE : IsEmpty (U ∩ V : Set (Bool × Y)) := by
    refine ⟨fun p => ?_⟩
    have h1 : p.1.1 = true := p.2.1
    have h2 : p.1.1 = false := p.2.2
    rw [h1] at h2
    cases h2
  have : Subsingleton (SingularHomology R (U ∩ V : Set (Bool × Y)) n) :=
    subsingleton_homology_of_isEmpty R _ n
  let jt : C(Y, U) := ⟨fun y => ⟨(true, y), rfl⟩, by fun_prop⟩
  let jf : C(Y, V) := ⟨fun y => ⟨(false, y), rfl⟩, by fun_prop⟩
  have h1 : mayerVietorisOut R U V n
      (singularHomologyMap R jt n c, -singularHomologyMap R jf n c) = 0 := by
    rw [mayerVietorisOut_apply, map_neg, ← sub_eq_add_neg, ← h0]
    congr 1
    · have := congrArg (fun m => m.hom c) (singularHomologyMap_comp R (mvInclUToX U) jt n)
      exact this.symm
    · have := congrArg (fun m => m.hom c) (singularHomologyMap_comp R (mvInclVToX V) jf n)
      exact this.symm
  obtain ⟨w, hw⟩ := (mayerVietoris_exact_mid R hU hV hUV n _).1 h1
  have hw0 : w = 0 := Subsingleton.elim _ _
  rw [hw0, map_zero] at hw
  have h2 : singularHomologyMap R jt n c = 0 := (congrArg Prod.fst hw).symm
  let q : C(U, Y) := ⟨fun p => p.1.2, by fun_prop⟩
  have h3 : singularHomologyMap R q n (singularHomologyMap R jt n c) = c := by
    have := congrArg (fun m => m.hom c) (singularHomologyMap_comp R q jt n)
    refine Eq.trans this.symm ?_
    have h4 : q.comp jt = ContinuousMap.id Y := rfl
    rw [h4, singularHomologyMap_id]; rfl
  rw [h2, map_zero] at h3
  exact hc h3.symm

theorem subsingleton_bool_prod {Y : Type} [TopologicalSpace Y] {n : ℕ}
    [Subsingleton (SingularHomology R Y (n + 1))] :
    Subsingleton (SingularHomology R (Bool × Y) (n + 1)) := by
  let U : Set (Bool × Y) := Prod.fst ⁻¹' {true}
  let V : Set (Bool × Y) := Prod.fst ⁻¹' {false}
  have hU : IsOpen U := (isOpen_discrete _).preimage continuous_fst
  have hV : IsOpen V := (isOpen_discrete _).preimage continuous_fst
  have hUV : U ∪ V = Set.univ := by
    ext ⟨b, y⟩
    cases b <;> simp [U, V]
  have hE : IsEmpty (U ∩ V : Set (Bool × Y)) := by
    refine ⟨fun p => ?_⟩
    have h1 : p.1.1 = true := p.2.1
    have h2 : p.1.1 = false := p.2.2
    rw [h1] at h2
    cases h2
  have : Subsingleton (SingularHomology R (U ∩ V : Set (Bool × Y)) n) :=
    subsingleton_homology_of_isEmpty R _ n
  obtain ⟨eU, -⟩ := exists_snd_equiv_preimage (Y := Y) ({true} : Set Bool)
  obtain ⟨eV, -⟩ := exists_snd_equiv_preimage (Y := Y) ({false} : Set Bool)
  have hsU : Subsingleton (SingularHomology R U (n + 1)) :=
    (homotopyEquivSingularHomologyEquiv R eU (n + 1)).toEquiv.subsingleton
  have hsV : Subsingleton (SingularHomology R V (n + 1)) :=
    (homotopyEquivSingularHomologyEquiv R eV (n + 1)).toEquiv.subsingleton
  have key : ∀ x : SingularHomology R (Bool × Y) (n + 1), x = 0 := by
    intro x
    obtain ⟨p, hp⟩ := (mayerVietoris_exact_right R hU hV hUV n x).1 (Subsingleton.elim _ _)
    rw [← hp, Subsingleton.elim p 0, map_zero]
  exact ⟨fun x y => by rw [key x, key y]⟩

section
variable {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] {lo up : Set A}

/-- the overlap in the product -/
def overlapEquiv (e0 : ContinuousMap.HomotopyEquiv (lo ∩ up : Set A) Bool) :
    ContinuousMap.HomotopyEquiv
      ((Prod.fst ⁻¹' lo : Set (A × Y)) ∩ (Prod.fst ⁻¹' up : Set (A × Y)) : Set (A × Y))
      (Bool × Y) :=
  (fstPreimageHomeo (Y := Y) (lo ∩ up)).toHomotopyEquiv.trans
    (e0.prodCongr (ContinuousMap.HomotopyEquiv.refl Y))

theorem subsingleton_prod_of_cover (hlo : IsOpen lo) (hup : IsOpen up)
    (hlu : lo ∪ up = Set.univ) [ContractibleSpace lo] [ContractibleSpace up]
    (e0 : ContinuousMap.HomotopyEquiv (lo ∩ up : Set A) Bool) {n : ℕ}
    [Subsingleton (SingularHomology R Y (n + 1))] [Subsingleton (SingularHomology R Y (n + 2))] :
    Subsingleton (SingularHomology R (A × Y) (n + 2)) := by
  let U : Set (A × Y) := Prod.fst ⁻¹' lo
  let V : Set (A × Y) := Prod.fst ⁻¹' up
  have hU : IsOpen U := hlo.preimage continuous_fst
  have hV : IsOpen V := hup.preimage continuous_fst
  have hUV : U ∪ V = Set.univ := by
    change Prod.fst ⁻¹' (lo ∪ up) = _
    rw [hlu, Set.preimage_univ]
  obtain ⟨eU, -⟩ := exists_snd_equiv_preimage (Y := Y) lo
  obtain ⟨eV, -⟩ := exists_snd_equiv_preimage (Y := Y) up
  have hsU : Subsingleton (SingularHomology R U (n + 2)) :=
    (homotopyEquivSingularHomologyEquiv R eU (n + 2)).toEquiv.subsingleton
  have hsV : Subsingleton (SingularHomology R V (n + 2)) :=
    (homotopyEquivSingularHomologyEquiv R eV (n + 2)).toEquiv.subsingleton
  have hb : Subsingleton (SingularHomology R (Bool × Y) (n + 1)) := subsingleton_bool_prod
  have hW : Subsingleton (SingularHomology R (U ∩ V : Set (A × Y)) (n + 1)) :=
    (homotopyEquivSingularHomologyEquiv R (overlapEquiv (Y := Y) e0) (n + 1)).toEquiv.subsingleton
  have key : ∀ x : SingularHomology R (A × Y) (n + 2), x = 0 := by
    intro x
    obtain ⟨p, hp⟩ := (mayerVietoris_exact_right R hU hV hUV (n + 1) x).1 (Subsingleton.elim _ _)
    rw [← hp, Subsingleton.elim p 0, map_zero]
  exact ⟨fun x y => by rw [key x, key y]⟩

theorem nontrivial_prod_of_cover (hlo : IsOpen lo) (hup : IsOpen up)
    (hlu : lo ∪ up = Set.univ) [ContractibleSpace lo] [ContractibleSpace up]
    (e0 : ContinuousMap.HomotopyEquiv (lo ∩ up : Set A) Bool) {n : ℕ}
    [Nontrivial (SingularHomology R Y n)] :
    Nontrivial (SingularHomology R (A × Y) (n + 1)) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : SingularHomology R Y n)
  let U : Set (A × Y) := Prod.fst ⁻¹' lo
  let V : Set (A × Y) := Prod.fst ⁻¹' up
  have hU : IsOpen U := hlo.preimage continuous_fst
  have hV : IsOpen V := hup.preimage continuous_fst
  have hUV : U ∪ V = Set.univ := by
    change Prod.fst ⁻¹' (lo ∪ up) = _
    rw [hlu, Set.preimage_univ]
  obtain ⟨eU, heU⟩ := exists_snd_equiv_preimage (Y := Y) lo
  obtain ⟨eV, heV⟩ := exists_snd_equiv_preimage (Y := Y) up
  let E : ContinuousMap.HomotopyEquiv (U ∩ V : Set (A × Y)) (Bool × Y) := overlapEquiv (Y := Y) e0
  let it : C(Y, Bool × Y) := ⟨fun y => (true, y), by fun_prop⟩
  let iF : C(Y, Bool × Y) := ⟨fun y => (false, y), by fun_prop⟩
  let x' := singularHomologyMap R it n c - singularHomologyMap R iF n c
  have hx' : x' ≠ 0 := bool_prod_diff_ne_zero hc
  let x : SingularHomology R (U ∩ V : Set (A × Y)) n := singularHomologyMap R E.invFun n x'
  have hx : x ≠ 0 := by
    intro h
    apply hx'
    have h1 := (homotopyEquivSingularHomologyEquiv R E.symm n).injective
    apply h1
    rw [map_zero]
    exact h
  -- the images in the two pieces vanish
  have hinjU : Function.Injective (singularHomologyMap R eU.toFun n) :=
    (homotopyEquivSingularHomologyEquiv R eU n).injective
  have hinjV : Function.Injective (singularHomologyMap R eV.toFun n) :=
    (homotopyEquivSingularHomologyEquiv R eV n).injective
  have hUx : singularHomologyMap R (mvInclUVToU U V) n x = 0 := by
    apply hinjU
    rw [map_zero]
    have h1 : (eU.toFun.comp ((mvInclUVToU U V).comp E.invFun)).comp it = ContinuousMap.id Y := by
      rw [heU]; rfl
    have h2 : (eU.toFun.comp ((mvInclUVToU U V).comp E.invFun)).comp iF = ContinuousMap.id Y := by
      rw [heU]; rfl
    have h3 : singularHomologyMap R eU.toFun n (singularHomologyMap R (mvInclUVToU U V) n x) =
        singularHomologyMap R (eU.toFun.comp ((mvInclUVToU U V).comp E.invFun)) n x' := by
      rw [singularHomologyMap_comp, singularHomologyMap_comp]; rfl
    rw [h3]
    change singularHomologyMap R _ n (singularHomologyMap R it n c - singularHomologyMap R iF n c) = 0
    rw [map_sub, sub_eq_zero]
    have h4 := congrArg (fun m => m.hom c) (singularHomologyMap_comp R
      (eU.toFun.comp ((mvInclUVToU U V).comp E.invFun)) it n)
    have h5 := congrArg (fun m => m.hom c) (singularHomologyMap_comp R
      (eU.toFun.comp ((mvInclUVToU U V).comp E.invFun)) iF n)
    refine Eq.trans h4.symm (Eq.trans ?_ h5)
    rw [h1, h2]
  have hVx : singularHomologyMap R (mvInclUVToV U V) n x = 0 := by
    apply hinjV
    rw [map_zero]
    have h1 : (eV.toFun.comp ((mvInclUVToV U V).comp E.invFun)).comp it = ContinuousMap.id Y := by
      rw [heV]; rfl
    have h2 : (eV.toFun.comp ((mvInclUVToV U V).comp E.invFun)).comp iF = ContinuousMap.id Y := by
      rw [heV]; rfl
    have h3 : singularHomologyMap R eV.toFun n (singularHomologyMap R (mvInclUVToV U V) n x) =
        singularHomologyMap R (eV.toFun.comp ((mvInclUVToV U V).comp E.invFun)) n x' := by
      rw [singularHomologyMap_comp, singularHomologyMap_comp]; rfl
    rw [h3]
    change singularHomologyMap R _ n (singularHomologyMap R it n c - singularHomologyMap R iF n c) = 0
    rw [map_sub, sub_eq_zero]
    have h4 := congrArg (fun m => m.hom c) (singularHomologyMap_comp R
      (eV.toFun.comp ((mvInclUVToV U V).comp E.invFun)) it n)
    have h5 := congrArg (fun m => m.hom c) (singularHomologyMap_comp R
      (eV.toFun.comp ((mvInclUVToV U V).comp E.invFun)) iF n)
    refine Eq.trans h4.symm (Eq.trans ?_ h5)
    rw [h1, h2]
  have hIn : mayerVietorisIn R U V n x = 0 := by
    rw [mayerVietorisIn_apply, hUx, hVx, neg_zero]; rfl
  obtain ⟨ξ, hξ⟩ := (mayerVietoris_exact_left R hU hV hUV n x).1 hIn
  refine ⟨ξ, 0, ?_⟩
  rintro rfl
  rw [map_zero] at hξ
  exact hx hξ.symm

end

end CircleProduct

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace TopologyByExample

section Spheres

variable (R : Type) [CommRing R]

def circleOverlap : ContinuousMap.HomotopyEquiv
    (euclSphereLower 0 ∩ euclSphereUpper 0 : Set (EuclSphere 1)) Bool :=
  (euclSphereInterHomotopyEquiv 0).trans euclSphereZeroHomeomorphBool.toHomotopyEquiv

theorem nontrivial_circle_prod {Y : Type} [TopologicalSpace Y] {n : ℕ}
    [Nontrivial (SingularHomology R Y n)] :
    Nontrivial (SingularHomology R (EuclSphere 1 × Y) (n + 1)) := by
  have := euclSphereLower_contractible 0
  have := euclSphereUpper_contractible 0
  exact nontrivial_prod_of_cover (isOpen_euclSphereLower 0) (isOpen_euclSphereUpper 0)
    (euclSphereLower_union_upper 0) circleOverlap

theorem subsingleton_circle_prod {Y : Type} [TopologicalSpace Y] {n : ℕ}
    [Subsingleton (SingularHomology R Y (n + 1))] [Subsingleton (SingularHomology R Y (n + 2))] :
    Subsingleton (SingularHomology R (EuclSphere 1 × Y) (n + 2)) := by
  have := euclSphereLower_contractible 0
  have := euclSphereUpper_contractible 0
  exact subsingleton_prod_of_cover (isOpen_euclSphereLower 0) (isOpen_euclSphereUpper 0)
    (euclSphereLower_union_upper 0) circleOverlap

theorem nontrivial_euclSphere_top [Nontrivial R] (k : ℕ) :
    Nontrivial (SingularHomology R (EuclSphere (k + 1)) (k + 1)) := by
  induction k with
  | zero =>
    have h0 : Nontrivial (SingularHomology R Unit 0) :=
      (pathConnectedSingularHomologyZeroEquiv (X := Unit) R).toEquiv.nontrivial
    have h1 : Nontrivial (SingularHomology R (EuclSphere 1 × Unit) (0 + 1)) :=
      nontrivial_circle_prod R
    exact (homotopyEquivSingularHomologyEquiv R
      (Homeomorph.prodPUnit (EuclSphere 1)).toHomotopyEquiv 1).symm.toEquiv.nontrivial
  | succ k ih =>
    have := euclSphereLower_contractible (k + 1)
    have := euclSphereUpper_contractible (k + 1)
    have h1 := homotopyEquivSingularHomologyEquiv R (euclSphereInterHomotopyEquiv (k + 1)) (k + 1)
    have h2 := mayerVietorisIsoOfContractibleCover R (isOpen_euclSphereLower (k + 1))
      (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1)) (n := k + 1) (by omega)
    exact (h2.trans h1).toEquiv.nontrivial

abbrev CSphere : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

theorem exists_isometry_c2 :
    Nonempty (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  have h : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  exact ⟨((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin 2))).reindex (finCongr h)).repr⟩

theorem exists_cSphere_homeo : Nonempty (CSphere ≃ₜ EuclSphere 3) := by
  obtain ⟨e⟩ := exists_isometry_c2
  refine ⟨e.toHomeomorph.subtype (fun x => ?_)⟩
  simp [mem_sphere_zero_iff_norm]

theorem exists_circle_homeo : Nonempty (Circle ≃ₜ EuclSphere 1) := by
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨{ toFun := fun z => ⟨e (z : ℂ), by
              rw [mem_sphere_zero_iff_norm, e.norm_map]; exact Circle.norm_coe z⟩
            invFun := fun x => ⟨e.symm x.1, by
              have := mem_sphere_zero_iff_norm.1 x.2
              rw [Submonoid.unitSphere, ]
              simp [this]⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · intro z; ext; simp
  · intro x; ext; simp
  · exact Continuous.subtype_mk (e.continuous.comp (by fun_prop)) _
  · exact Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _

theorem cSphere_h3_nontrivial [Nontrivial R] : Nontrivial (SingularHomology R CSphere 3) := by
  obtain ⟨e⟩ := exists_cSphere_homeo
  have := nontrivial_euclSphere_top R 2
  exact (homotopyEquivSingularHomologyEquiv R e.toHomotopyEquiv 3).toEquiv.nontrivial

theorem cSphere_subsingleton {m : ℕ} (h0 : m ≠ 0) (h3 : m ≠ 3) :
    Subsingleton (SingularHomology R CSphere m) := by
  obtain ⟨e⟩ := exists_cSphere_homeo
  have := singularHomology_euclSphere_subsingleton R 3 (by omega) m h0 h3
  exact (homotopyEquivSingularHomologyEquiv R e.toHomotopyEquiv m).toEquiv.subsingleton

end Spheres

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace TopologyByExample

section Lens

abbrev lensRel : CSphere → CSphere → Prop :=
  fun x y => ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ y.val = ζ • x.val

abbrev Lens : Type := Quot lensRel

abbrev Mu3 : Type := rootsOfUnity 3 ℂ

theorem mu3_pow (g : Mu3) : ((g : ℂˣ) : ℂ) ^ 3 = 1 := by
  have h := g.2
  rw [mem_rootsOfUnity] at h
  have := congrArg (fun u : ℂˣ => (u : ℂ)) h
  simpa using this

theorem mu3_norm (g : Mu3) : ‖((g : ℂˣ) : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (mu3_pow g) (by norm_num)

instance mu3Action : MulAction Mu3 CSphere where
  smul g x := ⟨((g : ℂˣ) : ℂ) • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, mu3_norm, one_mul]
    exact mem_sphere_zero_iff_norm.1 x.2⟩
  one_smul x := Subtype.ext (by
    change (((1 : Mu3) : ℂˣ) : ℂ) • x.1 = x.1
    simp)
  mul_smul g h x := Subtype.ext (by
    change (((g * h : Mu3) : ℂˣ) : ℂ) • x.1 = ((g : ℂˣ) : ℂ) • (((h : ℂˣ) : ℂ) • x.1)
    rw [smul_smul]
    simp)

theorem mu3_smul_val (g : Mu3) (x : CSphere) : (g • x).1 = ((g : ℂˣ) : ℂ) • x.1 := rfl

instance : ContinuousConstSMul Mu3 CSphere where
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.const_smul ((g : ℂˣ) : ℂ)

theorem cSphere_ne_zero (x : CSphere) : x.1 ≠ 0 := by
  intro h
  have := mem_sphere_zero_iff_norm.1 x.2
  rw [h, norm_zero] at this
  exact zero_ne_one this

instance : IsCancelSMul Mu3 CSphere where
  right_cancel' g g' x h := by
    have h1 := congrArg Subtype.val h
    rw [mu3_smul_val, mu3_smul_val] at h1
    have h2 := smul_left_injective ℂ (cSphere_ne_zero x) h1
    exact Subtype.ext (Units.ext h2)

theorem lensRel_iff (x y : CSphere) : lensRel x y ↔ ∃ g : Mu3, y = g • x := by
  constructor
  · rintro ⟨ζ, hζ, h⟩
    have h0 : ζ ≠ 0 := by
      rintro rfl
      norm_num at hζ
    refine ⟨⟨Units.mk0 ζ h0, ?_⟩, Subtype.ext h⟩
    rw [mem_rootsOfUnity]
    ext
    simpa using hζ
  · rintro ⟨g, rfl⟩
    exact ⟨_, mu3_pow g, rfl⟩

theorem lensRel_equivalence : Equivalence lensRel where
  refl x := (lensRel_iff x x).2 ⟨1, (one_smul _ x).symm⟩
  symm {x y} h := by
    obtain ⟨g, rfl⟩ := (lensRel_iff x y).1 h
    exact (lensRel_iff _ _).2 ⟨g⁻¹, (inv_smul_smul g x).symm⟩
  trans {x y z} h h' := by
    obtain ⟨g, rfl⟩ := (lensRel_iff x y).1 h
    obtain ⟨g', rfl⟩ := (lensRel_iff _ z).1 h'
    exact (lensRel_iff _ _).2 ⟨g' * g, (mul_smul g' g x).symm⟩

theorem lens_mk_eq_iff (x y : CSphere) :
    Quot.mk lensRel x = Quot.mk lensRel y ↔ ∃ g : Mu3, y = g • x := by
  rw [← lensRel_iff]
  constructor
  · intro h
    exact (lensRel_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h)
  · exact fun h => Quot.sound h

theorem lens_isCoveringMap : IsCoveringMap (Quot.mk lensRel) := by
  have h : IsQuotientCoveringMap (Quot.mk lensRel) Mu3 := by
    refine Topology.IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul
      isQuotientMap_quot_mk ?_
    intro x y
    rw [lens_mk_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g⁻¹, inv_smul_smul g x⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g⁻¹, (inv_smul_smul g y).symm⟩
  exact h.isCoveringMap

/-- the projection as a continuous map -/
def lensProj : C(CSphere, Lens) := ⟨Quot.mk lensRel, continuous_quot_mk⟩

def mu3Map (g : Mu3) : C(CSphere, CSphere) := ⟨fun x => g • x, continuous_const_smul g⟩

theorem lensProj_mu3Map (g : Mu3) : lensProj.comp (mu3Map g) = lensProj := by
  ext x
  exact (lens_mk_eq_iff _ _).2 ⟨g⁻¹, (inv_smul_smul g x).symm⟩

instance simplex_contractible (n : ℕ) : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩

instance simplex_locPath (n : ℕ) : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ _).locallyPathConnectedSpace

theorem exists_lens_lift {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Lens)) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1)), CSphere), lensProj.comp F = σ := by
  obtain ⟨e, he⟩ := Quot.exists_rep (σ (stdSimplex.vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := lens_isCoveringMap.existsUnique_continuousMap_lifts σ
    (stdSimplex.vertex 0) e he
  exact ⟨F, ContinuousMap.ext fun t => congrFun hF t⟩

theorem lens_lift_unique {n : ℕ} (F F' : C(stdSimplex ℝ (Fin (n + 1)), CSphere))
    (h : lensProj.comp F = lensProj.comp F') : ∃ g : Mu3, F' = (mu3Map g).comp F := by
  have h0 := DFunLike.congr_fun h (stdSimplex.vertex 0)
  obtain ⟨g, hg⟩ := (lens_mk_eq_iff _ _).1 h0
  refine ⟨g, ?_⟩
  have hu := lens_isCoveringMap.existsUnique_continuousMap_lifts (lensProj.comp F')
    (stdSimplex.vertex 0) (F' (stdSimplex.vertex 0)) rfl
  refine hu.unique ⟨rfl, rfl⟩ ⟨hg.symm, ?_⟩
  funext t
  have h1 := DFunLike.congr_fun (lensProj_mu3Map g) (F t)
  exact h1.trans (DFunLike.congr_fun h t)

def lensLift {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Lens)) :
    C(stdSimplex ℝ (Fin (n + 1)), CSphere) := (exists_lens_lift σ).choose

theorem lensLift_spec {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Lens)) :
    lensProj.comp (lensLift σ) = σ := (exists_lens_lift σ).choose_spec

variable (R : Type) [CommRing R]

instance mu3Fintype : Fintype Mu3 := Fintype.ofFinite _

def transfer (n : ℕ) : ConcreteChain R Lens n →ₗ[R] ConcreteChain R CSphere n :=
  Finsupp.lsum R (fun σ => ∑ g : Mu3, Finsupp.lsingle ((mu3Map g).comp (lensLift σ)))

theorem transfer_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Lens)) (r : R) :
    transfer R n (Finsupp.single σ r) =
      ∑ g : Mu3, Finsupp.single ((mu3Map g).comp (lensLift σ)) r := by
  simp [transfer]

theorem sum_lifts {n : ℕ} (F F' : C(stdSimplex ℝ (Fin (n + 1)), CSphere))
    (h : lensProj.comp F = lensProj.comp F') (r : R) :
    ∑ g : Mu3, Finsupp.single ((mu3Map g).comp F') r =
      ∑ g : Mu3, Finsupp.single ((mu3Map g).comp F) r := by
  obtain ⟨g0, rfl⟩ := lens_lift_unique F F' h
  refine Fintype.sum_equiv (Equiv.mulRight g0) _ _ (fun g => ?_)
  congr 1
  ext t : 1
  change g • (g0 • F t) = (g * g0) • F t
  rw [mul_smul]

theorem transfer_boundary (n : ℕ) (z : ConcreteChain R Lens (n + 1)) :
    concreteBoundary R CSphere n (transfer R (n + 1) z) =
      transfer R n (concreteBoundary R Lens n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [transfer_single, map_sum, concreteBoundary_single, map_sum]
    simp only [concreteBoundary_single, map_smul, transfer_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    have h : lensProj.comp (lensLift (σ.comp (stdFaceMap i))) =
        lensProj.comp ((lensLift σ).comp (stdFaceMap i)) := by
      rw [lensLift_spec, ← ContinuousMap.comp_assoc, lensLift_spec]
    exact sum_lifts R _ _ h r

theorem proj_transfer (n : ℕ) (z : ConcreteChain R Lens n) :
    concreteMapChain R lensProj n (transfer R n z) = (3 : R) • z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | single σ r =>
    rw [transfer_single, map_sum]
    simp only [concreteMapChain_single]
    have h : ∀ g : Mu3, lensProj.comp ((mu3Map g).comp (lensLift σ)) = σ := by
      intro g
      rw [← ContinuousMap.comp_assoc, lensProj_mu3Map, lensLift_spec]
    simp only [h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
    rw [← Nat.cast_smul_eq_nsmul R]
    norm_num

theorem transfer_proj (n : ℕ) (z : ConcreteChain R CSphere n) :
    transfer R n (concreteMapChain R lensProj n z) = ∑ g : Mu3, concreteMapChain R (mu3Map g) n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
  | single F r =>
    rw [concreteMapChain_single, transfer_single]
    simp only [concreteMapChain_single]
    exact sum_lifts R _ _ (lensLift_spec _).symm r

end Lens

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace TopologyByExample

section LensHomology

theorem mu3Map_homotopic_id (g : Mu3) : (mu3Map g).Homotopic (ContinuousMap.id CSphere) := by
  let ζ : ℂ := ((g : ℂˣ) : ℂ)
  have hζ : ‖ζ‖ = 1 := mu3_norm g
  have hexp : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hζ, Complex.ofReal_one, one_mul] at this
  let H : unitInterval × CSphere → CSphere := fun p =>
    ⟨Complex.exp ((((1 - (p.1 : ℝ)) * Complex.arg ζ : ℝ) : ℂ) * Complex.I) • p.2.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mem_sphere_zero_iff_norm.1 p.2.2⟩
  have hH : Continuous H := by
    have h1 : Continuous (fun p : unitInterval × CSphere =>
        Complex.exp ((((1 - (p.1 : ℝ)) * Complex.arg ζ : ℝ) : ℂ) * Complex.I)) := by fun_prop
    have h2 : Continuous (fun p : unitInterval × CSphere => p.2.1) := by fun_prop
    exact Continuous.subtype_mk (h1.smul h2) _
  refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change Complex.exp ((((1 - ((0 : unitInterval) : ℝ)) * Complex.arg ζ : ℝ) : ℂ) * Complex.I) • x.1 =
      ζ • x.1
    rw [Set.Icc.coe_zero, sub_zero, one_mul, hexp]
  · intro x
    apply Subtype.ext
    change Complex.exp ((((1 - ((1 : unitInterval) : ℝ)) * Complex.arg ζ : ℝ) : ℂ) * Complex.I) • x.1 =
      x.1
    rw [Set.Icc.coe_one, sub_self, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]

variable (R : Type) [CommRing R]

theorem lens_subsingleton (h3 : IsUnit (3 : R)) {m : ℕ} (hm : m + 1 ≠ 3) :
    Subsingleton (SingularHomology R Lens (m + 1)) := by
  obtain ⟨c, hc⟩ := h3.exists_left_inv
  refine subsingleton_of_boundary (fun z hz => ?_)
  have : Subsingleton (SingularHomology R CSphere (m + 1)) :=
    cSphere_subsingleton R (Nat.succ_ne_zero m) hm
  have h1 : concreteBoundary R CSphere m (transfer R (m + 1) z) = 0 := by
    rw [transfer_boundary, hz, map_zero]
  obtain ⟨w, hw⟩ := exists_boundary_of_subsingleton _ h1
  refine ⟨c • concreteMapChain R lensProj (m + 2) w, ?_⟩
  have h2 := LinearMap.congr_fun (concreteBoundary_comp_mapChain R lensProj (m + 1)) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
  rw [map_smul, h2, hw, proj_transfer, smul_smul, hc, one_smul]

theorem lens_h3_nontrivial [Nontrivial R] (h3 : IsUnit (3 : R)) :
    Nontrivial (SingularHomology R Lens 3) := by
  obtain ⟨c, hc⟩ := h3.exists_left_inv
  by_contra hcon
  have hL : Subsingleton (SingularHomology R Lens 3) := not_nontrivial_iff_subsingleton.1 hcon
  have hS : Subsingleton (SingularHomology R CSphere 3) := by
    refine subsingleton_of_boundary (n := 2) (fun z hz => ?_)
    have h1 : concreteBoundary R Lens 2 (concreteMapChain R lensProj 3 z) = 0 := by
      have h2 := LinearMap.congr_fun (concreteBoundary_comp_mapChain R lensProj 2) z
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
      rw [h2, hz, map_zero]
    obtain ⟨w, hw⟩ := exists_boundary_of_subsingleton (n := 2) _ h1
    have h3' : ∀ g : Mu3, ∃ v : ConcreteChain R CSphere 4,
        concreteBoundary R CSphere 3 v = concreteMapChain R (mu3Map g) 3 z - z :=
      fun g => exists_boundary_sub_of_homotopic_id (n := 2) (mu3Map_homotopic_id g) z hz
    choose v hv using h3'
    have h4 : concreteBoundary R CSphere 3 (transfer R 4 w) =
        ∑ g : Mu3, concreteMapChain R (mu3Map g) 3 z := by
      rw [transfer_boundary, hw, transfer_proj]
    refine ⟨c • (transfer R 4 w - ∑ g : Mu3, v g), ?_⟩
    rw [map_smul, map_sub, h4, map_sum]
    simp only [hv]
    rw [Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity, ← Nat.cast_smul_eq_nsmul R, smul_smul]
    norm_num [hc]
  have := cSphere_h3_nontrivial R
  exact not_nontrivial_iff_subsingleton.2 hS this

theorem circleLens_h2 (h3 : IsUnit (3 : R)) :
    Subsingleton (SingularHomology R (Circle × Lens) 2) := by
  obtain ⟨e⟩ := exists_circle_homeo
  have h1 : Subsingleton (SingularHomology R Lens (0 + 1)) := lens_subsingleton R h3 (by norm_num)
  have h2 : Subsingleton (SingularHomology R Lens (0 + 2)) :=
    lens_subsingleton R h3 (m := 1) (by norm_num)
  have h4 : Subsingleton (SingularHomology R (EuclSphere 1 × Lens) (0 + 2)) :=
    subsingleton_circle_prod R
  exact (homotopyEquivSingularHomologyEquiv R
    (e.prodCongr (Homeomorph.refl Lens)).toHomotopyEquiv 2).toEquiv.subsingleton

theorem circleLens_h4 [Nontrivial R] (h3 : IsUnit (3 : R)) :
    Nontrivial (SingularHomology R (Circle × Lens) 4) := by
  obtain ⟨e⟩ := exists_circle_homeo
  have h1 : Nontrivial (SingularHomology R Lens 3) := lens_h3_nontrivial R h3
  have h4 : Nontrivial (SingularHomology R (EuclSphere 1 × Lens) (3 + 1)) :=
    nontrivial_circle_prod R
  exact (homotopyEquivSingularHomologyEquiv R
    (e.prodCongr (Homeomorph.refl Lens)).toHomotopyEquiv 4).toEquiv.nontrivial

end LensHomology

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace TopologyByExample

open OMA.S_mo_463026

section Cochains

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-- evaluation of a cochain on chains -/
def evalC {k : ℕ} (c : Cochain X R k) : ConcreteChain R X k →ₗ[R] R :=
  Finsupp.lsum R (fun s => LinearMap.toSpanSingleton R R (c s))

theorem evalC_single {k : ℕ} (c : Cochain X R k) (s : C(stdSimplex ℝ (Fin (k + 1)), X)) (r : R) :
    evalC c (Finsupp.single s r) = r * c s := by
  simp [evalC]

theorem evalC_boundary {k : ℕ} (c : Cochain X R k) (z : ConcreteChain R X (k + 1)) :
    evalC c (concreteBoundary R X k z) = evalC (delta c) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s r =>
    rw [concreteBoundary_single, map_sum, evalC_single, delta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, evalC_single, smul_eq_mul]
    change (-1 : R) ^ i.val * (r * c (s ∘ stdSimplex.map i.succAbove)) = _
    ring

theorem evalC_congr {k : ℕ} {c c' : Cochain X R k}
    (h : ∀ s : Simplex X k, Continuous s → c s = c' s) (z : ConcreteChain R X k) :
    evalC c z = evalC c' z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s r => rw [evalC_single, evalC_single, h s s.continuous]

theorem evalC_zero {k : ℕ} (z : ConcreteChain R X k) :
    evalC (0 : Cochain X R k) z = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single s r => rw [evalC_single]; simp

open Classical in
/-- the cochain of a linear functional on chains -/
def ofFun {k : ℕ} (φ : ConcreteChain R X k →ₗ[R] R) : Cochain X R k :=
  fun s => if h : Continuous s then φ (Finsupp.single ⟨s, h⟩ 1) else 0

theorem evalC_ofFun {k : ℕ} (φ : ConcreteChain R X k →ₗ[R] R) (z : ConcreteChain R X k) :
    evalC (ofFun φ) z = φ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s r =>
    rw [evalC_single, ofFun, dif_pos s.continuous]
    have : Finsupp.single s r = r • Finsupp.single s (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
    rfl

theorem delta_eq_evalC {k : ℕ} (c : Cochain X R k) (s : Simplex X (k + 1)) (hs : Continuous s) :
    delta c s = evalC c (concreteBoundary R X k (Finsupp.single ⟨s, hs⟩ 1)) := by
  rw [evalC_boundary, evalC_single, one_mul]; rfl

/-- every 2-cocycle is a coboundary when `H_2 = 0` and `R` is a field -/
theorem exists_primitive {F : Type} [Field F] [Subsingleton (SingularHomology F X 2)]
    (u : Cochain X F 2) (hu : Cocycle u) :
    ∃ w : Cochain X F 1, ∀ s : Simplex X 2, Continuous s → u s = delta w s := by
  have hker : evalC u ∈ (LinearMap.ker (concreteBoundary F X 1)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    obtain ⟨w, hw⟩ := exists_boundary_of_subsingleton (n := 1) z hz
    rw [← hw, evalC_boundary, evalC_congr (c' := 0) (fun s hs => hu s hs), evalC_zero]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨W, hW⟩ := hker
  refine ⟨ofFun W, fun s hs => ?_⟩
  rw [delta_eq_evalC _ s hs, evalC_ofFun]
  have h1 := LinearMap.congr_fun hW (Finsupp.single ⟨s, hs⟩ 1)
  rw [LinearMap.dualMap_apply] at h1
  rw [h1, evalC_single, one_mul]
  rfl

theorem exists_top_class {F : Type} [Field F] [hN : Nontrivial (SingularHomology F X 4)] :
    ∃ a : Cochain X F 4, Cocycle a ∧ ¬ ExactTop a := by
  have h1 : ∃ z : ConcreteChain F X 4, concreteBoundary F X 3 z = 0 ∧
      z ∉ LinearMap.range (concreteBoundary F X 4) := by
    by_contra hcon
    push Not at hcon
    have := subsingleton_of_boundary (n := 3) (R := F) (X := X) (fun z hz => hcon z hz)
    exact not_nontrivial_iff_subsingleton.2 this hN
  obtain ⟨z, hz, hzr⟩ := h1
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzr inferInstance
  refine ⟨ofFun φ, ?_, ?_⟩
  · intro s hs
    rw [delta_eq_evalC _ s hs, evalC_ofFun]
    have : φ (concreteBoundary F X 4 (Finsupp.single ⟨s, hs⟩ 1)) ∈
        (LinearMap.range (concreteBoundary F X 4)).map φ :=
      Submodule.mem_map_of_mem ⟨_, rfl⟩
    rw [hφ0] at this
    exact (Submodule.mem_bot F).1 this
  · rintro ⟨b, hb⟩
    apply hφ
    rw [← evalC_ofFun φ z, evalC_congr hb, ← evalC_boundary, hz, map_zero]

omit [TopologicalSpace X] in
theorem comp_map_map {l m n : ℕ} (s : stdSimplex ℝ (Fin n) → X) (f : Fin m → Fin n)
    (g : Fin l → Fin m) (h : Fin l → Fin n) (hfg : ∀ i, f (g i) = h i) :
    (s ∘ stdSimplex.map f) ∘ stdSimplex.map g = s ∘ stdSimplex.map h := by
  funext x
  have : f ∘ g = h := funext hfg
  rw [← this]
  exact congrArg s (stdSimplex.map_comp_apply g f x)

theorem cup_of_primitive (u v : Cochain X R 2) (w : Cochain X R 1)
    (hw : ∀ s : Simplex X 2, Continuous s → u s = delta w s) (hv : Cocycle v) :
    CupVanishes u v := by
  refine ⟨fun s => w (s ∘ stdSimplex.map (![0, 1] : Fin 2 → Fin 4)) *
    v (s ∘ stdSimplex.map (![1, 2, 3] : Fin 3 → Fin 4)), fun s hs => ?_⟩
  have hc : ∀ {m : ℕ} (f : Fin m → Fin 5), Continuous (s ∘ stdSimplex.map f) := fun f =>
    hs.comp (stdSimplex.continuous_map f)
  have hu := hw _ (hc (![0, 1, 2] : Fin 3 → Fin 5))
  have hv' := hv _ (hc (![1, 2, 3, 4] : Fin 4 → Fin 5))
  have e1 : (s ∘ stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 5))) =
      s ∘ stdSimplex.map (![0, 1, 2] : Fin 3 → Fin 5) := by
    congr 2; funext i; fin_cases i <;> rfl
  have e2 : (s ∘ stdSimplex.map (fun i : Fin 3 => (⟨2 + i.val, by omega⟩ : Fin 5))) =
      s ∘ stdSimplex.map (![2, 3, 4] : Fin 3 → Fin 5) := by
    congr 2; funext i; fin_cases i <;> rfl
  have hu2 : u (s ∘ stdSimplex.map (![0, 1, 2] : Fin 3 → Fin 5)) =
      w (s ∘ stdSimplex.map (![1, 2] : Fin 2 → Fin 5)) -
      w (s ∘ stdSimplex.map (![0, 2] : Fin 2 → Fin 5)) +
      w (s ∘ stdSimplex.map (![0, 1] : Fin 2 → Fin 5)) := by
    rw [hu, delta, Fin.sum_univ_three,
      comp_map_map s ![0, 1, 2] (Fin.succAbove 0) ![1, 2] (by decide),
      comp_map_map s ![0, 1, 2] (Fin.succAbove 1) ![0, 2] (by decide),
      comp_map_map s ![0, 1, 2] (Fin.succAbove 2) ![0, 1] (by decide)]
    simp
    ring
  have hv2 : v (s ∘ stdSimplex.map (![2, 3, 4] : Fin 3 → Fin 5)) -
      v (s ∘ stdSimplex.map (![1, 3, 4] : Fin 3 → Fin 5)) +
      v (s ∘ stdSimplex.map (![1, 2, 4] : Fin 3 → Fin 5)) -
      v (s ∘ stdSimplex.map (![1, 2, 3] : Fin 3 → Fin 5)) = 0 := by
    rw [← hv', delta, Fin.sum_univ_four,
      comp_map_map s ![1, 2, 3, 4] (Fin.succAbove 0) ![2, 3, 4] (by decide),
      comp_map_map s ![1, 2, 3, 4] (Fin.succAbove 1) ![1, 3, 4] (by decide),
      comp_map_map s ![1, 2, 3, 4] (Fin.succAbove 2) ![1, 2, 4] (by decide),
      comp_map_map s ![1, 2, 3, 4] (Fin.succAbove 3) ![1, 2, 3] (by decide)]
    simp
    ring
  beta_reduce
  rw [e1, e2, hu2, delta, Fin.sum_univ_five]
  beta_reduce
  rw [comp_map_map s (Fin.succAbove 0) ![0, 1] ![1, 2] (by decide),
    comp_map_map s (Fin.succAbove 1) ![0, 1] ![0, 2] (by decide),
    comp_map_map s (Fin.succAbove 2) ![0, 1] ![0, 1] (by decide),
    comp_map_map s (Fin.succAbove 3) ![0, 1] ![0, 1] (by decide),
    comp_map_map s (Fin.succAbove 4) ![0, 1] ![0, 1] (by decide),
    comp_map_map s (Fin.succAbove 0) ![1, 2, 3] ![2, 3, 4] (by decide),
    comp_map_map s (Fin.succAbove 1) ![1, 2, 3] ![2, 3, 4] (by decide),
    comp_map_map s (Fin.succAbove 2) ![1, 2, 3] ![1, 3, 4] (by decide),
    comp_map_map s (Fin.succAbove 3) ![1, 2, 3] ![1, 2, 4] (by decide),
    comp_map_map s (Fin.succAbove 4) ![1, 2, 3] ![1, 2, 3] (by decide)]
  simp
  linear_combination (w (s ∘ stdSimplex.map (![0, 1] : Fin 2 → Fin 5))) * hv2

end Cochains

end TopologyByExample

end

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace TopologyByExample

open OMA.S_mo_463026

theorem h3_final (X : Type) [TopologicalSpace X]
    (h : Nonempty (ContinuousMap.HomotopyEquiv X (Circle × Lens))) :
    TopologicalSpin X ∧ SignatureZero X := by
  obtain ⟨e⟩ := h
  have hR : IsUnit (3 : ℝ) := isUnit_iff_ne_zero.2 (by norm_num)
  have hZ : IsUnit (3 : ZMod 2) := isUnit_iff_ne_zero.2 (by decide)
  have hr2 : Subsingleton (SingularHomology ℝ X 2) := by
    have := circleLens_h2 ℝ hR
    exact (homotopyEquivSingularHomologyEquiv ℝ e 2).toEquiv.subsingleton
  have hz2 : Subsingleton (SingularHomology (ZMod 2) X 2) := by
    have := circleLens_h2 (ZMod 2) hZ
    exact (homotopyEquivSingularHomologyEquiv (ZMod 2) e 2).toEquiv.subsingleton
  have hr4 : Nontrivial (SingularHomology ℝ X 4) := by
    have := circleLens_h4 ℝ hR
    exact (homotopyEquivSingularHomologyEquiv ℝ e 4).toEquiv.nontrivial
  refine ⟨⟨exists_top_class, fun u hu => ?_⟩, {u | Cocycle u}, fun u => ⟨fun hu => ⟨hu, ?_⟩, fun hu => hu.1⟩⟩
  · obtain ⟨w, hw⟩ := exists_primitive u hu
    exact cup_of_primitive u u w hw hu
  · intro v hv
    obtain ⟨w, hw⟩ := exists_primitive u hu
    exact cup_of_primitive u v w hw hv

end TopologyByExample

end

theorem OMA.solution : OMA.R_mo_463026_R1.H3 := by
  intro X _ h
  exact TopologyByExample.h3_final X h
