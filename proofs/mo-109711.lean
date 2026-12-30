import OMAStatements.S_mo_109711

/-!
# 一个有理同调平凡且不可缩的单连通 H-流形

用圆周的三次映射构造无限映射望远镜，给第一个圆周加锥，记所得空间为 T。
把 T 加厚为 ℝ × ℂ × ℂ 的开子集 U，再取开悬挂 M。
下面分别证明以下事实。

* 在去掉锥顶的望远镜中，每个紧集都能推入有限层。圆周三次映射在一维
  有理同调上可逆，在模 3 同调上为零。两次应用 Mayer–Vietoris 得到 M 的
  正次有理同调消失且三维模 3 同调非零。
* 悬挂上的乘法可由交集上的环路族的交换同伦给出。用两个方向的同伦等化子
  记录 T × T 上的环路族。反对称性对应网格的转置，三次拼接对应两方向的
  差分算子。沿反对角线消去障碍，得到交换子的零同伦。
* 交替使用两个复坐标存储圆周方向，给出 U 与 T 之间的显式同伦等价。
  悬挂用两个可缩开集覆盖，由交集道路连通推出单连通。

下方标明出处的辅助引理改编自 David R. MacIver 等的 Topology by Example
https://github.com/DRMacIver/topology-by-example （Apache License 2.0）。
-/


/-
下文的奇异链、重心细分和 Mayer–Vietoris 正合列改编自 Topology by Example
https://github.com/DRMacIver/topology-by-example/tree/f5e71b49762054d3de966afda410cd434c82475e/lean/TopologyByExample/Theorems
使用了 SingularHomologyBase、SingularHomologyHurewicz、SingularHomologySubdivision、
SingularHomologyMayerVietoris。
本文件删去了无关结论，合并命名空间，调整到项目使用的 stdSimplex 版本。
Copyright (c) 2026 David R. MacIver. All rights reserved.
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under the Apache License, Version 2.0.
-/

/-!
# Basic singular homology helpers and concrete chain complex

Shared singular homology functoriality, homotopy invariance, and concrete `Finsupp` chain complex.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

namespace TopologyByExample

universe u v

abbrev SingularHomology (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)


/-! ### Basic singular homology helpers and homotopy invariance -/

section BasicHelpers

/-- The singular chain complex of `X` with coefficients in `R : Type`, living in
`ChainComplex (ModuleCat.{u} R) ℕ`. -/
abbrev singularChainComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)

/-- The morphism on singular homology induced by a continuous map `f : C(X, Y)`. -/
def singularHomologyMap (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    SingularHomology R X n ⟶ SingularHomology R Y n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)

/-- Functoriality on identity: the identity map induces the identity on singular homology. -/
@[simp]
theorem singularHomologyMap_id (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    singularHomologyMap R (ContinuousMap.id X) n = 𝟙 (SingularHomology R X n) :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_id (TopCat.of X)

/-- Functoriality on composition of continuous maps. -/
theorem singularHomologyMap_comp (R : Type) [CommRing R] {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    singularHomologyMap R (g.comp f) n =
      singularHomologyMap R f n ≫ singularHomologyMap R g n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

/-- Homotopic continuous maps induce equal morphisms on `SingularHomology`. -/
theorem singularHomologyMap_congr_homotopic (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (n : ℕ) :
    singularHomologyMap R f n = singularHomologyMap R g n := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of R (ULift.{u} R)) n

/-- A homotopy equivalence induces a linear equivalence on singular homology in every degree. -/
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

/-- A totally disconnected space has trivial singular homology in every positive degree. -/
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

/-- A contractible space has trivial singular homology in every positive degree. -/
theorem contractible_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (SingularHomology R X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (PUnit.{u + 1})
  have : Subsingleton (SingularHomology R (PUnit.{u + 1}) n) :=
    totallyDisconnected_singularHomology_subsingleton R hn
  exact (homotopyEquivSingularHomologyEquiv R e n).toEquiv.subsingleton

theorem isEmpty_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    Subsingleton (SingularHomology R X n) := by
  have hdim : (TopCat.toSSet.obj (TopCat.of X)).HasDimensionLT 0 := by
    rw [← SSet.notNonempty_iff_hasDimensionLT_zero]
    rintro ⟨x⟩
    exact IsEmpty.false ((TopCat.toSSetObjEquiv (TopCat.of X) _ x) (stdSimplex.vertex 0))
  have h0 : IsZero (singularChainComplex R X) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply HomologicalComplex.hom_ext
    intro j
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of X))
      (R := ModuleCat.of R (ULift.{u} R))
    intro z
    exfalso
    exact IsEmpty.false ((TopCat.toSSetObjEquiv (TopCat.of X) _ z) (stdSimplex.vertex 0))
  have hH : IsZero (SingularHomology R X n) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ n).map_isZero h0
  exact ⟨fun a b ↦ by
    have hid := hH.eq_of_src (𝟙 (SingularHomology R X n)) 0
    have ha : a = 0 := by simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f a) hid
    have hb : b = 0 := by simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f b) hid
    rw [ha, hb]⟩

/-- The canonical augmentation map `H_0(X; R) →ₗ[R] R`. -/
def singularHomologyZeroAug (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    SingularHomology R X 0 →ₗ[R] R :=
  ULift.moduleEquiv.toLinearMap.comp
    (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of R (ULift.{u} R))).hom

/-- The zeroth singular homology of a path-connected space is linearly equivalent to `R`. -/
def pathConnectedSingularHomologyZeroEquiv (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] :
    SingularHomology R X 0 ≃ₗ[R] R :=
  (asIso (TopCat.singularHomology₀ε (TopCat.of X)
    (ModuleCat.of R (ULift.{u} R)))).toLinearEquiv.trans ULift.moduleEquiv

/-- `pathConnectedSingularHomologyZeroEquiv` agrees with `singularHomologyZeroAug`. -/
@[simp]
theorem pathConnectedSingularHomologyZeroEquiv_apply (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x : SingularHomology R X 0) :
    pathConnectedSingularHomologyZeroEquiv R x = singularHomologyZeroAug R X x :=
  rfl

end BasicHelpers

/-! ### Concrete `Finsupp` singular chain complex -/

section ConcreteChainComplex

/-- The `i`-th face map `Δ^n → Δ^(n+1)` on standard topological simplices. -/
def stdFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- The concrete module of singular `n`-chains on `X` with coefficients in `R`, represented as
finitely supported functions from continuous `n`-simplices to `R`. -/
abbrev ConcreteChain (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  C(stdSimplex ℝ (Fin (n + 1)), X) →₀ R

/-- The boundary linear map `C_{n+1}(X; R) →ₗ[R] C_n(X; R)` on concrete singular chains. -/
def concreteBoundary (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X (n + 1) →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) (1 : R))

/-- Action of `concreteBoundary` on a single generator `Finsupp.single s r`. -/
@[simp]
theorem concreteBoundary_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 2)), X)) (r : R) :
    concreteBoundary R X n (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) r := by
  simp only [concreteBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Pushforward of concrete singular chains along a continuous map `f : C(X, Y)`. -/
def concreteMapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R Y n :=
  Finsupp.lmapDomain R R (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) ↦ f.comp s)

/-- Action of `concreteMapChain` on a single generator `Finsupp.single s r`. -/
@[simp]
theorem concreteMapChain_single (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    concreteMapChain R f n (Finsupp.single s r) = Finsupp.single (f.comp s) r :=
  Finsupp.mapDomain_single

/-- Pushforward of concrete singular chains along the identity map is the identity. -/
theorem concreteMapChain_id (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    concreteMapChain R (ContinuousMap.id X) n = LinearMap.id := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp

/-- Functoriality of `concreteMapChain` on composition of continuous maps. -/
theorem concreteMapChain_comp (R : Type) [CommRing R] {X : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    concreteMapChain R (g.comp f) n =
      (concreteMapChain R g n).comp (concreteMapChain R f n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp [ContinuousMap.comp_assoc]

/-- `concreteMapChain` commutes with the concrete singular boundary operator. -/
theorem concreteBoundary_comp_mapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteBoundary R Y n).comp (concreteMapChain R f (n + 1)) =
      (concreteMapChain R f n).comp (concreteBoundary R X n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, concreteMapChain_single,
    concreteBoundary_single, map_sum, map_smul, ContinuousMap.comp_assoc]

-- Pair the two orders of deleting the same vertices. The remaining face is unchanged,
-- while the sum of the deletion indices changes by one.
/-- Alternating sum of double face compositions vanishes. -/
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

/-- The simplicial identity `∂_n ∘ ∂_{n+1} = 0` on concrete singular chains. -/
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

/-- The concrete `Finsupp`-based singular chain complex of `X` with coefficients in `R`. -/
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

/-- The differential `d (n + 1) n` of `concreteSingularChainComplex` is `concreteBoundary`. -/
theorem concreteSingularChainComplex_d_succ (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (j : ℕ) :
    (concreteSingularChainComplex R X).d (j + 1) j =
      ModuleCat.ofHom (concreteBoundary R X j) := by
  simp [concreteSingularChainComplex]

/-- The morphism of concrete singular chain complexes induced by a continuous map `f : C(X, Y)`. -/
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

/-- Cofan exhibiting `J →₀ R` as the coproduct of copies of `ULift R` indexed by `J`. -/
abbrev finsuppCofan (R : Type) [CommRing R] (J : Type u) :
    Cofan (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) :=
  Cofan.mk (ModuleCat.of R (J →₀ R)) fun i ↦
    ModuleCat.ofHom ((Finsupp.lsingle i).comp ULift.moduleEquiv.toLinearMap)

/-- The cofan `finsuppCofan R J` is a colimit cofan. -/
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

/-- Degreewise isomorphism between the Mathlib coproduct of `ULift R` indexed by `J` and
`J →₀ R` in `ModuleCat.{u} R`. -/
def sigmaULiftIsoFinsupp (R : Type) [CommRing R] (J : Type u) :
    (∐ fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) ≅ ModuleCat.of R (J →₀ R) :=
  IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) (isColimitFinsuppCofan R J)

/-- Evaluation of `sigmaULiftIsoFinsupp.hom` on a coproduct summand generator. -/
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

/-- Evaluation of `sigmaULiftIsoFinsupp.inv` on a `Finsupp.single` generator. -/
@[simp]
theorem sigmaULiftIsoFinsupp_inv_single (R : Type) [CommRing R] (J : Type u) (i : J) (r : R) :
    (sigmaULiftIsoFinsupp R J).inv (Finsupp.single i r) =
      Sigma.ι (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) i (ULift.up r) := by
  have h := congrArg (sigmaULiftIsoFinsupp R J).inv (sigmaULiftIsoFinsupp_hom_apply R J i r)
  simpa using h.symm

/-- Canonical isomorphism between Mathlib's `singularChainComplex R X` and
`concreteSingularChainComplex R X`. -/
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

/-- Action of `singularChainComplexIsoConcrete` on a single simplex generator. -/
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

/-- Naturality of `singularChainComplexIsoConcrete` with respect to continuous maps. -/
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

/-- Linear equivalence between `SingularHomology R X n` and the `n`-th homology of
`concreteSingularChainComplex R X`. -/
def singularHomologyIsoConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) :
    SingularHomology R X n ≅ (concreteSingularChainComplex R X).homology n :=
  HomologicalComplex.homologyMapIso (singularChainComplexIsoConcrete R X) n

end ConcreteChainComplex

/-- Weights of a standard face map on the standard simplex. -/
theorem weights_stdFaceMap_apply {n : ℕ} (k : Fin (n + 2))
    (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 2)) :
    (stdFaceMap k t) j =
      ∑ i : Fin (n + 1), if k.succAbove i = j then t i else 0 := by
  change (stdSimplex.map k.succAbove t) j = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- Each barycentric weight coordinate on the standard simplex is continuous. -/
theorem continuous_stdSimplex_weights_apply {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun u : stdSimplex ℝ (Fin (n + 1)) ↦ u i) :=
  (continuous_apply i).comp continuous_subtype_val

/-- Convert a path `γ : Path x y` into a singular `1`-simplex `Δ¹ → X`. -/
def pathToSimplex {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    C(stdSimplex ℝ (Fin 2), X) :=
  γ.toContinuousMap.comp ⟨_, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The constant singular `n`-simplex at a point `x : X`. -/
def constSimplex {X : Type u} [TopologicalSpace X] (n : ℕ) (x : X) :
    C(stdSimplex ℝ (Fin (n + 1)), X) :=
  ContinuousMap.const _ x

end TopologyByExample
end
/-!
# Barycentric subdivision and small singular chains

Barycentric subdivision, chain homotopy, and the `{U, V}`-small chains quasi-isomorphism.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

namespace TopologyByExample

universe u v

/-! ### Barycentric subdivision and the small-chains theorem -/

section BarycentricSubdivision

/-- The underlying function of an affine `n`-simplex in `Δ^m` determined by vertices `w`. -/
def affineSimplexFun {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (t : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun j ↦ ∑ i, t i * w i j, fun j ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (stdSimplex.zero_le t i) (stdSimplex.zero_le (w i) j), by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
      exact stdSimplex.sum_eq_one t⟩

/-- The affine `n`-simplex `Δ^n → Δ^m` sending vertex `i` to `w i`. -/
def affineSimplex {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (m + 1))) where
  toFun := affineSimplexFun w
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
      (continuous_stdSimplex_weights_apply i).mul continuous_const

/-- Coordinate weights of an affine simplex `affineSimplex w t`. -/
@[simp]
theorem affineSimplex_weights_apply {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (m + 1)) :
    (affineSimplex w t) j = ∑ i : Fin (n + 1), t i * (w i) j := by
  rfl

/-- Evaluating `affineSimplex w` at the `i`-th vertex gives `w i`. -/
@[simp]
theorem affineSimplex_single {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 1)) :
    affineSimplex w (stdSimplex.vertex k) = w k := by
  ext j
  rw [affineSimplex_weights_apply]
  simp only [stdSimplex.vertex_coe, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The affine simplex spanned by the standard vertices of `Δ^n` is the identity map. -/
@[simp]
theorem affineSimplex_stdVertex (n : ℕ) :
    affineSimplex (stdSimplex.vertex : Fin (n + 1) → stdSimplex ℝ (Fin (n + 1))) =
      ContinuousMap.id _ := by
  ext t j
  rw [affineSimplex_weights_apply]
  simp only [stdSimplex.vertex_coe, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ContinuousMap.id_apply]

/-- Precomposing an affine simplex with `stdFaceMap i` restricts its vertices via `i.succAbove`. -/
theorem affineSimplex_comp_stdFaceMap {m n : ℕ} (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (affineSimplex w).comp (stdFaceMap k) = affineSimplex (w ∘ k.succAbove) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex_weights_apply, Function.comp_apply]
  simp_rw [weights_stdFaceMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Composition of two affine simplices is the affine simplex on the image vertices. -/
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

/-- The barycenter of an affine `n`-simplex with vertices `w : Fin (n + 1) → Δ^m`. -/
def barycenterOf {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    stdSimplex ℝ (Fin (m + 1)) :=
  affineSimplex w stdSimplex.barycenter

/-- Coordinate weights of the barycenter `barycenterOf w`. -/
theorem barycenterOf_weights_apply {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (j : Fin (m + 1)) :
    (barycenterOf w) j = ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), (w i) j := by
  rw [barycenterOf, affineSimplex_weights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (↑(Fintype.card (Fin (n + 1))) : ℝ)⁻¹ * _ = _
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- Affine maps commute with taking barycenters. -/
theorem affineSimplex_barycenterOf {m n p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1)))
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    affineSimplex u (barycenterOf w) = barycenterOf (fun i ↦ affineSimplex u (w i)) := by
  have h := ContinuousMap.congr_fun (affineSimplex_comp_affineSimplex u w) stdSimplex.barycenter
  exact h

/-- Formal affine `n`-chains inside `Δ^m` with coefficients in `R`. -/
abbrev AffineChain (R : Type) [CommRing R] (m n : ℕ) : Type :=
  (Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) →₀ R

/-- Boundary map on formal affine chains in `Δ^m`. -/
def affineBoundary (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m (n + 1) →ₗ[R] AffineChain R m n :=
  Finsupp.lsum R fun w ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) (1 : R))

/-- Action of `affineBoundary` on a single formal affine simplex. -/
@[simp]
theorem affineBoundary_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineBoundary R m n (Finsupp.single w r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) r := by
  simp only [affineBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Simplicial identity `∂_L ∘ ∂_L = 0` on formal affine chains. -/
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

/-- Realize formal affine chains in `Δ^m` as concrete singular chains in `Δ^m`. -/
def evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m n →ₗ[R] ConcreteChain R (stdSimplex ℝ (Fin (m + 1))) n :=
  Finsupp.lmapDomain R R (affineSimplex (m := m) (n := n))

/-- Action of `evalAffine` on a single formal affine simplex. -/
@[simp]
theorem evalAffine_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    evalAffine R m n (Finsupp.single w r) = Finsupp.single (affineSimplex w) r :=
  Finsupp.mapDomain_single

/-- `evalAffine` is a chain map from formal affine chains to concrete singular chains. -/
theorem concreteBoundary_comp_evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    (concreteBoundary R (stdSimplex ℝ (Fin (m + 1))) n).comp (evalAffine R m (n + 1)) =
      (evalAffine R m n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, evalAffine_single,
    concreteBoundary_single, affineBoundary_single, map_sum, map_smul,
    affineSimplex_comp_stdFaceMap]

/-- Pushforward of formal affine chains along an affine map `affineSimplex u : Δ^m → Δ^p`. -/
def pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R p n :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)) ↦
    fun i ↦ affineSimplex u (w i))

/-- Action of `pushAff` on a single formal affine simplex. -/
@[simp]
theorem pushAff_single (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    pushAff R u n (Finsupp.single w r) =
      Finsupp.single (fun i ↦ affineSimplex u (w i)) r :=
  Finsupp.mapDomain_single

/-- `evalAffine` intertwines `pushAff u` with `concreteMapChain (affineSimplex u)`. -/
theorem evalAffine_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (evalAffine R p n).comp (pushAff R u n) =
      (concreteMapChain R (affineSimplex u) n).comp (evalAffine R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, evalAffine_single,
    concreteMapChain_single, affineSimplex_comp_affineSimplex]

/-- `pushAff` commutes with `affineBoundary`. -/
theorem affineBoundary_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (affineBoundary R p n).comp (pushAff R u (n + 1)) =
      (pushAff R u n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, affineBoundary_single,
    map_sum, map_smul]
  rfl

/-- Cone operator on formal affine chains in `Δ^m`, prepending vertex `b : Δ^m`. -/
def coneAff (R : Type) [CommRing R] (m : ℕ) (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R m (n + 1) :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)) ↦ Fin.cons b w)

/-- Action of `coneAff` on a single formal affine simplex. -/
@[simp]
theorem coneAff_single (R : Type) [CommRing R] (m : ℕ)
    (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    coneAff R m b n (Finsupp.single w r) = Finsupp.single (Fin.cons b w) r :=
  Finsupp.mapDomain_single

/-- `pushAff` commutes with the affine cone operator `coneAff`. -/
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

/-- Augmentation on formal affine `0`-chains. -/
def affineAug (R : Type) [CommRing R] (m : ℕ) : AffineChain R m 0 →ₗ[R] R :=
  Finsupp.lsum R fun _ ↦ LinearMap.id

/-- Action of `affineAug` on a single `0`-simplex. -/
@[simp]
theorem affineAug_single (R : Type) [CommRing R] (m : ℕ)
    (w : Fin 1 → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineAug R m (Finsupp.single w r) = r := by
  simp only [affineAug, Nat.reduceAdd, Finsupp.coe_lsum, LinearMap.id_coe, id_eq,
      Finsupp.sum_single_index]

/-- The augmentation `affineAug` vanishes on `1`-boundaries. -/
theorem affineAug_comp_affineBoundary (R : Type) [CommRing R] (m : ℕ) :
    (affineAug R m).comp (affineBoundary R m 0) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      affineBoundary_single, Finsupp.smul_single, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
      Fin.succAbove_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, Nat.mod_succ,
      pow_one, neg_mul, Finsupp.single_neg, map_add, affineAug_single, map_neg, add_neg_cancel,
      LinearMap.zero_comp, LinearMap.zero_apply]

/-- Boundary of a cone over an affine `0`-chain. -/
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

/-- Boundary of a cone over an affine `(n + 1)`-chain. -/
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

/-- Helper: support of a finite sum of `Finsupp`s is contained in the union of their supports. -/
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

/-- Barycentric subdivision on formal affine chains in `Δ^m`, defined recursively on degree. -/
def sdAff (R : Type) [CommRing R] (m : ℕ) :
    ∀ n : ℕ, AffineChain R m n →ₗ[R] AffineChain R m n :=
  fun n ↦ match n with
  | 0 => LinearMap.id
  | n + 1 =>
      Finsupp.lsum R fun w ↦
        LinearMap.smulRight (LinearMap.id (R := R) (M := R))
          (coneAff R m (barycenterOf w) n (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))))

/-- In degree `0`, formal barycentric subdivision is the identity. -/
@[simp]
theorem sdAff_zero (R : Type) [CommRing R] (m : ℕ) :
    sdAff R m 0 = LinearMap.id := rfl

/-- Recursive formula for `sdAff` on a single `(n + 1)`-simplex. -/
theorem sdAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    sdAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) n
        (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp only [sdAff, affineBoundary_single, Finsupp.smul_single, smul_eq_mul, mul_one, map_sum,
      Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq, zero_smul,
      Finsupp.sum_single_index]

/-- Barycentric subdivision on affine chains is a chain map. -/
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

/-- Barycentric subdivision on affine chains is natural with respect to affine maps. -/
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

/-- Chain homotopy operator `T_aff : LC_n(Δ^m) → LC_{n+1}(Δ^m)` satisfying
`∂_L T_aff + T_aff ∂_L = id - sdAff`. -/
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

/-- Recursive formula for `homotopyAff` on a single `(n + 1)`-simplex. -/
theorem homotopyAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    homotopyAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) (n + 1)
        (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
          homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp only [homotopyAff, affineBoundary_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_sum, map_sub, coneAff_single, Finsupp.coe_lsum, LinearMap.coe_smulRight,
      LinearMap.id_coe, id_eq, zero_smul, Finsupp.sum_single_index]

/-- Chain homotopy identity `∂_L T_aff + T_aff ∂_L = id - sdAff` on affine chains. -/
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

/-- Naturality of `homotopyAff` under affine maps. -/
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

/-! #### Mesh shrinking under barycentric subdivision -/

/-- Sup-norm distance between two points of `Δ^m` via their weight vectors in
`Fin (m + 1) → ℝ`. -/
def simplexDist {m : ℕ} (x y : stdSimplex ℝ (Fin (m + 1))) : ℝ :=
  dist (fun j ↦ x j) (fun j ↦ y j)

/-- Characterization of `simplexDist x y ≤ d` by coordinatewise weight differences. -/
theorem simplexDist_le_iff {m : ℕ} {x y : stdSimplex ℝ (Fin (m + 1))} {d : ℝ} (hd : 0 ≤ d) :
    simplexDist x y ≤ d ↔ ∀ j : Fin (m + 1), |x j - y j| ≤ d := by
  simp only [simplexDist, dist_pi_le_iff hd, Real.dist_eq]

/-- An affine `n`-simplex with vertices `w` has mesh at most `d` if all pairwise vertex distances
are at most `d`. -/
def HasMesh {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (d : ℝ) : Prop :=
  ∀ i j : Fin (n + 1), simplexDist (w i) (w j) ≤ d

/-- `p` lies in the convex hull of the vertices `w`. -/
def InSimplexHull {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (p : stdSimplex ℝ (Fin (m + 1))) : Prop :=
  ∃ t : stdSimplex ℝ (Fin (n + 1)), affineSimplex w t = p

/-- Any point of an affine simplex of mesh `d` lies within distance `d` of every vertex. -/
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

/-- Distance from the barycenter of an `n`-simplex of mesh `d` to any vertex is at most
`(n / (n + 1)) * d`. -/
theorem simplexDist_barycenterOf_le {m n : ℕ} {w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))}
    {d : ℝ} (hd : 0 ≤ d) (hw : HasMesh w d) {p : stdSimplex ℝ (Fin (m + 1))}
    (hp : InSimplexHull w p) :
    simplexDist (barycenterOf w) p ≤ ((n : ℝ) / (n + 1 : ℝ)) * d := by
  have hfrac_nonneg : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) * d :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) hd
  -- First prove the bound for every vertex `w i`.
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

/-- Every simplex in the support of `sdAff R m n (single w 1)` has all vertices in the convex hull
of `w` and mesh shrunk by `n / (n + 1)`. -/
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

/-- Support mesh bound after `k` iterations of `sdAff R m n`. -/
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

/-! #### Barycentric subdivision and chain homotopy on arbitrary topological spaces -/

/-- Barycentric subdivision on concrete singular `n`-chains of any topological space `X`. -/
def sdSingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single stdSimplex.vertex 1))))

/-- Action of `sdSingular` on a single generator `Finsupp.single s r`. -/
theorem sdSingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    sdSingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single stdSimplex.vertex 1))) := by
  simp only [sdSingular, Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq,
      zero_smul, Finsupp.sum_single_index]

/-- In degree `0`, `sdSingular` is the identity map. -/
theorem sdSingular_zero (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    sdSingular R X 0 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      sdSingular_single, sdAff_zero, LinearMap.id_coe, id_eq, evalAffine_single,
      affineSimplex_stdVertex, concreteMapChain_single, ContinuousMap.comp_id, Finsupp.smul_single,
      smul_eq_mul, mul_one, LinearMap.id_comp]

/-- Naturality of `sdSingular` with respect to continuous maps. -/
theorem concreteMapChain_comp_sdSingular (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteMapChain R f n).comp (sdSingular R X n) =
      (sdSingular R Y n).comp (concreteMapChain R f n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdSingular_single,
    concreteMapChain_single, map_smul]
  rw [← LinearMap.comp_apply, ← concreteMapChain_comp]

/-- `sdSingular` is a chain map on concrete singular chains. -/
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

/-- Chain homotopy operator on concrete singular chains of `X`. -/
def homotopySingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))))

/-- Action of `homotopySingular` on a single generator `Finsupp.single s r`. -/
theorem homotopySingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    homotopySingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))) := by
  simp only [homotopySingular, Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq,
      zero_smul, Finsupp.sum_single_index]

/-- In degree `0`, `homotopySingular` is the zero map. -/
theorem homotopySingular_zero (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    homotopySingular R X 0 = 0 := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      homotopySingular_single, homotopyAff, LinearMap.zero_apply, map_zero, smul_zero,
      LinearMap.zero_comp]

/-- Chain homotopy identity `∂ T + T ∂ = id - sd` on concrete singular chains. -/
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
  -- Rewrite the second sum via `pushAff` naturality of `homotopyAff`.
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

/-- Iterated chain homotopy `D_k = ∑_{j < k} T ∘ sd^j` satisfying
`∂ D_k + D_k ∂ = id - sd^k`. -/
def homotopySingularIter (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n k : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  ∑ j ∈ Finset.range k, (homotopySingular R X n).comp ((sdSingular R X n) ^ j)

/-- Iterated barycentric subdivision `sdSingular ^ k` commutes with `concreteBoundary`. -/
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

/-- Chain homotopy identity `∂ D_k + D_k ∂ = id - sd^k` for `homotopySingularIter`. -/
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

/-- Formula for `k`-fold barycentric subdivision of a single singular `n`-simplex `s`. -/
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

/-! #### `{U, V}`-small singular chains and quasi-isomorphism -/

/-- A singular simplex is `{U, V}`-small if its image lies in `U` or in `V`. -/
def IsSmallSimplex {X : Type u} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) : Prop :=
  Set.range s ⊆ U ∨ Set.range s ⊆ V

/-- Precomposing a `{U, V}`-small simplex with any continuous map preserves smallness. -/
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

/-- Every simplex in the support of `sdSingular R X n c` factors through some simplex in `c`,
hence `sdSingular` preserves `{U, V}`-smallness. -/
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

/-- `homotopySingular` preserves `{U, V}`-smallness. -/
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

/-- Iterated barycentric subdivision preserves `{U, V}`-smallness of singular chains. -/
theorem sdSingular_pow_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} (k : ℕ) {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (((sdSingular R X n) ^ k) c).support, IsSmallSimplex U V t := by
  induction k with
  | zero => exact hc
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact sdSingular_preserves_small R ih

/-- The iterated chain homotopy `homotopySingularIter` preserves `{U, V}`-smallness. -/
theorem homotopySingularIter_preserves_small (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} {n k : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (homotopySingularIter R X n k c).support, IsSmallSimplex U V t := by
  intro t ht
  simp only [homotopySingularIter, LinearMap.sum_apply, LinearMap.comp_apply] at ht
  obtain ⟨j, _, htj⟩ := mem_support_finset_sum ht
  exact homotopySingular_preserves_small R (sdSingular_pow_preserves_small R j hc) t htj

/-- Lebesgue number lemma for barycentric subdivision: for any open cover `{U, V}` of `X` and any
singular `n`-simplex `s : Δⁿ → X`, sufficiently many subdivisions of `s` produce only
`{U, V}`-small simplices. -/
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
  -- Choose `k` such that `(n / (n + 1))^k < δ`.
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


/-- For any finite singular `n`-chain `c`, sufficiently many barycentric subdivisions make `c`
supported entirely on `{U, V}`-small simplices. -/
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

/-- The subtype of `{U, V}`-small singular `n`-simplices. -/
abbrev SmallSimplex {X : Type u} [TopologicalSpace X] (U V : Set X) (n : ℕ) : Type u :=
  { s : C(stdSimplex ℝ (Fin (n + 1)), X) // IsSmallSimplex U V s }

/-- The module of `{U, V}`-small singular `n`-chains on `X` with coefficients in `R`. -/
abbrev SmallChain (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Type u :=
  SmallSimplex U V n →₀ R

/-- Inclusion of `{U, V}`-small `n`-chains into all concrete singular `n`-chains. -/
def smallChainIncl (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : SmallChain R U V n →ₗ[R] ConcreteChain R X n :=
  Finsupp.lmapDomain R R (Subtype.val : SmallSimplex U V n → _)

/-- The inclusion `smallChainIncl` of `{U, V}`-small chains into all chains is injective. -/
theorem smallChainIncl_injective (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Function.Injective (smallChainIncl R U V n) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- A singular chain lies in the range of `smallChainIncl` iff every simplex in its support is
`{U, V}`-small. -/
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

/-- Boundary map on `{U, V}`-small singular chains. -/
def smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : SmallChain R U V (n + 1) →ₗ[R] SmallChain R U V n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        Finsupp.single
          (⟨s.val.comp (stdFaceMap i), isSmallSimplex_comp s.property (stdFaceMap i)⟩ :
          SmallSimplex U V n) (1 : R))

/-- Action of `smallBoundary` on a single `{U, V}`-small simplex generator. -/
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

/-- `smallChainIncl` intertwines `smallBoundary` with `concreteBoundary`. -/
theorem smallChainIncl_comp_smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (smallChainIncl R U V n).comp (smallBoundary R U V n) =
      (concreteBoundary R X n).comp (smallChainIncl R U V (n + 1)) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, smallBoundary_single,
    smallChainIncl, Finsupp.lmapDomain_apply, map_sum, map_smul, Finsupp.mapDomain_single,
    concreteBoundary_single]

/-- The boundary of a small boundary is zero (`∂² = 0`). -/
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

/-- The chain complex of `{U, V}`-small singular chains on `X` with coefficients in `R`. -/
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

/-- The differential `d (n + 1) n` of `smallSingularChainComplex` is `smallBoundary`. -/
theorem smallSingularChainComplex_d_succ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (j : ℕ) :
    (smallSingularChainComplex R U V).d (j + 1) j =
      ModuleCat.ofHom (smallBoundary R U V j) := by
  simp [smallSingularChainComplex]

/-- The inclusion morphism from `{U, V}`-small singular chains into all singular chains. -/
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

/-- Small-chains theorem: for any open cover `U ∪ V = Set.univ` of `X`, the inclusion of
`{U, V}`-small singular chains induces an isomorphism on singular homology in every degree `n`. -/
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

/-! ### Mayer–Vietoris long exact sequence -/

section MayerVietoris

/-- Naturality of the degree-`0` augmentation map `singularHomologyZeroAug`. -/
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

/-- Naturality of `singularHomologyIsoConcrete` with respect to continuous maps. -/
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

/-- Product of two chain complexes of `R`-modules. -/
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

/-- First projection from `prodChainComplex K L` to `K`. -/
def prodChainFst {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainComplex K L ⟶ K where
  f n := ModuleCat.ofHom (LinearMap.fst R (K.X n) (L.X n))
  comm' _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl

/-- Second projection from `prodChainComplex K L` to `L`. -/
def prodChainSnd {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainComplex K L ⟶ L where
  f n := ModuleCat.ofHom (LinearMap.snd R (K.X n) (L.X n))
  comm' _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl

/-- First inclusion from `K` into `prodChainComplex K L`. -/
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

/-- Second inclusion from `L` into `prodChainComplex K L`. -/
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

/-- Linear equivalence between the homology of `prodChainComplex K L` and the product of
homologies `K.homology n × L.homology n`. -/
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

/-- Inclusion `U ∩ V → U` as a continuous map. -/
def mvInclUVToU {X : Type u} [TopologicalSpace X] (U V : Set X) :
    C((U ∩ V : Set X), (U : Set X)) :=
  ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩

/-- Inclusion `U ∩ V → V` as a continuous map. -/
def mvInclUVToV {X : Type u} [TopologicalSpace X] (U V : Set X) :
    C((U ∩ V : Set X), (V : Set X)) :=
  ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩

/-- Inclusion `U → X` as a continuous map. -/
def mvInclUToX {X : Type u} [TopologicalSpace X] (U : Set X) : C((U : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Inclusion `V → X` as a continuous map. -/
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

/-- Inclusion of singular chains on `U` into `{U, V}`-small chains on `X`. -/
def smallMapFromU (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : ConcreteChain R (U : Set X) n →ₗ[R] SmallChain R U V n :=
  Finsupp.lmapDomain R R fun s ↦
    ⟨(mvInclUToX U).comp s, Or.inl (by rintro _ ⟨t, rfl⟩; exact (s t).property)⟩

/-- Inclusion of singular chains on `V` into `{U, V}`-small chains on `X`. -/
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

private theorem smallMapFromU_injective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Injective (smallMapFromU R U V n) := by
  intro a b hab
  apply concreteMapChain_injective R (f := mvInclUToX U) Subtype.val_injective n
  rw [← smallChainIncl_comp_smallMapFromU R U V n]
  simp only [LinearMap.comp_apply, hab]

private theorem smallMapFromV_injective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Injective (smallMapFromV R U V n) := by
  intro a b hab
  apply concreteMapChain_injective R (f := mvInclVToX V) Subtype.val_injective n
  rw [← smallChainIncl_comp_smallMapFromV R U V n]
  simp only [LinearMap.comp_apply, hab]

/-- Chain map from concrete singular chains on `U` into `{U, V}`-small chains on `X`. -/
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

/-- Chain map from concrete singular chains on `V` into `{U, V}`-small chains on `X`. -/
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

/-- The Mayer–Vietoris short exact complex of chain complexes
`0 ⟶ C_*(U ∩ V) ⟶ C_*(U) × C_*(V) ⟶ C_*^{U,V}(X) ⟶ 0`. -/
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

/-- The Mayer–Vietoris short complex of chain complexes is short exact. -/
theorem mayerVietorisShortExact (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) : (mayerVietorisShortComplex R U V).ShortExact := by
  classical
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ModuleCat.shortComplex_shortExact
  · -- Exactness at `C_n(U) × C_n(V)`.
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
  · -- Injectivity of `f_n`.
    intro c₁ c₂ h
    have h1 : concreteMapChain R (mvInclUVToU U V) n c₁ =
        concreteMapChain R (mvInclUVToU U V) n c₂ := by
      have hf := congrArg Prod.fst h
      change concreteMapChain R (mvInclUVToU U V) n c₁ - 0 =
        concreteMapChain R (mvInclUVToU U V) n c₂ - 0 at hf
      simpa only [sub_zero] using hf
    exact concreteMapChain_injective R (f := mvInclUVToU U V)
      (Set.inclusion_injective Set.inter_subset_left) n h1
  · -- Surjectivity of `g_n`.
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

/-- First map in the Mayer–Vietoris sequence:
`H_n(U ∩ V; R) →ₗ[R] H_n(U; R) × H_n(V; R)`, sending `x ↦ (i₁_* x, -i₂_* x)`. -/
def mayerVietorisIn (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U ∩ V : Set X) n →ₗ[R]
      SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n :=
  (singularHomologyMap R (mvInclUVToU U V) n).hom.prod
    (-(singularHomologyMap R (mvInclUVToV U V) n).hom)

/-- Evaluation formula for `mayerVietorisIn`. -/
@[simp]
theorem mayerVietorisIn_apply (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (x : SingularHomology R (U ∩ V : Set X) n) :
    mayerVietorisIn R U V n x =
      (singularHomologyMap R (mvInclUVToU U V) n x,
        -singularHomologyMap R (mvInclUVToV U V) n x) :=
  rfl

/-- Second map in the Mayer–Vietoris sequence:
`H_n(U; R) × H_n(V; R) →ₗ[R] H_n(X; R)`, sending `(a, b) ↦ j₁_* a + j₂_* b`. -/
def mayerVietorisOut (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n →ₗ[R]
      SingularHomology R X n :=
  (singularHomologyMap R (mvInclUToX U) n).hom.coprod
    (singularHomologyMap R (mvInclVToX V) n).hom

/-- Evaluation formula for `mayerVietorisOut`. -/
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

/-- Connecting homomorphism `δ : H_{n+1}(X; R) →ₗ[R] H_n(U ∩ V; R)` in the Mayer–Vietoris
long exact sequence for an open cover `U ∪ V = Set.univ`. -/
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

/-- Exactness of the Mayer–Vietoris sequence at `H_n(U; R) × H_n(V; R)`:
`H_n(U ∩ V; R) → H_n(U; R) × H_n(V; R) → H_n(X; R)`. -/
theorem mayerVietoris_exact_mid (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisIn R U V n) (mayerVietorisOut R U V n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₂ n)
    (mvEquivX₁ R U V n) (mvEquivX₂ R U V n) (mvEquivX₃ R hU hV hUV n)
    (mvEquiv_comm_f R U V n) (mvEquiv_comm_g R hU hV hUV n)

/-- Exactness of the Mayer–Vietoris sequence at `H_{n+1}(X; R)`:
`H_{n+1}(U; R) × H_{n+1}(V; R) → H_{n+1}(X; R) → H_n(U ∩ V; R)`. -/
theorem mayerVietoris_exact_right (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisOut R U V (n + 1)) (mayerVietorisBoundary R hU hV hUV n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₃ (n + 1) n (by simp))
    (mvEquivX₂ R U V (n + 1)) (mvEquivX₃ R hU hV hUV (n + 1)) (mvEquivX₁ R U V n)
    (mvEquiv_comm_g R hU hV hUV (n + 1)) (mvEquiv_comm_δ R hU hV hUV n)

/-- Exactness of the Mayer–Vietoris sequence at `H_n(U ∩ V; R)`:
`H_{n+1}(X; R) → H_n(U ∩ V; R) → H_n(U; R) × H_n(V; R)`. -/
theorem mayerVietoris_exact_left (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisBoundary R hU hV hUV n) (mayerVietorisIn R U V n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₁ (n + 1) n (by simp))
    (mvEquivX₃ R hU hV hUV (n + 1)) (mvEquivX₁ R U V n) (mvEquivX₂ R U V n)
    (mvEquiv_comm_δ R hU hV hUV n) (mvEquiv_comm_f R U V n)

/-- In degree `0`, `H_0(U; R) × H_0(V; R) → H_0(X; R)` is surjective for any open cover
`U ∪ V = Set.univ`. -/
theorem mayerVietoris_surjective_zero (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    Function.Surjective (mayerVietorisOut R U V 0) := by
  let S := mayerVietorisShortComplex R U V
  have hS := mayerVietorisShortExact R U V
  have : Epi S.g := hS.epi_g
  have : Epi (S.g.f 0) :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS 0 |>.epi_g
  have : Epi (HomologicalComplex.opcyclesMap S.g 0) := by
    have hcomp : S.X₂.pOpcycles 0 ≫ HomologicalComplex.opcyclesMap S.g 0 =
        S.g.f 0 ≫ S.X₃.pOpcycles 0 := by simp only [HomologicalComplex.p_opcyclesMap]
    have : Epi (S.X₂.pOpcycles 0 ≫ HomologicalComplex.opcyclesMap S.g 0) := by
      rw [hcomp]; infer_instance
    exact epi_of_epi (S.X₂.pOpcycles 0) (HomologicalComplex.opcyclesMap S.g 0)
  have : IsIso (S.X₂.homologyι 0) :=
    ShortComplex.isIso_homologyι (S.X₂.sc 0) (S.X₂.shape 0 _ (by simp))
  have : IsIso (S.X₃.homologyι 0) :=
    ShortComplex.isIso_homologyι (S.X₃.sc 0) (S.X₃.shape 0 _ (by simp))
  have : Epi (HomologicalComplex.homologyMap S.g 0) := by
    have hcomp : HomologicalComplex.homologyMap S.g 0 ≫ S.X₃.homologyι 0 =
        S.X₂.homologyι 0 ≫ HomologicalComplex.opcyclesMap S.g 0 := by simp only [
            HomologicalComplex.homologyι_naturality]
    have h' : HomologicalComplex.homologyMap S.g 0 =
        S.X₂.homologyι 0 ≫ HomologicalComplex.opcyclesMap S.g 0 ≫
          inv (S.X₃.homologyι 0) := by
      rw [← Category.assoc, ← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h']; infer_instance
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap S.g 0) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  intro x
  obtain ⟨y, hy⟩ := hsurj (mvEquivX₃ R hU hV hUV 0 x)
  refine ⟨(mvEquivX₂ R U V 0).symm y, ?_⟩
  apply (mvEquivX₃ R hU hV hUV 0).injective
  rw [mvEquiv_comm_g, LinearEquiv.apply_symm_apply, hy]

/-- Mayer–Vietoris isomorphism for a contractible open cover: if `U` and `V` are contractible open
sets covering `X`, then `H_{n+1}(X; R) ≃ₗ[R] H_n(U ∩ V; R)` for every `n ≥ 1`. -/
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

/-- For a contractible open cover `U ∪ V = Set.univ`, the connecting map
`H_1(X; R) →ₗ[R] H_0(U ∩ V; R)` is injective. -/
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

/-- For a contractible open cover `U ∪ V = Set.univ`, `H_1(X; R)` is linearly equivalent to the
kernel of `mayerVietorisIn R U V 0 : H_0(U ∩ V; R) →ₗ[R] H_0(U; R) × H_0(V; R)`. -/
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

/-- If `U` and `V` are contractible open sets covering `X` and `U ∩ V` is path-connected, then
`H_1(X; R)` is trivial. -/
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

/-- Explicit linear equivalence `(R × R) ≃ₗ[R] H_0(Bool; R)` obtained from the clopen cover
`{false} ∪ {true}` of `Bool`. -/
def singularHomologyBoolZeroEquiv (R : Type) [CommRing R] :
    (R × R) ≃ₗ[R] SingularHomology R Bool 0 :=
  let U : Set Bool := {false}
  let V : Set Bool := {true}
  have hU : IsOpen U := isOpen_discrete U
  have hV : IsOpen V := isOpen_discrete V
  have hUV : U ∪ V = Set.univ := by ext b; cases b <;> simp [U, V]
  letI : Unique (U : Set Bool) := ⟨⟨⟨false, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  letI : Unique (V : Set Bool) := ⟨⟨⟨true, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  haveI : IsEmpty (U ∩ V : Set Bool) :=
    ⟨fun ⟨_, h1, h2⟩ ↦ Bool.false_ne_true (h1.symm.trans h2)⟩
  haveI : Subsingleton (SingularHomology R (U ∩ V : Set Bool) 0) :=
    isEmpty_singularHomology_subsingleton R 0
  have hout : Function.Bijective (mayerVietorisOut R U V 0) := ⟨by
    intro p q hpq
    have h0 : mayerVietorisOut R U V 0 (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    obtain ⟨c, hc⟩ := (mayerVietoris_exact_mid R hU hV hUV 0 (p - q)).mp h0
    have hc0 : c = 0 := Subsingleton.elim c 0
    rw [hc0, map_zero] at hc
    exact sub_eq_zero.mp hc.symm, mayerVietoris_surjective_zero R hU hV hUV⟩
  ((pathConnectedSingularHomologyZeroEquiv R).symm.prodCongr
    (pathConnectedSingularHomologyZeroEquiv R).symm).trans
    (LinearEquiv.ofBijective (mayerVietorisOut R U V 0) hout)

/-- Augmentation of `singularHomologyBoolZeroEquiv R (r₁, r₂)` under any continuous map from
`Bool` into a space `Z` equals `r₁ + r₂`. -/
theorem singularHomologyZeroAug_map_bool_equiv (R : Type) [CommRing R]
    {Z : Type} [TopologicalSpace Z] (g : C(Bool, Z)) (r₁ r₂ : R) :
    singularHomologyZeroAug R Z
      (singularHomologyMap R g 0 (singularHomologyBoolZeroEquiv R (r₁, r₂))) =
        r₁ + r₂ := by
  let U : Set Bool := {false}
  let V : Set Bool := {true}
  let : Unique (U : Set Bool) := ⟨⟨⟨false, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  let : Unique (V : Set Bool) := ⟨⟨⟨true, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  change singularHomologyZeroAug R Z
      (singularHomologyMap R g 0
        (singularHomologyMap R (mvInclUToX U) 0
            ((pathConnectedSingularHomologyZeroEquiv R).symm r₁) +
          singularHomologyMap R (mvInclVToX V) 0
            ((pathConnectedSingularHomologyZeroEquiv R).symm r₂))) = r₁ + r₂
  rw [map_add, map_add, singularHomologyZeroAug_naturality, singularHomologyZeroAug_naturality,
    singularHomologyZeroAug_naturality, singularHomologyZeroAug_naturality]
  rw [← pathConnectedSingularHomologyZeroEquiv_apply,
    ← pathConnectedSingularHomologyZeroEquiv_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- If `U` and `V` are contractible open sets covering a `Type`-valued space `X` and `U ∩ V` is
homotopy equivalent to `Bool`, then `H_1(X; R) ≃ₗ[R] R`. -/
def mayerVietorisH1OfBoolInter (R : Type) [CommRing R]
    {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)]
    (e : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) Bool) :
    SingularHomology R X 1 ≃ₗ[R] R := by
  let eUV : (R × R) ≃ₗ[R] SingularHomology R (U ∩ V : Set X) 0 :=
    (singularHomologyBoolZeroEquiv R).trans (homotopyEquivSingularHomologyEquiv R e.symm 0)
  have hmem : ∀ r₁ r₂ : R,
      eUV (r₁, r₂) ∈ LinearMap.ker (mayerVietorisIn R U V 0) ↔ r₁ + r₂ = 0 := by
    intro r₁ r₂
    rw [LinearMap.mem_ker, mayerVietorisIn_apply, Prod.mk_eq_zero]
    have h1 :
        singularHomologyMap R (mvInclUVToU U V) 0 (eUV (r₁, r₂)) = 0 ↔ r₁ + r₂ = 0 := by
      have haug : singularHomologyZeroAug R (U : Set X)
          (singularHomologyMap R (mvInclUVToU U V) 0 (eUV (r₁, r₂))) = r₁ + r₂ := by
        rw [singularHomologyZeroAug_naturality]
        exact singularHomologyZeroAug_map_bool_equiv R e.invFun r₁ r₂
      constructor
      · intro h0; rw [h0, map_zero] at haug; exact haug.symm
      · intro hr
        apply (pathConnectedSingularHomologyZeroEquiv R).injective
        rw [map_zero, pathConnectedSingularHomologyZeroEquiv_apply, haug, hr]
    have h2 :
        -singularHomologyMap R (mvInclUVToV U V) 0 (eUV (r₁, r₂)) = 0 ↔ r₁ + r₂ = 0 := by
      rw [neg_eq_zero]
      have haug : singularHomologyZeroAug R (V : Set X)
          (singularHomologyMap R (mvInclUVToV U V) 0 (eUV (r₁, r₂))) = r₁ + r₂ := by
        rw [singularHomologyZeroAug_naturality]
        exact singularHomologyZeroAug_map_bool_equiv R e.invFun r₁ r₂
      constructor
      · intro h0; rw [h0, map_zero] at haug; exact haug.symm
      · intro hr
        apply (pathConnectedSingularHomologyZeroEquiv R).injective
        rw [map_zero, pathConnectedSingularHomologyZeroEquiv_apply, haug, hr]
    exact ⟨fun ⟨ha, _⟩ ↦ h1.mp ha, fun hr ↦ ⟨h1.mpr hr, h2.mpr hr⟩⟩
  let eKer : LinearMap.ker (mayerVietorisIn R U V 0) ≃ₗ[R] R :=
    { toFun := fun x ↦ (eUV.symm x.val).1
      map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add, Prod.fst_add]
      map_smul' := fun r x ↦ by simp only [SetLike.val_smul, map_smul, Prod.smul_fst, smul_eq_mul,
          RingHom.id_apply]
      invFun := fun r ↦ ⟨eUV (r, -r), (hmem r (-r)).mpr (add_neg_cancel r)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        rcases hxy : eUV.symm x with ⟨r₁, r₂⟩
        have hx' : eUV (r₁, r₂) = x := by rw [← hxy, LinearEquiv.apply_symm_apply]
        have hsum : r₁ + r₂ = 0 := (hmem r₁ r₂).mp (hx'.symm ▸ hx)
        have hr2 : r₂ = -r₁ := eq_neg_of_add_eq_zero_right hsum
        simpa only [hxy, hr2] using hx'
      right_inv := fun r ↦ by simp only [LinearEquiv.symm_apply_apply] }
  exact (mayerVietorisH1EquivKerOfContractibleCover R hU hV hUV).trans eKer

end MayerVietoris

/-! ### Singular homology of spheres and the circle -/

section SphereHomology

/-- The unit `k`-sphere in `EuclideanSpace ℝ (Fin (k + 1))`. -/
abbrev EuclSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The squared Euclidean coordinates of a point on `EuclSphere k` sum to `1`. -/
theorem euclSphere_norm_sq {k : ℕ} (x : EuclSphere k) :
    ∑ i : Fin (k + 1), (x.val i) ^ 2 = 1 := by
  have h1 : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) x.val
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [h1, one_pow] at h2
  exact h2.symm

/-- A vector in `EuclideanSpace ℝ (Fin (k + 1))` lies on the unit sphere iff the sum of squares
of its coordinates equals `1`. -/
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

/-- Homeomorphism `EuclSphere 0 ≃ₜ Bool`. -/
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

/-- Homeomorphism `Circle ≃ₜ EuclSphere 1`. -/
def circleHomeomorphEuclSphereOne : Circle ≃ₜ EuclSphere 1 where
  toFun z := ⟨WithLp.toLp 2 ![z.val.re, z.val.im], by
    rw [euclSphere_mem_iff, Fin.sum_univ_two]
    have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hsq : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
      have h := Complex.sq_norm z.val
      rw [hz, one_pow] at h
      simpa only [sq, Complex.normSq_apply] using h.symm
    simpa using hsq⟩
  invFun x := ⟨⟨x.val 0, x.val 1⟩, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    have hx : (x.val 0) ^ 2 + (x.val 1) ^ 2 = 1 := by
      simpa only [Nat.reduceAdd, Fin.isValue, Fin.sum_univ_two] using euclSphere_norm_sq x
    have hsq : ‖(⟨x.val 0, x.val 1⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa only [Nat.reduceAdd, Fin.isValue, sq] using hx
    nlinarith [norm_nonneg (⟨x.val 0, x.val 1⟩ : ℂ)]⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun x : EuclSphere 1 ↦ (⟨x.val 0, x.val 1⟩ : ℂ)) =
        fun x ↦ (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)).mul
        continuous_const)

private def euclSphereSouthPole (k : ℕ) : EuclSphere (k + 1) :=
  ⟨WithLp.toLp 2 (fun i : Fin (k + 2) ↦ if i = Fin.last (k + 1) then (-1 : ℝ) else 0), by
    rw [euclSphere_mem_iff]
    simp⟩

/-- The lower open cap `{x ∈ S^{k+1} | x_{k+1} < 1}` (the sphere minus the north pole). -/
def euclSphereLower (k : ℕ) : Set (EuclSphere (k + 1)) :=
  {x | x.val (Fin.last (k + 1)) < 1}

/-- The upper open cap `{x ∈ S^{k+1} | -1 < x_{k+1}}` (the sphere minus the south pole). -/
def euclSphereUpper (k : ℕ) : Set (EuclSphere (k + 1)) :=
  {x | -1 < x.val (Fin.last (k + 1))}

/-- `euclSphereLower k` is open in `EuclSphere (k + 1)`. -/
theorem isOpen_euclSphereLower (k : ℕ) : IsOpen (euclSphereLower k) :=
  isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
    continuous_subtype_val) continuous_const

/-- `euclSphereUpper k` is open in `EuclSphere (k + 1)`. -/
theorem isOpen_euclSphereUpper (k : ℕ) : IsOpen (euclSphereUpper k) :=
  isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
      continuous_subtype_val)

/-- `euclSphereLower k` and `euclSphereUpper k` cover `EuclSphere (k + 1)`. -/
theorem euclSphereLower_union_upper (k : ℕ) :
    euclSphereLower k ∪ euclSphereUpper k = Set.univ := by
  ext x
  simp only [Set.mem_union, euclSphereLower, euclSphereUpper, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  by_contra h
  push Not at h
  linarith

/-- `euclSphereLower k` is contractible (via straight-line contraction to the south pole). -/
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

/-- `euclSphereUpper k` is contractible (homeomorphic to `euclSphereLower k` via negation). -/
theorem euclSphereUpper_contractible (k : ℕ) :
    ContractibleSpace (euclSphereUpper k : Set (EuclSphere (k + 1))) :=
  have : ContractibleSpace (euclSphereLower k : Set (EuclSphere (k + 1))) :=
    euclSphereLower_contractible k
  (euclSphereLowerHomeomorphUpper k).symm.contractibleSpace

/-- Homotopy equivalence between the equatorial band `euclSphereLower k ∩ euclSphereUpper k` of
`EuclSphere (k + 1)` and `EuclSphere k`. -/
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
  -- Deformation retraction `invFun.comp toFun ≃ id` via shrinking the last coordinate.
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

/-- Path-connectedness is preserved under homotopy equivalence. -/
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

/-- Every Euclidean sphere `EuclSphere (k + 1)` of dimension `≥ 1` is path-connected. -/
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

/-- Top-degree singular homology of the `k`-sphere `EuclSphere k`:
for every `k ≥ 1`, `H_k(S^k; R) ≃ₗ[R] R`. -/
def singularHomologyEuclSphereTopEquiv (R : Type) [CommRing R] :
    ∀ k : ℕ, 1 ≤ k → SingularHomology R (EuclSphere k) k ≃ₗ[R] R :=
  fun k hk ↦ match k, hk with
  | 0, hk => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _ =>
      haveI : ContractibleSpace (euclSphereLower 0 : Set (EuclSphere 1)) :=
        euclSphereLower_contractible 0
      haveI : ContractibleSpace (euclSphereUpper 0 : Set (EuclSphere 1)) :=
        euclSphereUpper_contractible 0
      mayerVietorisH1OfBoolInter R (isOpen_euclSphereLower 0) (isOpen_euclSphereUpper 0)
        (euclSphereLower_union_upper 0)
        ((euclSphereInterHomotopyEquiv 0).trans euclSphereZeroHomeomorphBool.toHomotopyEquiv)
  | k + 2, _ =>
      haveI : ContractibleSpace (euclSphereLower (k + 1) : Set (EuclSphere (k + 2))) :=
        euclSphereLower_contractible (k + 1)
      haveI : ContractibleSpace (euclSphereUpper (k + 1) : Set (EuclSphere (k + 2))) :=
        euclSphereUpper_contractible (k + 1)
      ((mayerVietorisIsoOfContractibleCover R (isOpen_euclSphereLower (k + 1))
        (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1))
        (Nat.succ_le_succ (Nat.zero_le k))).trans
        (homotopyEquivSingularHomologyEquiv R
          (euclSphereInterHomotopyEquiv (k + 1)) (k + 1))).trans
        (singularHomologyEuclSphereTopEquiv R (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))

/-- For every `k ≥ 1`, `H_0(S^k; R) ≃ₗ[R] R`. -/
def singularHomologyEuclSphereZeroEquiv (R : Type) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    SingularHomology R (EuclSphere k) 0 ≃ₗ[R] R :=
  match k, hk with
  | k' + 1, _ =>
      haveI : PathConnectedSpace (EuclSphere (k' + 1)) := euclSphere_pathConnected k'
      pathConnectedSingularHomologyZeroEquiv R

/-- For every `k ≥ 1` and every `m ≠ 0` with `m ≠ k`, `H_m(S^k; R)` is trivial. -/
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

/-- Singular homology of `Circle` with coefficients in any commutative ring `R`:
`H_0(Circle; R) ≃ₗ[R] R`, `H_1(Circle; R) ≃ₗ[R] R`, and
`H_n(Circle; R) = 0` for `n ≥ 2`. -/
def singularHomologyCircleEquiv (R : Type) [CommRing R] :
    PProd (SingularHomology R Circle 0 ≃ₗ[R] R)
      (PProd (SingularHomology R Circle 1 ≃ₗ[R] R)
        (∀ n : ℕ, 2 ≤ n → Subsingleton (SingularHomology R Circle n))) :=
  let e := circleHomeomorphEuclSphereOne.toHomotopyEquiv
  ⟨(homotopyEquivSingularHomologyEquiv R e 0).trans
      (singularHomologyEuclSphereZeroEquiv R 1 le_rfl),
    ⟨(homotopyEquivSingularHomologyEquiv R e 1).trans
        (singularHomologyEuclSphereTopEquiv R 1 le_rfl),
      fun n hn ↦ by
        have : Subsingleton (SingularHomology R (EuclSphere 1) n) :=
          singularHomology_euclSphere_subsingleton R 1 le_rfl n (by omega) (by omega)
        exact (homotopyEquivSingularHomologyEquiv R e n).toEquiv.subsingleton⟩⟩

end SphereHomology
end TopologyByExample
end

/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
/- 改编自 Topology by Example 中 PresentationMoves/Words、Tietze/Diamond 和 EdgeGraph/Tree。 -/
noncomputable section
namespace TopologyByExample.PresentationMoves

section

open Function

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]
/-- Affine parametrization of the first half. -/
def early (t : I) : I := ⟨t.val / 2, by
  constructor <;> linarith [t.property.1, t.property.2]⟩

/-- Affine parametrization of the second half. -/
def late (t : I) : I := ⟨(t.val + 1) / 2, by
  constructor <;> linarith [t.property.1, t.property.2]⟩

theorem continuous_early : Continuous early := by unfold early; fun_prop
theorem continuous_late : Continuous late := by unfold late; fun_prop

@[simp] theorem trans_early {x y z : X} (p : Path x y) (q : Path y z) (t : I) :
    p.trans q (early t) = p t := by
  rw [← Path.extend_extends', Path.extend_trans_of_le_half _ _
    (by simp only [early]; linarith [t.property.2])]
  rw [show 2 * (early t).val = t.val by simp only [early]; ring, p.extend_extends']

@[simp] theorem trans_late {x y z : X} (p : Path x y) (q : Path y z) (t : I) :
    p.trans q (late t) = q t := by
  rw [← Path.extend_extends', Path.extend_trans_of_half_le _ _
    (by simp only [late]; linarith [t.property.1])]
  rw [show 2 * (late t).val - 1 = t.val by simp only [late]; ring, q.extend_extends']
abbrev Diamond := {z : ℝ × ℝ // |z.1| + |z.2| ≤ 1}

namespace Diamond

/-- Left endpoint of the horizontal diagonal. -/
def left : Diamond := ⟨(-1, 0), by simp⟩

/-- Right endpoint of the horizontal diagonal. -/
def right : Diamond := ⟨(1, 0), by simp⟩

/-- Horizontal coordinate, taking values between zero and one. -/
def slot : C(Diamond, I) where
  toFun z := ⟨(z.val.1 + 1) / 2, by
    have h := abs_le.mp (show |z.val.1| ≤ 1 by linarith [z.property, abs_nonneg z.val.2])
    constructor <;> linarith [h.1, h.2]⟩
  continuous_toFun := by fun_prop

theorem bound (t : I) : |2 * t.val - 1| ≤ 1 :=
  abs_le.mpr (by constructor <;> linarith [t.property.1, t.property.2])

/-- Traverse the upper arc from left to right. -/
def upper : Path left right where
  toFun t := ⟨(2 * t.val - 1, 1 - |2 * t.val - 1|), by
    change |2 * t.val - 1| + |(1 - |2 * t.val - 1|)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (bound t))]
    linarith⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by norm_num [left])
  target' := Subtype.ext (by norm_num [right])

/-- Traverse the lower arc from left to right. -/
def lower : Path left right where
  toFun t := ⟨(2 * t.val - 1, |2 * t.val - 1| - 1), by
    change |2 * t.val - 1| + |(|2 * t.val - 1| - 1)| ≤ 1
    rw [abs_sub_comm |2 * t.val - 1| 1, abs_of_nonneg (sub_nonneg.mpr (bound t))]
    linarith⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by norm_num [left])
  target' := Subtype.ext (by norm_num [right])

@[simp] theorem slot_upper (t : I) : slot (upper t) = t :=
  Subtype.ext (by change (2 * t.val - 1 + 1) / 2 = _; ring)

@[simp] theorem slot_lower (t : I) : slot (lower t) = t :=
  Subtype.ext (by change (2 * t.val - 1 + 1) / 2 = _; ring)

theorem upper_eq_lower {t u : I} (h : upper t = lower u) : t = u ∧ (t = 0 ∨ t = 1) := by
  have he := congrArg slot h
  rw [slot_upper, slot_lower] at he
  subst u
  have hy := congrArg (fun z : Diamond ↦ z.val.2) h
  change 1 - |2 * t.val - 1| = |2 * t.val - 1| - 1 at hy
  refine ⟨rfl, ?_⟩
  rcases le_total (2 * t.val - 1) 0 with h | h
  · rw [abs_of_nonpos h] at hy
    exact .inl (Subtype.ext (show t.val = 0 by linarith))
  rw [abs_of_nonneg h] at hy
  exact .inr (Subtype.ext (show t.val = 1 by linarith))

theorem lower_slot (z : Diamond) :
    (lower (slot z)).val = (z.val.1, |z.val.1| - 1) := by
  change (2 * ((z.val.1 + 1) / 2) - 1, |2 * ((z.val.1 + 1) / 2) - 1| - 1) = _
  rw [show 2 * ((z.val.1 + 1) / 2) - 1 = z.val.1 by ring]

/-- Slide each vertical segment to the lower boundary. -/
def slide (u : I) (z : Diamond) : Diamond :=
  ⟨(z.val.1, (1 - u.val) * z.val.2 + u.val * (|z.val.1| - 1)), by
    change |z.val.1| + |(1 - u.val) * z.val.2 + u.val * (|z.val.1| - 1)| ≤ 1
    rw [← le_sub_iff_add_le', abs_le]
    have h : |z.val.2| ≤ 1 - |z.val.1| := by linarith [z.property]
    have hh := abs_le.mp h
    have hu := sub_nonneg.mpr u.property.2
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hu,
      mul_le_mul_of_nonneg_left hh.2 hu, mul_nonneg u.property.1
        (le_trans (abs_nonneg _) h)]⟩

theorem continuous_slide : Continuous (uncurry slide) := by
  unfold uncurry slide
  fun_prop

@[simp] theorem slide_zero (z : Diamond) : slide 0 z = z := by
  apply Subtype.ext
  simp [slide]

@[simp] theorem slide_one (z : Diamond) : slide 1 z = lower (slot z) := by
  apply Subtype.ext
  simp [lower_slot, slide]
end Diamond
end
end TopologyByExample.PresentationMoves
namespace TopologyByExample.EdgeGraph

/-! ## Filling squares from path homotopies

A square with prescribed maps on all four sides extends continuously
whenever the two broken paths between opposite corners are homotopic
relative to their endpoints. Pass through a quotient diamond to
convert a homotopy into a square with four mobile sides.
-/

section

open Function Topology

open scoped unitInterval
open PresentationMoves Diamond

namespace Square

/-- Collapse two opposite sides of a square to points. -/
def chord : C(I × I, Diamond) :=
  ⟨fun z ↦ slide z.1 (upper z.2),
    continuous_slide.comp (continuous_fst.prodMk (upper.continuous.comp continuous_snd))⟩

@[simp] theorem chord_zero (t : I) : chord (0, t) = upper t :=
  slide_zero _

@[simp] theorem chord_one (t : I) : chord (1, t) = lower t := by
  change slide 1 _ = _
  rw [slide_one, slot_upper]

theorem slot_chord (s t : I) : slot (chord (s, t)) = t := slot_upper t

theorem chord_onto : Surjective chord := by
  intro z
  let t := slot z
  have hx : 2 * t.val - 1 = z.val.1 := by
    change 2 * ((z.val.1 + 1) / 2) - 1 = _
    ring
  have hy := abs_le.mp (show |z.val.2| ≤ 1 - |z.val.1| by linarith [z.property])
  let w := 1 - |z.val.1|
  by_cases hw : w = 0
  · refine ⟨(0, t), ?_⟩
    rw [chord_zero]
    apply Subtype.ext
    change (2 * t.val - 1, 1 - |2 * t.val - 1|) = _
    rw [hx]
    exact Prod.ext rfl (by change w = z.val.2; unfold w at *; linarith [hy.1, hy.2])
  have hp : 0 < w := lt_of_le_of_ne (by unfold w; linarith [hy.1, hy.2]) (Ne.symm hw)
  let s : I := ⟨(w - z.val.2) / (2 * w), by
    have ha : -w ≤ z.val.2 := hy.1
    have hb : z.val.2 ≤ w := hy.2
    exact ⟨div_nonneg (sub_nonneg.mpr hb) (by linarith),
      (div_le_iff₀ (by linarith : 0 < 2 * w)).mpr (by linarith)⟩⟩
  refine ⟨(s, t), Subtype.ext (Prod.ext hx ?_)⟩
  change (1 - s.val) * (1 - |2 * t.val - 1|) + s.val * (|2 * t.val - 1| - 1) = z.val.2
  rw [hx, show |z.val.1| - 1 = -w by unfold w; ring]
  change (1 - (w - z.val.2) / (2 * w)) * w + (w - z.val.2) / (2 * w) * -w = _
  field_simp
  ring

theorem chord_quotient : IsQuotientMap chord :=
  IsQuotientMap.of_surjective_continuous chord_onto chord.continuous

theorem chord_eq {s u t v : I} (h : chord (s, t) = chord (u, v)) :
    t = v ∧ (s = u ∨ t = 0 ∨ t = 1) := by
  have he : t = v := (slot_chord s t).symm.trans ((congrArg slot h).trans (slot_chord u v))
  subst v
  refine ⟨rfl, ?_⟩
  have hy := congrArg (fun d : Diamond ↦ d.val.2) h
  let w := |2 * t.val - 1|
  change (1 - s.val) * (1 - w) + s.val * (w - 1) =
    (1 - u.val) * (1 - w) + u.val * (w - 1) at hy
  have hz : (s.val - u.val) * (w - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hz with hs | ht
  · exact .inl (Subtype.ext (sub_eq_zero.mp hs))
  right
  unfold w at ht
  rcases le_total (2 * t.val - 1) 0 with h | h
  · rw [abs_of_nonpos h] at ht
    exact .inl (Subtype.ext (show t.val = 0 by linarith))
  rw [abs_of_nonneg h] at ht
  exact .inr (Subtype.ext (show t.val = 1 by linarith))

/-- Rotate and scale a square to a diamond. -/
def skew : C(I × I, Diamond) where
  toFun z := ⟨(z.1.val + z.2.val - 1, z.2.val - z.1.val), by
    change |z.1.val + z.2.val - 1| + |z.2.val - z.1.val| ≤ 1
    rw [← le_sub_iff_add_le, abs_le]
    constructor
    · rw [neg_sub, sub_le_iff_le_add, abs_le]
      constructor <;> linarith [z.1.property.1, z.2.property.1]
    · rw [le_sub_comm, abs_le]
      constructor <;> linarith [z.1.property.2, z.2.property.2]⟩
  continuous_toFun := by fun_prop

theorem skew_zero (t : I) : skew (0, t) = upper (early t) := by
  apply Subtype.ext
  change (0 + t.val - 1, t.val - 0) = (2 * (t.val / 2) - 1, 1 - |2 * (t.val / 2) - 1|)
  rw [show 2 * (t.val / 2) - 1 = t.val - 1 by ring, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem skew_one (t : I) : skew (1, t) = lower (late t) := by
  apply Subtype.ext
  change (1 + t.val - 1, t.val - 1) =
    (2 * ((t.val + 1) / 2) - 1, |2 * ((t.val + 1) / 2) - 1| - 1)
  rw [show 2 * ((t.val + 1) / 2) - 1 = t.val by ring, abs_of_nonneg t.property.1]
  exact Prod.ext (by dsimp; ring) rfl

theorem skew_left (s : I) : skew (s, 0) = lower (early s) := by
  apply Subtype.ext
  change (s.val + 0 - 1, 0 - s.val) = (2 * (s.val / 2) - 1, |2 * (s.val / 2) - 1| - 1)
  rw [show 2 * (s.val / 2) - 1 = s.val - 1 by ring, abs_of_nonpos (sub_nonpos.mpr s.property.2)]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem skew_right (s : I) : skew (s, 1) = upper (late s) := by
  apply Subtype.ext
  change (s.val + 1 - 1, 1 - s.val) =
    (2 * ((s.val + 1) / 2) - 1, 1 - |2 * ((s.val + 1) / 2) - 1|)
  rw [show 2 * ((s.val + 1) / 2) - 1 = s.val by ring, abs_of_nonneg s.property.1]
  exact Prod.ext (by dsimp; ring) rfl

variable {X : Type*} [TopologicalSpace X] {a b c d : X}

/-- Fill the square by a homotopy between the two paths joining
its opposite corners. -/
theorem fill {p : Path a b} {q : Path c d} {u : Path a c} {v : Path b d}
    (h : (p.trans v).Homotopic (u.trans q)) :
    ∃ f : C(I × I, X), (∀ t, f (0, t) = p t) ∧ (∀ t, f (1, t) = q t) ∧
      (∀ s, f (s, 0) = u s) ∧ (∀ s, f (s, 1) = v s) := by
  obtain ⟨H⟩ := h
  let g : C(I × I, X) := ⟨H, H.continuous⟩
  have hg : ∀ z z', chord z = chord z' → g z = g z' := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ he
    obtain ⟨rfl, rfl | rfl | rfl⟩ := chord_eq he
    · rfl
    · exact (H.source s).trans (H.source s').symm
    exact (H.target s).trans (H.target s').symm
  let k := chord_quotient.lift g hg
  have hk (s t : I) : k (chord (s, t)) = H (s, t) := by
    change (k.comp chord) (s, t) = _
    rw [show k.comp chord = g from chord_quotient.lift_comp g hg]
    rfl
  have hk₀ (t : I) : k (upper t) = p.trans v t := by
    rw [← chord_zero, hk]
    exact H.apply_zero _
  have hk₁ (t : I) : k (lower t) = u.trans q t := by
    rw [← chord_one, hk]
    exact H.apply_one _
  refine ⟨k.comp skew, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [ContinuousMap.comp_apply, skew_zero, hk₀, trans_early]
  · intro t
    rw [ContinuousMap.comp_apply, skew_one, hk₁, trans_late]
  · intro s
    rw [ContinuousMap.comp_apply, skew_left, hk₁, trans_early]
  intro s
  rw [ContinuousMap.comp_apply, skew_right, hk₀, trans_late]

end Square

end
end TopologyByExample.EdgeGraph
end
noncomputable section
namespace Ternary

open scoped unitInterval
open TopologyByExample.EdgeGraph

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- 同伦等化子。 -/
structure Link (U V : C(X,Y)) where
  pt : X
  edge : Path (U pt) (V pt)

namespace Link
variable {U V : C(X,Y)}

instance : TopologicalSpace (Link U V) :=
  TopologicalSpace.induced (fun z ↦ (z.pt, z.edge.toContinuousMap)) inferInstance

lemma ext {x y : Link U V} (h : x.pt = y.pt) (k : ∀ t, x.edge t = y.edge t) :
    x = y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      change a = c at h
      subst c
      exact congrArg (mk a) (Path.ext (funext k))

lemma cont_pt : Continuous (pt : Link U V → X) :=
  (continuous_induced_dom (f := fun z : Link U V ↦ (z.pt, z.edge.toContinuousMap))).fst

lemma cont_edge : Continuous fun z : Link U V ↦ z.edge.toContinuousMap :=
  (continuous_induced_dom (f := fun z : Link U V ↦ (z.pt, z.edge.toContinuousMap))).snd

lemma cont_ev {z : Z → Link U V} {t : Z → I}
    (hz : Continuous z) (ht : Continuous t) : Continuous fun x ↦ (z x).edge (t x) :=
  (cont_edge.comp hz).eval ht

lemma cont {f : Z → Link U V} (h : Continuous fun z ↦ (f z).pt)
    (e : Continuous fun q : Z × I ↦ (f q.1).edge q.2) : Continuous f :=
  continuous_induced_rng.mpr (h.prodMk (ContinuousMap.continuous_of_continuous_uncurry
    (fun z ↦ (f z).edge.toContinuousMap) e))

def base (U V : C(X,Y)) : C(Link U V,X) := ⟨pt,cont_pt⟩

lemma square {a b c d : Y} {p : Path a b} {q : Path c d} {u : Path a c} {v : Path b d}
    (f : C(I × I, Y)) (hp : ∀ t, f (0,t) = p t) (hq : ∀ t, f (1,t) = q t)
    (hu : ∀ s, f (s,0) = u s) (hv : ∀ s, f (s,1) = v s) :
    (p.trans v).Homotopic (u.trans q) := by
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let A := (Path.refl (0 : I)).prod Path.id
  let B := Path.id.prod (Path.refl (1 : I))
  let C := Path.id.prod (Path.refl (0 : I))
  let D := (Path.refl (1 : I)).prod Path.id
  have h := (SimplyConnectedSpace.paths_homotopic (A.trans B) (C.trans D)).map f
  rw [Path.map_trans, Path.map_trans] at h
  have e₀ : a = f (0,0) := p.source.symm.trans (hp 0).symm
  have e₁ : d = f (1,1) := q.target.symm.trans (hq 1).symm
  have h' := h.pathCast e₀ e₁
  have h₁ : ((A.map f.continuous).trans (B.map f.continuous)).cast e₀ e₁ = p.trans v := by
    ext t
    simp only [Path.cast_coe, Path.trans_apply]
    split
    · exact hp _
    · exact hv _
  have h₂ : ((C.map f.continuous).trans (D.map f.continuous)).cast e₀ e₁ = u.trans q := by
    ext t
    simp only [Path.cast_coe, Path.trans_apply]
    split
    · exact hu _
    · exact hq _
  rwa [h₁, h₂] at h'

lemma compat {a b : Link U V} (p : Path a b) :
    (a.edge.trans ((p.map cont_pt).map V.continuous)).Homotopic
      (((p.map cont_pt).map U.continuous).trans b.edge) := by
  refine square ⟨fun q ↦ (p q.1).edge q.2, cont_ev (p.continuous.comp continuous_fst) continuous_snd⟩ ?_ ?_ ?_ ?_
  · intro t; change (p 0).edge t = _; rw [p.source]
  · intro t; change (p 1).edge t = _; rw [p.target]
  · intro t; exact (p t).edge.source
  · intro t; exact (p t).edge.target

lemma make {a b : Link U V} (p : Path a.pt b.pt)
    (h : (a.edge.trans (p.map V.continuous)).Homotopic
      ((p.map U.continuous).trans b.edge)) :
    ∃ q : Path a b, ∀ t, (q t).pt = p t := by
  obtain ⟨f,h₁,h₂,h₃,h₄⟩ := Square.fill h
  let q : I → Link U V := fun t ↦ ⟨p t,
    ⟨⟨fun s ↦ f (t,s), by fun_prop⟩, h₃ t, h₄ t⟩⟩
  have hq : Continuous q := cont p.continuous f.continuous
  exact ⟨⟨⟨q,hq⟩, ext p.source h₁, ext p.target h₂⟩,fun _ ↦ rfl⟩

lemma lift (a : Link U V) {x : X} (p : Path a.pt x) :
    ∃ b : Link U V, b.pt = x ∧ Joined a b := by
  let u := p.map U.continuous
  let v := p.map V.continuous
  let b : Link U V := ⟨x, u.symm.trans (a.edge.trans v)⟩
  have he : (a.edge.trans v).Homotopic (u.trans b.edge) := by
    apply Path.Homotopic.Quotient.eq.mp
    change _ = Path.Homotopic.Quotient.mk (u.trans (u.symm.trans (a.edge.trans v)))
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨q,_⟩ := make (a := a) (b := b) p he
  exact ⟨b,rfl,⟨q⟩⟩

end Link
end Ternary
end
noncomputable section
namespace Ternary

open scoped unitInterval ContinuousMapZero
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma path_conn {a b : X} {p q : Path a b} : Joined p q ↔ p.Homotopic q := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨⟨⟨fun x ↦ h x.1 x.2, by fun_prop⟩,
      fun t ↦ by change h 0 t = _; rw [h.source]; rfl,
      fun t ↦ by change h 1 t = _; rw [h.target]; rfl⟩,
      fun s t ht ↦ by
        change h s t = p t
        rcases ht with (h0|h1)
        · subst t; simp
        · change t = 1 at h1; subst t; simp⟩⟩
  · rintro ⟨h⟩
    exact ⟨⟨⟨h.eval, Path.continuous_uncurry_iff.mp h.continuous⟩, h.eval_zero, h.eval_one⟩⟩

variable [Zero X] [Zero Y] [Zero Z]
abbrev LP (A : Type) [TopologicalSpace A] [Zero A] := Path (0 : A) 0

scoped instance lpZero : Zero (LP X) := ⟨Path.refl 0⟩

@[simp] lemma zero_at (s : I) : (0 : LP X) s = 0 := rfl

def act (f : C(X,Y)₀) : C(LP X, LP Y)₀ where
  toFun p := (p.map f.continuous).cast (map_zero f).symm (map_zero f).symm
  continuous_toFun := Path.continuous_uncurry_iff.mp (f.continuous.comp continuous_eval)
  map_zero' := Path.ext (funext fun _ ↦ map_zero f)

@[simp] lemma act_apply (f : C(X,Y)₀) (p : LP X) (t : I) :
    act f p t = f (p t) := rfl

abbrev Rel (U V : C(X,Y)₀) := Link (U : C(X,Y)) (V : C(X,Y))

namespace Rel
variable {U V : C(X,Y)₀}

def fib (U V : C(X,Y)₀) : C(LP Y, Rel U V) where
  toFun p := ⟨0, p.cast (map_zero U) (map_zero V)⟩
  continuous_toFun := Link.cont continuous_const continuous_eval

scoped instance relZero (U V : C(X,Y)₀) : Zero (Rel U V) := ⟨fib U V 0⟩

@[simp] lemma fib_pt (U V : C(X,Y)₀) (p : LP Y) : (fib U V p).pt = 0 := rfl
@[simp] lemma fib_edge (U V : C(X,Y)₀) (p : LP Y) (t : I) : (fib U V p).edge t = p t := rfl

lemma as_fib {a : Rel U V} (h : a.pt = 0) : ∃ p, a = fib U V p := by
  refine ⟨a.edge.cast (by rw [h]; exact (map_zero U).symm) (by rw [h]; exact (map_zero V).symm),
    Link.ext h (fun _ ↦ rfl)⟩

lemma reduce (a : Rel U V) (h : Joined a.pt 0) : ∃ p, Joined a (fib U V p) := by
  obtain ⟨b,e,hb⟩ := Link.lift a h.somePath
  obtain ⟨p,rfl⟩ := as_fib (U:=U) (V:=V) e
  exact ⟨p,hb⟩

def proj (U V : C(X,Y)₀) : C(Rel U V,X)₀ := ⟨Link.base _ _, rfl⟩

lemma crit {p q : LP Y} (w : Path (fib U V p) (fib U V q)) :
    (p.trans (act V (w.map Link.cont_pt))).Homotopic
      ((act U (w.map Link.cont_pt)).trans q) := by
  have h := (Link.compat w).pathCast (map_zero U).symm (map_zero V).symm
  exact h

lemma build {p q : LP Y} {w : LP X}
    (h : (p.trans (act V w)).Homotopic ((act U w).trans q)) :
    ∃ r : Path (fib U V p) (fib U V q), ∀ t, (r t).pt = w t :=
  Link.make (a := fib U V p) (b := fib U V q) w (h.pathCast (map_zero U) (map_zero V))

end Rel

end Ternary
end
noncomputable section
namespace Ternary

open scoped unitInterval ContinuousMapZero
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Zero X] [Zero Y] [Zero Z]

namespace Rel
variable {U V : C(X,Y)₀}

/-- 在等化子上取环路相当于在环路上取等化子。 -/
def wind (p : LP (Rel U V)) : Rel (act U) (act V) where
  pt := act (proj U V) p
  edge := {
    toFun s := {
      toFun t := (p t).edge s
      continuous_toFun := Link.cont_ev p.continuous continuous_const
      source' := by rw [p.source]; rfl
      target' := by rw [p.target] <;> rfl }
    continuous_toFun := Path.continuous_uncurry_iff.mp (show Continuous (fun z : I × I ↦ (p z.2).edge z.1) from Link.cont_ev (p.continuous.comp continuous_snd) continuous_fst)
    source' := Path.ext (funext fun t ↦ (p t).edge.source)
    target' := Path.ext (funext fun t ↦ (p t).edge.target) }

lemma wind_cont :
    Continuous (wind : LP (Rel U V) → Rel (act U) (act V)) := by
  refine Link.cont (act (proj U V)).continuous ?_
  apply Path.continuous_uncurry_iff.mp
  change Continuous (fun z : (LP (Rel U V) × I) × I ↦ (z.1.1 z.2).edge z.1.2)
  exact Link.cont_ev (by fun_prop) continuous_fst.snd

def unwind (a : Rel (act U) (act V)) : LP (Rel U V) where
  toFun t := ⟨a.pt t, {
    toFun s := a.edge s t
    continuous_toFun := by fun_prop
    source' := by rw [a.edge.source]; rfl
    target' := by rw [a.edge.target]; rfl }⟩
  continuous_toFun := Link.cont a.pt.continuous
    (show Continuous (fun z : I × I ↦ a.edge z.2 z.1) by fun_prop)
  source' := Link.ext a.pt.source (fun s ↦ (a.edge s).source)
  target' := Link.ext a.pt.target (fun s ↦ (a.edge s).target)

lemma unwind_cont :
    Continuous (unwind : Rel (act U) (act V) → LP (Rel U V)) := by
  apply Path.continuous_uncurry_iff.mp
  refine Link.cont (show Continuous (fun z : Rel (act U) (act V) × I ↦ z.1.pt z.2) from (Link.cont_pt.comp continuous_fst).eval continuous_snd) ?_
  change Continuous (fun z : (Rel (act U) (act V) × I) × I ↦ z.1.1.edge z.2 z.1.2)
  exact (Link.cont_ev continuous_fst.fst continuous_snd).eval continuous_fst.snd

def face (U V : C(X,Y)₀) (w : LP (LP Y)) : LP (Rel U V) :=
  unwind (fib (act U) (act V) w)

@[simp] lemma face_edge (U V : C(X,Y)₀) (w : LP (LP Y)) (s t : I) :
    (face U V w t).edge s = w s t := rfl

lemma reduceLoop (p : LP (Rel U V)) (h : Joined (act (proj U V) p) 0) :
    ∃ w, Joined p (face U V w) := by
  obtain ⟨w,hw⟩ := reduce (wind p) h
  exact ⟨w, hw.map unwind_cont⟩

lemma face_iff {w z : LP (LP Y)} :
    Joined (face U V w) (face U V z) ↔
      ∃ t : LP (LP X), (w.trans (act (act V) t)).Homotopic
        ((act (act U) t).trans z) := by
  constructor
  · intro h
    obtain ⟨p⟩ := h.map wind_cont
    exact ⟨p.map Link.cont_pt, crit (U:=act U) (V:=act V) (p:=w) (q:=z) p⟩
  · rintro ⟨t,ht⟩
    obtain ⟨p,_⟩ := build (U:=act U) (V:=act V) (w:=t) ht
    exact ⟨p.map unwind_cont⟩

end Rel

def swapL (X : Type) [TopologicalSpace X] [Zero X] : C(LP (LP X), LP (LP X))₀ where
  toFun p := {
    toFun s := {
      toFun t := p t s
      continuous_toFun := by fun_prop
      source' := by rw [p.source]; rfl
      target' := by rw [p.target] <;> rfl }
    continuous_toFun := Path.continuous_uncurry_iff.mp (show Continuous (fun z : I × I ↦ p z.2 z.1) by fun_prop)
    source' := Path.ext (funext fun t ↦ (p t).source)
    target' := Path.ext (funext fun t ↦ (p t).target) }
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (LP (LP X) × I) × I ↦ z.1.1 z.2 z.1.2)
    fun_prop
  map_zero' := rfl

@[simp] lemma swapL_apply (w : LP (LP X)) (s t : I) : swapL X w s t = w t s := rfl

/-- 在两个参数方向上拼接。 -/
def cross (p q : LP (LP X)) : LP (LP X) where
  toFun t := (p t).trans (q t)
  continuous_toFun := Path.continuous_trans.comp (p.continuous.prodMk q.continuous)
  source' := by rw [p.source,q.source]; ext t; simp [Path.trans_apply]
  target' := by rw [p.target,q.target]; ext t; simp [Path.trans_apply]

lemma swap_trans (p q : LP (LP X)) :
    swapL X (p.trans q) = cross (swapL X p) (swapL X q) := by
  ext s t
  change p.trans q t s = (swapL X p s).trans (swapL X q s) t
  simp only [Path.trans_apply]
  split <;> rfl

lemma cross_join (p q : LP (LP X)) : Joined (cross p q) (p.trans q) := by
  let f : C(I × I,LP X) := ⟨fun z ↦ (p z.1).trans (q z.2),
    Path.continuous_trans.comp ((p.continuous.comp continuous_fst).prodMk
      (q.continuous.comp continuous_snd))⟩
  let u : Path ((0,0) : I × I) (1,1) := Path.id.prod Path.id
  let v := (Path.id.prod (Path.refl (0:I))).trans ((Path.refl (1:I)).prod Path.id)
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have h₀ : (0 : LP X) = f (0,0) := by
    change _ = (p 0).trans (q 0)
    rw [p.source,q.source]; ext; simp [Path.trans_apply]
  have h₁ : (0 : LP X) = f (1,1) := by
    change _ = (p 1).trans (q 1)
    rw [p.target,q.target]; ext; simp [Path.trans_apply]
  have h := ((SimplyConnectedSpace.paths_homotopic u v).map f).pathCast h₀ h₁
  apply path_conn.mpr
  refine h.trans ?_
  let a : LP (LP X) := cross p 0
  let b : LP (LP X) := cross 0 q
  have h' : (v.map f.continuous).cast h₀ h₁ = a.trans b := by
    apply Path.ext; funext t
    simp only [Path.cast_coe, v, Path.map_trans, Path.trans_apply]
    split
    · change (p _).trans (q 0) = (p _).trans _
      rw [q.source] <;> rfl
    · change (p 1).trans (q _) = Path.trans _ (q _)
      rw [p.target] <;> rfl
  rw [h']
  apply Path.Homotopic.hcomp
  · let h := (HSpace.hmulE (X:=LP X)).toHomotopy
    exact ⟨⟨⟨⟨fun z ↦ h (z.1,p z.2), by fun_prop⟩, fun t ↦ h.apply_zero (p t),
      fun t ↦ h.apply_one (p t)⟩, fun s t ht ↦ by
        have ht' : p t = 0 := by
          rcases ht with rfl|ht
          · exact p.source
          change t = 1 at ht
          rw [ht,p.target]
        change h (s,p t) = (p t).trans 0
        rw [ht']
        exact HSpace.hmulE.2 _ _ rfl⟩⟩
  · let h := (HSpace.eHmul (X:=LP X)).toHomotopy
    exact ⟨⟨⟨⟨fun z ↦ h (z.1,q z.2), by fun_prop⟩, fun t ↦ h.apply_zero (q t),
      fun t ↦ h.apply_one (q t)⟩, fun s t ht ↦ by
        have ht' : q t = 0 := by
          rcases ht with rfl|ht
          · exact q.source
          change t = 1 at ht
          rw [ht,q.target]
        change h (s,q t) = Path.trans 0 (q t)
        rw [ht']
        exact HSpace.eHmul.2 _ _ rfl⟩⟩

end Ternary
end
noncomputable section
namespace Ternary

open scoped unitInterval ContinuousMapZero
variable {X : Type} [TopologicalSpace X] [Zero X]

namespace Turn

def d (u : I) := (1-u.val)^2 + u.val^2
lemma dp (u : I) : 0 < d u := by unfold d; nlinarith [sq_nonneg (u.val-1/2)]

def x (s : I) := 2*s.val-1
def coord (u s t : I) := ((1-u.val)*x s + u.val*x t)/d u
def clip (r : ℝ) : I := Set.projIcc 0 1 zero_le_one ((r+1)/2)
def turn (u s t : I) := clip (coord u s t)

lemma cont {A : Type} [TopologicalSpace A] (a b c : A → I)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun z ↦ turn (a z) (b z) (c z) := by
  unfold turn clip coord
  have hd : Continuous fun z ↦ d (a z) := by unfold d; fun_prop
  have hn : ∀ z, d (a z) ≠ 0 := fun z ↦ (dp _).ne'
  unfold x
  fun_prop (disch := exact hn _)

lemma clip_x (s : I) : clip (x s) = s := by
  unfold clip x
  rw [show (2*s.val-1+1)/2 = s.val by ring, Set.projIcc_val]

@[simp] lemma start (s t : I) : turn 0 s t = s := by simp [turn,coord,d,clip_x]
@[simp] lemma stop (s t : I) : turn 1 s t = t := by simp [turn,coord,d,clip_x]

def side (s : I) := s = 0 ∨ s = 1

lemma bound {a : ℝ} (h : ¬side (clip a)) : -1 < a ∧ a < 1 := by
  constructor
  · by_contra! e
    exact h (.inl (Set.projIcc_of_le_left zero_le_one (by linarith : (a+1)/2 ≤ 0)))
  · by_contra! e
    exact h (.inr (Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ (a+1)/2)))

lemma interior (u : I) (s : I) (h : side s) {a b : ℝ}
    (ha : -1 < a ∧ a < 1) (hb : -1 < b ∧ b < 1)
    (e : (1-u.val)*a + u.val*b = x s) : False := by
  have e1 : (1-u.val)*a + u.val*b ≤ max a b := by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr u.property.2),
      mul_le_mul_of_nonneg_left (le_max_right a b) u.property.1]
  have e2 : min a b ≤ (1-u.val)*a + u.val*b := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr u.property.2),
      mul_le_mul_of_nonneg_left (min_le_right a b) u.property.1]
  rw [e] at e1 e2
  rcases h with rfl|rfl
  · exact (lt_min ha.1 hb.1).not_ge (by simpa [x] using e2)
  · exact (max_lt ha.2 hb.2).not_ge (by change (2:ℝ)*1-1 ≤ max a b at e1; linarith)

lemma boundary (u s t : I) (h : side s ∨ side t) :
    side (turn u s t) ∨ side (turn u t (σ s)) := by
  by_contra! he
  have h₁ := bound he.1
  have h₂ := bound he.2
  have ne := (dp u).ne'
  rcases h with hs|ht
  · apply interior u s hs h₁ (b := -coord u t (σ s)) (by constructor <;> linarith [h₂.1,h₂.2])
    unfold coord x
    rw [unitInterval.coe_symm_eq]
    field_simp
    unfold d; ring
  · apply interior u t ht h₂ h₁
    unfold coord x
    rw [unitInterval.coe_symm_eq]
    field_simp
    unfold d; ring

def spin (p : LP (LP X)) (u s t : I) := p (turn u s t) (turn u t (σ s))
lemma edge (p : LP (LP X)) (u s t : I) (h : side s ∨ side t) : spin p u s t = 0 := by
  unfold spin
  rcases boundary u s t h with (h|h)|(h|h) <;> rw [h] <;> simp

def spinL (p : LP (LP X)) (u : I) : LP (LP X) where
  toFun s := ⟨⟨spin p u s, by unfold spin; have hc := @Turn.cont; fun_prop⟩,
    edge p u s 0 (.inr (.inl rfl)), edge p u s 1 (.inr (.inr rfl))⟩
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (show Continuous (fun z : I × I ↦ spin p u z.1 z.2) by unfold spin; have hc := @Turn.cont; fun_prop)
  source' := Path.ext (funext fun t ↦ edge p u 0 t (.inl (.inl rfl)))
  target' := Path.ext (funext fun t ↦ edge p u 1 t (.inl (.inr rfl)))

lemma rotate (p : LP (LP X)) : Joined p (swapL X p).symm := by
  refine ⟨⟨⟨spinL p, ?_⟩, ?_, ?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (I × I) × I ↦ spin p z.1.1 z.1.2 z.2)
    unfold spin
    have hc := @Turn.cont; fun_prop
  · ext s t
    change spin p 0 s t = _
    simp [spin]
  · ext s t
    change spin p 1 s t = p t (σ s)
    simp [spin]

end Turn

end Ternary
end
noncomputable section
namespace Ternary

open scoped unitInterval ContinuousMapZero
open Ternary.Rel

variable {X : Type} [TopologicalSpace X] [Zero X]

def along {u v : C(X,X)₀} (f : C(X,X)₀) (fu : ∀ x, f (u x) = u (f x))
    (fv : ∀ x, f (v x) = v (f x)) : C(Rel u v, Rel u v)₀ where
  toFun g := ⟨f g.pt, (g.edge.map f.continuous).cast (fu _).symm (fv _).symm⟩
  continuous_toFun := Link.cont (f.continuous.comp Link.cont_pt)
    (f.continuous.comp (Link.cont_ev continuous_fst continuous_snd))
  map_zero' := Link.ext (map_zero f) (fun t ↦ map_zero f)

/-- 两个相交的同伦等化子，及交换它们的映射。 -/
structure Diagram (X : Type) [TopologicalSpace X] [Zero X] where
  u : C(X,X)₀
  v : C(X,X)₀
  s : C(X,X)₀
  t : C(X,X)₀
  j : C(X,X)₀
  su : ∀ x, s (u x) = u (s x)
  sv : ∀ x, s (v x) = v (s x)
  tu : ∀ x, t (u x) = u (t x)
  tv : ∀ x, t (v x) = v (t x)
  ju : ∀ x, j (u x) = s (j x)
  jv : ∀ x, j (v x) = t (j x)
  js : ∀ x, j (s x) = u (j x)
  jt : ∀ x, j (t x) = v (j x)

namespace Diagram

variable (D : Diagram X)

abbrev S := along D.s D.su D.sv
abbrev T := along D.t D.tu D.tv
abbrev Grid := Rel D.S D.T

def quad (a : X) (b c : C(I,X)) (d : C(I × I,X))
    (b0 : b 0 = D.u a) (b1 : b 1 = D.v a)
    (c0 : c 0 = D.s a) (c1 : c 1 = D.t a)
    (du : ∀ t, d (0,t) = D.u (c t)) (dv : ∀ t, d (1,t) = D.v (c t))
    (ds : ∀ s, d (s,0) = D.s (b s)) (dt : ∀ s, d (s,1) = D.t (b s)) :
    D.Grid where
  pt := ⟨a, ⟨b,b0,b1⟩⟩
  edge := {
    toFun t := ⟨c t,⟨⟨fun s ↦ d (s,t),by fun_prop⟩,du t,dv t⟩⟩
    continuous_toFun := Link.cont c.continuous (d.continuous.comp continuous_swap)
    source' := Link.ext c0 ds
    target' := Link.ext c1 dt }

def flip (g : D.Grid) : D.Grid :=
  D.quad (D.j g.pt.pt)
    ⟨fun s ↦ D.j (g.edge s).pt, D.j.continuous.comp (Link.cont_pt.comp g.edge.continuous)⟩
    ⟨fun t ↦ D.j (g.pt.edge t), D.j.continuous.comp g.pt.edge.continuous⟩
    ⟨fun p ↦ D.j ((g.edge p.1).edge p.2), D.j.continuous.comp (Link.cont_ev (g.edge.continuous.comp continuous_fst) continuous_snd)⟩
    (by change D.j (g.edge 0).pt = _; rw [g.edge.source]; exact D.js _)
    (by change D.j (g.edge 1).pt = _; rw [g.edge.target]; exact D.jt _)
    (by change D.j (g.pt.edge 0) = _; rw [g.pt.edge.source]; exact D.ju _)
    (by change D.j (g.pt.edge 1) = _; rw [g.pt.edge.target]; exact D.jv _)
    (fun t ↦ by change D.j ((g.edge 0).edge t) = _; rw [g.edge.source]; exact D.js _)
    (fun t ↦ by change D.j ((g.edge 1).edge t) = _; rw [g.edge.target]; exact D.jt _)
    (fun s ↦ by change D.j ((g.edge s).edge 0) = _; rw [(g.edge s).edge.source]; exact D.ju _)
    (fun s ↦ by change D.j ((g.edge s).edge 1) = _; rw [(g.edge s).edge.target]; exact D.jv _)

lemma flip_cont : Continuous D.flip := by
  apply Link.cont
  · apply Link.cont
    · change Continuous (fun g : D.Grid ↦ D.j g.pt.pt)
      exact D.j.continuous.comp (Link.cont_pt.comp Link.cont_pt)
    · change Continuous (fun p : D.Grid × I ↦ D.j (p.1.edge p.2).pt)
      exact D.j.continuous.comp (Link.cont_pt.comp (Link.cont_ev continuous_fst continuous_snd))
  · apply Link.cont
    · change Continuous (fun p : D.Grid × I ↦ D.j (p.1.pt.edge p.2))
      exact D.j.continuous.comp (Link.cont_ev (Link.cont_pt.comp continuous_fst) continuous_snd)
    · change Continuous (fun p : (D.Grid × I) × I ↦ D.j ((p.1.1.edge p.2).edge p.1.2))
      exact D.j.continuous.comp (Link.cont_ev (Link.cont_ev continuous_fst.fst continuous_snd) continuous_fst.snd)

lemma symm_move {g h : D.Grid} (a : Joined g (D.flip g)) (b : Joined g h) :
    Joined h (D.flip h) := b.symm.trans (a.trans (b.map D.flip_cont))

def cell (w : LP (LP X)) := fib D.S D.T (face D.u D.v w)

lemma flip_cell (w : LP (LP X)) :
    D.flip (D.cell w) = D.cell (act (act D.j) (swapL X w)) := by
  apply Link.ext
  · exact Link.ext (map_zero D.j) (fun _ ↦ map_zero D.j)
  intro t
  exact Link.ext (map_zero D.j) (fun _ ↦ rfl)

end Diagram

end Ternary
end

noncomputable section
namespace Ternary

/- 三次映射望远镜的两个方向。前一层在起点取零。 -/
abbrev Mat (G : Type) := ℕ → ℕ → G
variable {G : Type} [AddCommGroup G]

def rev : Mat G →+ Mat G where
  toFun a i j := a j i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma rev_apply (a : Mat G) (i j : ℕ) : rev a i j = a j i := rfl
@[simp] lemma rev_rev (a : Mat G) : rev (rev a) = a := rfl

def shift : (ℕ → G) →+ (ℕ → G) where
  toFun a i := Nat.casesOn (motive := fun _ ↦ G) i 0 a
  map_zero' := by funext n; cases n <;> rfl
  map_add' a b := by funext n; cases n <;> simp

@[simp] lemma sh0 (a : ℕ → G) : shift a 0 = 0 := rfl
@[simp] lemma sh1 (a : ℕ → G) (i : ℕ) : shift a (i+1) = a i := rfl

def D : (ℕ → G) →+ (ℕ → G) := (3 : ℕ) • AddMonoidHom.id _ - shift

lemma D_apply (a : ℕ → G) (i : ℕ) : D a i = 3 • a i - shift a i := by
  simp [D]

abbrev L : Mat G →+ Mat G := D
def R : Mat G →+ Mat G := rev.comp (L.comp rev)

@[simp] lemma R_apply (a : Mat G) (i j : ℕ) : R a i j = D (a i) j := by
  change D (rev a) j i = _
  simp only [D_apply, Pi.sub_apply, Pi.smul_apply, rev_apply]
  cases j <;> rfl

@[simp] lemma rev_L (a : Mat G) : rev (L a) = R (rev a) := rfl
@[simp] lemma rev_R (a : Mat G) : rev (R a) = L (rev a) := rfl

lemma LR (a : Mat G) : L (R a) = R (L a) := by
  funext i j
  rw [R_apply (L a), L]
  rw [D_apply (R a), D_apply a, map_sub, map_nsmul]
  simp only [Pi.sub_apply, Pi.smul_apply, R_apply]
  cases i <;> simp

lemma LReq (a : Mat G) (h : L a = R a) : a = 0 := by
  have h' (i j : ℕ) : shift a i j = shift (a i) j := by
    have e := congrFun (congrFun h i) j
    rw [R_apply, L, D_apply, D_apply, Pi.sub_apply, Pi.smul_apply] at e
    exact sub_right_inj.mp e
  funext i j
  induction i generalizing j with
  | zero => exact (h' 0 (j+1)).symm
  | succ i ih => exact (h' (i+1) (j+1)).symm.trans (ih _)

open Finset
def diag : Mat G →+ (ℕ → G) where
  toFun f n := ∑ p ∈ antidiagonal n, f p.1 p.2
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [sum_add_distrib]

@[simp] lemma diag_rev (f : Mat G) : diag (rev f) = diag f := by
  funext n
  exact Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun p ↦ f p.1 p.2)

lemma diag_shift (f : Mat G) : diag (shift f) = shift (diag f) := by
  funext n
  cases n with
  | zero => simp [diag]
  | succ n =>
    rw [sh1]
    change (∑ p ∈ antidiagonal (n+1), shift f p.1 p.2) = _
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [diag]

@[simp] lemma diag_L (f : Mat G) : diag (L f) = D (diag f) := by
  change diag (3 • f - shift f) = 3 • diag f - shift (diag f)
  rw [map_sub, map_nsmul, diag_shift]

@[simp] lemma diag_R (f : Mat G) : diag (R f) = D (diag f) := by
  change diag (rev (L (rev f))) = _
  rw [diag_rev, diag_L, diag_rev]

def prim (f : Mat G) : Mat G
  | 0, j => f 0 (j+1)
  | i+1, j => f (i+1) (j+1) + prim f i (j+1)

lemma diag_injective_edge (f : Mat G) (h : diag f = 0)
    (he : ∀ i j, f i (j+1) = 0) : f = 0 := by
  funext i j
  cases j with
  | succ j => exact he i j
  | zero =>
    have hh := congrFun h i
    change (∑ p ∈ antidiagonal i, f p.1 p.2) = 0 at hh
    cases i with
    | zero => simpa using hh
    | succ i => rw [Finset.Nat.sum_antidiagonal_succ'] at hh; simpa [he] using hh

lemma diag_exact (f : Mat G) (h : diag f = 0) : ∃ t, L t - R t = f := by
  refine ⟨prim f, sub_eq_zero.mp (diag_injective_edge _ (by simp [h]) ?_)⟩
  intro i j
  simp only [Pi.sub_apply, R_apply, L, D_apply, Pi.smul_apply, sh1]
  cases i <;> simp only [sh0, sh1, Pi.zero_apply, prim] <;> abel

lemma ker_no_two (s : ℕ → G) (h : D s = 0) (h' : s + s = 0) : s = 0 := by
  have hd : shift s = s := by
    change 3 • s - shift s = 0 at h
    rw [← sub_eq_zero.mp h, show (3 : ℕ) = 2+1 by rfl, add_smul, two_smul, h', zero_add, one_smul]
  funext i
  induction i with
  | zero => exact (congrFun hd 0).symm
  | succ i ih => exact (congrFun hd (i+1)).symm.trans ih

/-- 反对称的三维障碍可由改变二维填充消去。 -/
theorem mid (b c : Mat G) (h : R b = L c)
    (t : Mat G) (hb : b + L t = rev c) (hc : c + R t = rev b) :
    ∃ x, b + L x = 0 ∧ c + R x = 0 := by
  have hs : diag (c-b) = 0 := by
    apply ker_no_two
    · simpa [sub_eq_zero] using congrArg diag h.symm
    · have h₁ := congrArg diag hb
      have h₂ := congrArg diag hc
      simp only [map_add, diag_L, diag_R, diag_rev] at h₁ h₂
      rw [map_sub]
      abel_nf
      grind
  obtain ⟨x, hx⟩ := diag_exact _ hs
  have he : b + L x = c + R x := by rw [← sub_add_cancel (L x) (R x), hx]; abel
  have hz := LReq (b + L x) (by
    conv_lhs => rw [he]
    rw [map_add, map_add, LR, h])
  exact ⟨x, hz, he ▸ hz⟩

def halfAux (f : ℕ → G) : ℕ → G
  | 0 => f 0
  | i+1 => f (i+1) + halfAux f i

lemma lift_half (s t : ℕ → G) (h : s + s = D t) : ∃ u, s = D u := by
  let u := halfAux (s-t)
  have hu : u = s - t + shift u := by
    funext i
    cases i <;> simp [u, halfAux]
  have ht : u + u = t := by
    have hh : u + u - t = shift (u + u - t) := by
      change s + s = 3 • t - shift t at h
      rw [map_sub, map_add]
      calc
        u + u - t = (s + s) - (t + t + t) + (shift u + shift u) := by
          conv_lhs => rw [hu]
          abel
        _ = _ := by rw [h]; abel
    apply sub_eq_zero.mp
    funext i
    induction i with
    | zero => exact congrFun hh 0
    | succ i ih => exact (congrFun hh (i+1)).trans ih
  refine ⟨u, ?_⟩
  change s = 3 • u - shift u
  rw [← ht] at hu
  calc
    s = u - (s - (u+u) + shift u) + s := by rw [← hu]; abel
    _ = _ := by abel

lemma diag_surj (u : ℕ → G) : ∃ a : Mat G, diag a = u := by
  refine ⟨fun i j ↦ if j = 0 then u i else 0, ?_⟩
  funext n
  change (∑ p ∈ antidiagonal n, if p.2 = 0 then u p.1 else 0) = u n
  cases n with
  | zero => simp
  | succ n => rw [Finset.Nat.sum_antidiagonal_succ']; simp

/-- 四维障碍的转置既反号又同类，余核中没有二挠元。 -/
theorem top (w b c : Mat G) (h : w + R b = L c + -rev w) :
    ∃ x y, w + R x = L y := by
  have e := congrArg diag h
  simp only [map_add, map_neg, diag_R, diag_L, diag_rev] at e
  have he : diag w + diag w = D (diag c - diag b) := by
    rw [map_sub]; grind
  obtain ⟨u, hu⟩ := lift_half _ _ he
  obtain ⟨a, ha⟩ := diag_surj u
  obtain ⟨t, ht⟩ := diag_exact (w - L a) (by rw [map_sub, diag_L, ha, ← hu, sub_self])
  refine ⟨t, t + a, ?_⟩
  rw [map_add, ← sub_add_cancel w (L a), ← ht]
  abel

end Ternary
end
noncomputable section
namespace Ternary

open scoped unitInterval ContinuousMapZero
open Ternary.Rel
variable {X : Type} [TopologicalSpace X] [Zero X]
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

structure Test (X : Type) [TopologicalSpace X] [Zero X] (G : Type) [AddCommGroup G] where
  k : X → Mat G
  onto : Function.Surjective k
  complete : ∀ {x y}, k x = k y ↔ Joined x y
  zero : k 0 = 0

structure TestL (X : Type) [TopologicalSpace X] [Zero X] (G : Type) [AddCommGroup G]
    extends Test (LP X) G where
  add : ∀ p q : LP X, k (p.trans q) = k p + k q

lemma TestL.eq (F : TestL X A) {p q : LP X} : F.k p = F.k q ↔ p.Homotopic q :=
  F.complete.trans path_conn

lemma TestL.neg (F : TestL X A) (p : LP X) : F.k p.symm = -F.k p := by
  have h : F.k (p.trans p.symm) = F.k 0 := F.eq.mpr (Path.Homotopic.trans_symm p)
  rw [F.add, F.zero] at h
  exact neg_eq_of_add_eq_zero_right h |>.symm

lemma TestL.swap (F : TestL (LP X) A) (p : LP (LP X)) :
    F.k (swapL X p) = -F.k p := by
  have h := F.complete.mpr (Turn.rotate p)
  rw [F.neg] at h
  rw [h,neg_neg]

namespace Diagram
variable (D : Diagram X)

structure Reads (K : Test X A) (F : TestL X B) (H : TestL (LP X) C) : Prop where
  L₀ : ∀ x, K.k (D.v x) - K.k (D.u x) = L (K.k x)
  R₀ : ∀ x, K.k (D.t x) - K.k (D.s x) = R (K.k x)
  L₁ : ∀ x, F.k (act D.v x) - F.k (act D.u x) = L (F.k x)
  R₁ : ∀ x, F.k (act D.t x) - F.k (act D.s x) = R (F.k x)
  J₁ : ∀ x, F.k (act D.j x) = rev (F.k x)
  L₂ : ∀ x, H.k (act (act D.v) x) - H.k (act (act D.u) x) = L (H.k x)
  R₂ : ∀ x, H.k (act (act D.t) x) - H.k (act (act D.s) x) = R (H.k x)
  J₂ : ∀ x, H.k (act (act D.j) x) = rev (H.k x)

variable {D} {K : Test X A} {F : TestL X B} {H : TestL (LP X) C}
variable (r : D.Reads K F H)
include r

lemma base_zero (g : D.Grid) : Joined g.pt.pt 0 := by
  apply K.complete.mp
  rw [K.zero]
  apply LReq
  rw [← r.L₀, ← r.R₀]
  have e₁ : K.k (D.u g.pt.pt) = K.k (D.v g.pt.pt) := K.complete.mpr ⟨g.pt.edge⟩
  have e₂ : K.k (D.s g.pt.pt) = K.k (D.t g.pt.pt) :=
    K.complete.mpr ⟨g.edge.map Link.cont_pt⟩
  rw [e₁,e₂,sub_self,sub_self]

lemma crit₁ {p q : LP X} (w : Path (fib D.u D.v p) (fib D.u D.v q)) :
    F.k p + L (F.k (w.map Link.cont_pt)) = F.k q := by
  have h := F.eq.mpr (crit (U:=D.u) (V:=D.v) (p:=p) (q:=q) w)
  rw [F.add, F.add] at h
  erw [← r.L₁]
  exact (by rw [← add_sub_assoc, h]; abel)

lemma crit₂ {p q : LP (LP X)} :
    Joined (face D.u D.v p) (face D.u D.v q) ↔
      ∃ x, H.k p + L x = H.k q := by
  rw [face_iff]
  constructor
  · rintro ⟨t,ht⟩
    rw [← H.eq, H.add, H.add] at ht
    exact ⟨H.k t, by rw [← r.L₂, ← add_sub_assoc, ht]; abel⟩
  · rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := H.onto x
    rw [← r.L₂, ← add_sub_assoc] at hx
    exact ⟨t, H.eq.mp (by rw [H.add,H.add, sub_eq_iff_eq_add.mp hx, add_comm (H.k q)])⟩

omit r in
lemma face_trans (D : Diagram X) (p q : LP (LP X)) :
    Joined ((face D.u D.v p).trans (face D.u D.v q)) (face D.u D.v (p.trans q)) := by
  have he : (face D.u D.v p).trans (face D.u D.v q) = face D.u D.v (cross p q) := by
    apply Path.ext
    funext t
    apply Link.ext
    · rw [Path.trans_apply]; split <;> rfl
    intro s
    have hf : Continuous fun a : Rel D.u D.v ↦ a.edge s :=
      Link.cont_ev continuous_id continuous_const
    exact congrArg (fun γ ↦ γ t) ((face D.u D.v p).map_trans (face D.u D.v q) hf)
  rw [he]
  exact ((cross_join p q).map (fib (act D.u) (act D.v)).continuous).map unwind_cont

lemma reduce_proj (p : LP (Rel D.u D.v))
    (h : F.k (act D.t (act (proj D.u D.v) p)) = F.k (act D.s (act (proj D.u D.v) p))) :
    ∃ w, Joined p (face D.u D.v w) := by
  apply reduceLoop
  apply F.complete.mp
  rw [F.zero]
  have h₁ := crit₁ r (p:=0) (q:=0) p
  rw [F.zero, zero_add] at h₁
  apply LReq
  change L (F.k (act (proj D.u D.v) p)) = 0 at h₁
  rw [h₁, ← r.R₁, h, sub_self]

lemma cell_iff {p q : LP (LP X)} :
    Joined (D.cell p) (D.cell q) ↔
      ∃ x y, H.k p + R x = L y + H.k q := by
  have comp (a : LP (Rel D.u D.v)) (w : LP (LP X))
      (h : Joined a (face D.u D.v w)) :
      (face D.u D.v p |>.trans (act D.T a)).Homotopic
        ((act D.S a).trans (face D.u D.v q)) ↔
      ∃ y, H.k p + R (H.k w) = L y + H.k q := by
    have ha := path_conn.mp (h.map (act D.T).continuous)
    have hb := path_conn.mp (h.map (act D.S).continuous)
    have eT : (act D.T) (face D.u D.v w) = face D.u D.v (act (act D.t) w) :=
      Path.ext (funext fun _ ↦ Link.ext (map_zero D.t) (fun _ ↦ rfl))
    have eS : (act D.S) (face D.u D.v w) = face D.u D.v (act (act D.s) w) :=
      Path.ext (funext fun _ ↦ Link.ext (map_zero D.s) (fun _ ↦ rfl))
    change (act D.T a).Homotopic (act D.T (face D.u D.v w)) at ha
    change (act D.S a).Homotopic (act D.S (face D.u D.v w)) at hb
    rw [eT] at ha
    rw [eS] at hb
    have ha' : Joined ((face D.u D.v p).trans (act D.T a))
        (face D.u D.v (p.trans (act (act D.t) w))) :=
      (path_conn.mpr ((Path.Homotopic.refl _).hcomp ha)).trans (face_trans D p _)
    have hb' : Joined ((act D.S a).trans (face D.u D.v q))
        (face D.u D.v ((act (act D.s) w).trans q)) :=
      (path_conn.mpr (hb.hcomp (.refl _))).trans (face_trans D _ q)
    rw [← path_conn, show Joined _ _ ↔ Joined (face D.u D.v (p.trans (act (act D.t) w)))
        (face D.u D.v ((act (act D.s) w).trans q)) from
      ⟨fun e ↦ ha'.symm.trans (e.trans hb'), fun e ↦ ha'.trans (e.trans hb'.symm)⟩,
      crit₂ r, H.add, H.add, ← r.R₂]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨-y, ?_⟩
      rw [map_neg]
      grind
    · rintro ⟨y,hy⟩
      refine ⟨-y, ?_⟩
      rw [map_neg]
      grind
  constructor
  · rintro ⟨e⟩
    have hc := crit (U:=D.S) (V:=D.T) (p:=face D.u D.v p) (q:=face D.u D.v q) e
    let a : LP (Rel D.u D.v) := e.map Link.cont_pt
    have he := hc.map (proj D.u D.v).toContinuousMap
    rw [Path.map_trans, Path.map_trans] at he
    have he' : ((0 : LP X).trans (act D.t (act (proj D.u D.v) a))).Homotopic
        ((act D.s (act (proj D.u D.v) a)).trans 0) := he
    rw [← F.eq, F.add, F.add, F.zero, zero_add, add_zero] at he'
    obtain ⟨w,hw⟩ := reduce_proj r a he'
    exact ⟨H.k w,(comp a w hw).mp hc⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := H.onto x
    obtain ⟨p',_⟩ := build (U:=D.S) (V:=D.T) (w:=face D.u D.v w)
      ((comp _ w (Joined.refl _)).mpr hx)
    exact ⟨p'⟩

lemma cell_zero (p : LP (LP X)) (h : Joined (D.cell p) (D.flip (D.cell p))) :
    Joined (D.cell p) 0 := by
  rw [D.flip_cell, cell_iff r, r.J₂, H.swap, map_neg] at h
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨a,b,e⟩ := top _ x y hxy
  exact (cell_iff r (p:=p) (q:=0)).mpr ⟨a,b,by rw [H.zero,add_zero,e]⟩

end Diagram
end Ternary
end
noncomputable section
namespace Ternary.Diagram

open scoped unitInterval ContinuousMapZero
open Ternary.Rel
variable {X : Type} [TopologicalSpace X] [Zero X]
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {D : Diagram X} {K : Test X A} {F : TestL X B} {H : TestL (LP X) C}

def row (g : D.Grid) (e : g.pt.pt = 0) : LP X :=
  g.pt.edge.cast (by rw [e]; exact (map_zero D.u).symm)
    (by rw [e]; exact (map_zero D.v).symm)

def col (g : D.Grid) (e : g.pt.pt = 0) : LP X :=
  (g.edge.map Link.cont_pt).cast
    (by change 0 = D.s g.pt.pt; rw [e,map_zero])
    (by change 0 = D.t g.pt.pt; rw [e,map_zero])

def track {g h : D.Grid} (a : g.pt.pt = 0) (b : h.pt.pt = 0) (p : Path g h) : LP X :=
  ((p.map Link.cont_pt).map Link.cont_pt).cast a.symm b.symm

variable (r : D.Reads K F H)
include r

lemma cocycle (g : D.Grid) (a : g.pt.pt = 0) : R (F.k (row g a)) = L (F.k (col g a)) := by
  have h : ((act D.s (row g a)).trans (act D.v (col g a))).Homotopic
      ((act D.u (col g a)).trans (act D.t (row g a))) := by
    apply Link.square ⟨fun z ↦ (g.edge z.1).edge z.2,Link.cont_ev (g.edge.continuous.comp continuous_fst) continuous_snd⟩
    · intro t; change (g.edge 0).edge t = _; rw [g.edge.source]; rfl
    · intro t; change (g.edge 1).edge t = _; rw [g.edge.target]; rfl
    · intro t; exact (g.edge t).edge.source
    · intro t; exact (g.edge t).edge.target
  rw [← F.eq,F.add,F.add] at h
  rw [← r.R₁,← r.L₁]
  grind

lemma trace_eq {g h : D.Grid} (a : g.pt.pt = 0) (b : h.pt.pt = 0) (p : Path g h) :
    F.k (row g a) + L (F.k (track a b p)) = F.k (row h b) ∧
    F.k (col g a) + R (F.k (track a b p)) = F.k (col h b) := by
  constructor
  · have e : ((row g a).trans (act D.v (track a b p))).Homotopic
        ((act D.u (track a b p)).trans (row h b)) := by
      apply Link.square ⟨fun z ↦ (p z.1).pt.edge z.2, Link.cont_ev (Link.cont_pt.comp (p.continuous.comp continuous_fst)) continuous_snd⟩
      · intro t; change (p 0).pt.edge t = _; rw [p.source]; rfl
      · intro t; change (p 1).pt.edge t = _; rw [p.target]; rfl
      · intro t; exact (p t).pt.edge.source
      · intro t; exact (p t).pt.edge.target
    rw [← F.eq,F.add,F.add] at e
    rw [← r.L₁, ← add_sub_assoc, e]; abel
  · have e : ((col g a).trans (act D.t (track a b p))).Homotopic
        ((act D.s (track a b p)).trans (col h b)) := by
      apply Link.square ⟨fun z ↦ ((p z.1).edge z.2).pt, Link.cont_pt.comp (Link.cont_ev (p.continuous.comp continuous_fst) continuous_snd)⟩
      · intro t; change ((p 0).edge t).pt = _; rw [p.source]; rfl
      · intro t; change ((p 1).edge t).pt = _; rw [p.target]; rfl
      · intro t; change ((p t).edge 0).pt = _; rw [(p t).edge.source]; rfl
      · intro t; change ((p t).edge 1).pt = _; rw [(p t).edge.target]; rfl
    rw [← F.eq,F.add,F.add] at e
    rw [← r.R₁, ← add_sub_assoc, e]; abel

lemma move_row (g : D.Grid) (a : g.pt.pt = 0) (v : LP X)
    (h : F.k (row g a) + L (F.k v) = 0) :
    ∃ (p : LP (Rel D.u D.v)) (e : Path g (fib D.S D.T p)),
      track a rfl e = v := by
  have ht : ((row g a).trans (act D.v v)).Homotopic ((act D.u v).trans 0) := by
    rw [← F.eq,F.add,F.add,F.zero,add_zero]
    rw [← r.L₁,← add_sub_assoc] at h
    exact sub_eq_zero.mp h
  obtain ⟨p,hp⟩ := build (U:=D.u) (V:=D.v) (p:=row g a) (q:=0) (w:=v) ht
  have eg : g.pt = fib D.u D.v (row g a) := Link.ext a (fun _ ↦ rfl)
  let u : Path g.pt (0 : Rel D.u D.v) := p.cast eg rfl
  let x := u.map D.S.continuous
  let y := u.map D.T.continuous
  let z : D.Grid := ⟨0,x.symm.trans (g.edge.trans y)⟩
  have he : (g.edge.trans y).Homotopic (x.trans z.edge) := by
    apply Path.Homotopic.Quotient.eq.mp
    change _ = Path.Homotopic.Quotient.mk (x.trans (x.symm.trans (g.edge.trans y)))
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨w,hw⟩ := Link.make (a:=g) (b:=z) u he
  obtain ⟨q,hq⟩ := as_fib (a:=z) (U:=D.S) (V:=D.T) rfl
  refine ⟨q, w.cast rfl hq.symm, Path.ext (funext fun t ↦ ?_)⟩
  exact (congrArg Link.pt (hw t)).trans (hp t)

lemma middle_zero (g : D.Grid) (a : g.pt.pt = 0) (h : Joined g (D.flip g)) :
    Joined g 0 := by
  have b : (D.flip g).pt.pt = 0 := by change D.j g.pt.pt = 0; rw [a, map_zero]
  obtain ⟨p⟩ := h
  obtain ⟨h₁,h₂⟩ := trace_eq r a b p
  have k₁ : row (D.flip g) b = act D.j (col g a) := rfl
  have k₂ : col (D.flip g) b = act D.j (row g a) := rfl
  rw [k₁, r.J₁] at h₁
  rw [k₂, r.J₁] at h₂
  obtain ⟨x,hx,hx'⟩ := mid _ _ (cocycle r g a) _ h₁ h₂
  obtain ⟨v,rfl⟩ := F.onto x
  obtain ⟨q,e,he⟩ := move_row r g a v hx
  have hz := (trace_eq r a rfl e).2
  rw [he, hx'] at hz
  have hz' : Joined (act (proj D.u D.v) q) 0 :=
    F.complete.mp (hz.symm.trans F.zero.symm)
  obtain ⟨w,hw⟩ := reduceLoop q hz'
  have hc : Joined g (D.cell w) := (show Joined g (fib D.S D.T q) from ⟨e⟩).trans (hw.map (fib D.S D.T).continuous)
  exact hc.trans (cell_zero r w (D.symm_move ⟨p⟩ hc))

lemma grid_zero (g : D.Grid) (h : Joined g (D.flip g)) : Joined g 0 := by
  obtain ⟨b,hb⟩ := reduce (U:=D.u) (V:=D.v) g.pt (base_zero r g)
  obtain ⟨y,hy,he⟩ := Link.lift g hb.somePath
  exact he.trans (middle_zero r y (by rw [hy]; rfl) (D.symm_move h he))

end Ternary.Diagram
end
noncomputable section
namespace Ternary

open scoped unitInterval ContinuousMapZero

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Zero X] [Zero Y]

lemma commuteL (p q : LP (LP X)) : (p.trans q).Homotopic (q.trans p) := by
  let f : C(I × I, LP X) :=
    ⟨fun z ↦ (p z.1).trans (q z.2), by fun_prop⟩
  have a : ((cross 0 q).trans (cross p 0)).Homotopic ((cross p 0).trans (cross 0 q)) := by
    refine Link.square f ?_ ?_ ?_ ?_
    · intro t; change (p 0).trans (q t) = _; rw [p.source]; rfl
    · intro t; change (p 1).trans (q t) = _; rw [p.target]; rfl
    · intro t; change (p t).trans (q 0) = _; rw [q.source]; rfl
    · intro t; change (p t).trans (q 1) = _; rw [q.target]; rfl
  have b := (path_conn.mp (cross_join p 0)).trans (Path.Homotopic.trans_refl p)
  have c := (path_conn.mp (cross_join 0 q)).trans (Path.Homotopic.refl_trans q)
  exact (b.symm.hcomp c.symm).trans (a.symm.trans (c.hcomp b))

abbrev Gr (X : Type) [TopologicalSpace X] [Zero X] :=
  Additive (FundamentalGroup (LP X) 0)

def val (p : LP (LP X)) : Gr X := Additive.ofMul (FundamentalGroup.fromPath (.mk p))

lemma val_eq {p q : LP (LP X)} : val p = val q ↔ Joined p q := by
  rw [path_conn, ← Path.Homotopic.Quotient.eq]
  exact Iff.rfl

lemma val_surj : Function.Surjective (val (X:=X)) := by
  intro a
  obtain ⟨p,h⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.toMul)
  exact ⟨p, congrArg (fun x ↦ Additive.ofMul (FundamentalGroup.fromPath x)) h⟩

scoped instance grAddCommGroup (X : Type) [TopologicalSpace X] [Zero X] : AddCommGroup (Gr X) :=
  { (inferInstance : AddGroup (Gr X)) with
    add_comm := by
      intro a b
      obtain ⟨p,rfl⟩ := val_surj a
      obtain ⟨q,rfl⟩ := val_surj b
      exact val_eq.mpr (path_conn.mpr (commuteL q p)) }

lemma val_trans (p q : LP (LP X)) : val (p.trans q) = val p + val q :=
  (add_comm (val p) (val q)).symm

@[simp] lemma val_zero : val (0 : LP (LP X)) = 0 := rfl

@[simp] lemma val_swap (p : LP (LP X)) : val (swapL X p) = -val p := by
  have a := val_eq.mpr (Turn.rotate p)
  change val p = -val (swapL X p) at a
  exact neg_eq_iff_eq_neg.mp a.symm

@[simp] lemma val_cross (p q : LP (LP X)) : val (cross p q) = val p + val q :=
  (val_eq.mpr (cross_join p q)).trans (val_trans _ _)

end Ternary
end
noncomputable section
namespace Ternary
open scoped unitInterval ContinuousMapZero
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Zero X] [Zero Y]

def back (X : Type) [TopologicalSpace X] [Zero X] : C(LP X,LP X)₀ :=
  ⟨⟨Path.symm,Path.continuous_symm⟩,rfl⟩

lemma val_back (p : LP (LP X)) : val (act (back X) p) = -val p := by
  have e : swapL X (act (back X) p) = (swapL X p).symm := rfl
  have h : val (swapL X (act (back X) p)) = -val (swapL X p) := rfl
  rw [val_swap, val_swap, neg_inj] at h
  exact h

def rot (u : I) : C(LP (LP X),LP (LP X))₀ where
  toFun p := Turn.spinL p u
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (LP (LP X) × I) × I ↦ Turn.spin z.1.1 u z.1.2 z.2
    unfold Turn.spin; have hc := @Turn.cont; fun_prop
  map_zero' := rfl

lemma rot0 : rot (X:=X) 0 = ⟨ContinuousMap.id _,rfl⟩ := by
  ext p s t
  change Turn.spin p 0 s t = p s t
  simp [Turn.spin]

lemma rot1 : rot (X:=X) 1 = (back (LP X)).comp (swapL X) := by
  ext p s t
  change Turn.spin p 1 s t = p t (σ s)
  simp [Turn.spin]

lemma controt {Z : Type} [TopologicalSpace Z] {f : Z → I} {g : Z → LP (LP X)}
    (a : Continuous f) (b : Continuous g) : Continuous fun z ↦ rot (f z) (g z) := by
  apply Path.continuous_uncurry_iff.mp
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun z : (Z × I) × I ↦ Turn.spin (g z.1.1) (f z.1.1) z.1.2 z.2
  unfold Turn.spin; have hc := @Turn.cont; fun_prop

lemma sw2 (p : LP (LP (LP X))) : val (act (swapL X) p) = - val p := by
  have h : Joined p (act (back (LP X)) (act (swapL X) p)) := by
    refine ⟨⟨⟨fun t ↦ act (rot t) p, ?_⟩, ?_, ?_⟩⟩
    · apply Path.continuous_uncurry_iff.mp
      change Continuous (fun z : I × I ↦ rot z.1 (p z.2))
      exact controt continuous_fst (p.continuous.comp continuous_snd)
    · change act (rot 0) p = _; rw [rot0]; rfl
    · change act (rot 1) p = _; rw [rot1]; rfl
  have e := val_eq.mpr h
  rw [val_back] at e
  exact neg_eq_iff_eq_neg.mp e.symm

lemma val_b3 (p : LP (LP (LP X))) :
    val (act (act (back X)) p) = - val p := by
  have e : val (act (swapL X) (act (act (back X)) p)) =
      val (act (back (LP X)) (act (swapL X) p)) := rfl
  rw [sw2, val_back, sw2, neg_inj] at e
  exact e

lemma sw3 (p : LP (LP (LP (LP X)))) : val (act (act (swapL X)) p) = - val p := by
  have h : Joined p (act (act (back (LP X))) (act (act (swapL X)) p)) := by
    refine ⟨⟨⟨fun t ↦ act (act (rot t)) p, ?_⟩, ?_, ?_⟩⟩
    · apply Path.continuous_uncurry_iff.mp
      apply Path.continuous_uncurry_iff.mp
      change Continuous (fun z : (I × I) × I ↦ rot z.1.1 (p z.1.2 z.2))
      exact controt continuous_fst.fst (by fun_prop)
    · change act (act (rot 0)) p = _; rw [rot0]; rfl
    · change act (act (rot 1)) p = _; rw [rot1]; rfl
  have e := val_eq.mpr h
  rw [val_b3] at e
  exact neg_eq_iff_eq_neg.mp e.symm

abbrev Box (X : Type) [TopologicalSpace X] [Zero X] := LP (LP (LP X))
abbrev Table (X : Type) [TopologicalSpace X] [Zero X] := Mat (Box X)

def roll (X : Type) [TopologicalSpace X] [Zero X] : C(LP (Box X), Box (LP X))₀ :=
  (act (act (swapL X))).comp ((act (swapL (LP X))).comp (swapL (LP (LP X))))

def unroll (X : Type) [TopologicalSpace X] [Zero X] : C(Box (LP X), LP (Box X))₀ :=
  (swapL (LP (LP X))).comp ((act (swapL (LP X))).comp (act (act (swapL X))))

lemma val_roll (p : LP (Box X)) : val (roll X p) = -val p := by
  simp only [roll,ContinuousMapZero.comp_apply,sw3,sw2,val_swap,neg_neg]

def ev (i j : ℕ) : C(Table X,Box X)₀ :=
  ⟨⟨fun f ↦ f i j,by fun_prop⟩,rfl⟩

def push (X : Type) [TopologicalSpace X] [Zero X] : C(LP (Table X), Table (LP X))₀ where
  toFun p i j := roll X (act (ev i j) p)
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (roll X).continuous.comp (act (ev i j)).continuous
  map_zero' := rfl

def pop (X : Type) [TopologicalSpace X] [Zero X] : C(Table (LP X), LP (Table X))₀ where
  toFun a := {
    toFun t i j := unroll X (a i j) t
    continuous_toFun := by fun_prop
    source' := funext fun i ↦ funext fun j ↦ (unroll X (a i j)).source
    target' := funext fun i ↦ funext fun j ↦ (unroll X (a i j)).target }
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (show Continuous fun z : Table (LP X) × I ↦ fun i j ↦ unroll X (z.1 i j) z.2 by fun_prop)
  map_zero' := rfl

lemma push_pop (a : Table (LP X)) : push X (pop X a) = a := rfl
lemma pop_push (p : LP (Table X)) : pop X (push X p) = p := rfl

def test (X : Type) [TopologicalSpace X] [Zero X] : Test (Table X) (Gr (LP X)) where
  k a i j := val (a i j)
  onto f := by
    choose a ha using fun i j ↦ val_surj (f i j)
    exact ⟨a,funext fun i ↦ funext (ha i)⟩
  complete {a b} := by
    constructor
    · intro e
      have h (i j : ℕ) : Joined (a i j) (b i j) :=
        val_eq.mp (congrFun (congrFun e i) j)
      exact ⟨⟨⟨fun t i j ↦ (h i j).somePath t, continuous_pi fun i ↦ continuous_pi fun j ↦
        (h i j).somePath.continuous⟩, funext fun i ↦ funext fun j ↦ (h i j).somePath.source,
          funext fun i ↦ funext fun j ↦ (h i j).somePath.target⟩⟩
    · intro h
      exact funext fun i ↦ funext fun j ↦ val_eq.mpr (h.map (ev i j).continuous)
  zero := rfl

def test' (X : Type) [TopologicalSpace X] [Zero X] : TestL (Table X) (Gr (LP (LP X))) where
  k p := (test (LP X)).k (push X p)
  onto := (test (LP X)).onto.comp (Function.RightInverse.surjective (push_pop (X:=X)))
  complete {p q} := (test (LP X)).complete.trans
    ⟨fun h ↦ h.map (pop X).continuous, fun h ↦ h.map (push X).continuous⟩
  zero := rfl
  add p q := by
    funext i j
    change val (roll X (act (ev i j) (p.trans q))) =
      val (roll X (act (ev i j) p)) + val (roll X (act (ev i j) q))
    have e : act (ev i j) (p.trans q) =
        (act (ev i j) p).trans (act (ev i j) q) := p.map_trans q (ev i j).continuous
    rw [val_roll, val_roll, val_roll, e, val_trans, neg_add]

def test'' (X : Type) [TopologicalSpace X] [Zero X] :
    TestL (LP (Table X)) (Gr (LP (LP (LP X)))) where
  k p := (test' (LP X)).k (act (push X) p)
  onto := (test' (LP X)).onto.comp
    (show Function.Surjective (act (push X)) from fun p ↦ ⟨act (pop X) p,rfl⟩)
  complete {p q} := (test' (LP X)).complete.trans
    ⟨fun h ↦ h.map (act (pop X)).continuous, fun h ↦ h.map (act (push X)).continuous⟩
  zero := rfl
  add p q := by
    have e : act (push X) (p.trans q) =
        (act (push X) p).trans (act (push X) q) := p.map_trans q (push X).continuous
    rw [e, (test' (LP X)).add]

end Ternary
end
noncomputable section
namespace Ternary
open scoped unitInterval ContinuousMapZero

variable {X : Type} [TopologicalSpace X] [Zero X]

def tri (p : LP X) : LP X := p.trans (p.trans p)
lemma tri_cont : Continuous (tri (X:=X)) :=
  Path.continuous_trans.comp (continuous_id.prodMk
    (Path.continuous_trans.comp (continuous_id.prodMk continuous_id)))

@[simp] lemma tri_zero : tri (0 : LP X) = 0 := by
  unfold tri
  exact (congrArg (Path.trans (0 : LP X)) Path.refl_trans_refl).trans Path.refl_trans_refl

def times3 (X : Type) [TopologicalSpace X] [Zero X] : C(LP X,LP X)₀ := ⟨⟨tri,tri_cont⟩,tri_zero⟩

/-- 同一个参数函数同时给出各条环路的三次拼接。 -/
lemma exists_fold (t : I) : ∃ s : I, ∀ (Y : Type) [TopologicalSpace Y] [Zero Y]
    (p : LP Y), tri p t = p s := by
  obtain ⟨v,h|h⟩ : ∃ v, t = TopologyByExample.PresentationMoves.early v ∨
      t = TopologyByExample.PresentationMoves.late v := by
    rcases le_total t.val (1 / 2) with h|h
    · exact ⟨⟨2*t.val,by constructor <;> linarith [t.property.1]⟩,
        Or.inl (Subtype.ext (by simp only [TopologyByExample.PresentationMoves.early]; ring))⟩
    · exact ⟨⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩,
        Or.inr (Subtype.ext (by simp only [TopologyByExample.PresentationMoves.late]; ring))⟩
  · exact ⟨v,by intros; simp [tri,h]⟩
  · rcases le_total v.val (1 / 2) with h'|h'
    · refine ⟨⟨2*v.val,by constructor <;> linarith [v.property.1]⟩,?_⟩
      intros
      rw [tri,h,TopologyByExample.PresentationMoves.trans_late,Path.trans_apply,dif_pos h']
    · have ev : v = TopologyByExample.PresentationMoves.late
          ⟨2*v.val-1,by constructor <;> linarith [v.property.2]⟩ :=
        Subtype.ext (by simp only [TopologyByExample.PresentationMoves.late]; ring)
      refine ⟨⟨2*v.val-1,by constructor <;> linarith [v.property.2]⟩,?_⟩
      intro Y _ _ p
      rw [tri,h,TopologyByExample.PresentationMoves.trans_late]
      conv_lhs => rw [ev]
      exact TopologyByExample.PresentationMoves.trans_late _ _ _

def fold3 (t : I) := Classical.choose (exists_fold t)
lemma tri_apply (p : LP X) (t : I) : tri p t = p (fold3 t) :=
  Classical.choose_spec (exists_fold t) X p

def predRow (X : Type) [TopologicalSpace X] [Zero X] : C(Table X,Table X)₀ where
  toFun a i := Nat.casesOn (motive:=fun _ ↦ ℕ → Box X) i 0 a
  continuous_toFun := continuous_pi fun i ↦ by
    cases i with
    | zero => exact continuous_const
    | succ k => exact continuous_apply k
  map_zero' := by funext i; cases i <;> rfl

def predCol (X : Type) [TopologicalSpace X] [Zero X] : C(Table X,Table X)₀ where
  toFun a i j := Nat.casesOn (motive:=fun _ ↦ Box X) j 0 (a i)
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    cases j
    · exact continuous_const
    · exact (continuous_apply _).comp (continuous_apply _)
  map_zero' := by funext i j; cases j <;> rfl

def triRow (X : Type) [TopologicalSpace X] [Zero X] : C(Table X,Table X)₀ where
  toFun a i j := tri (a i j)
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ tri_cont.comp (by fun_prop)
  map_zero' := funext fun i ↦ funext fun j ↦ tri_zero

def triCol (X : Type) [TopologicalSpace X] [Zero X] : C(Table X,Table X)₀ where
  toFun a i j := act (times3 _) (a i j)
  continuous_toFun := by fun_prop
  map_zero' := funext fun i ↦ funext fun j ↦ map_zero (act (times3 (LP X)))

def twist (X : Type) [TopologicalSpace X] [Zero X] : C(Table X,Table X)₀ where
  toFun a i j := swapL (LP X) (act (act (back X)) (a j i))
  continuous_toFun := by fun_prop
  map_zero' := rfl

lemma triRow_at (a : Table X) (i j : ℕ) (s : I) :
    triRow X a i j s = a i j (fold3 s) := tri_apply _ _
lemma triCol_at (a : Table X) (i j : ℕ) (s t : I) :
    triCol X a i j s t = a i j s (fold3 t) := tri_apply (a i j s) t
lemma twist_at (a : Table X) (i j : ℕ) (s t : I) :
    twist X a i j s t = (a j i t s).symm := rfl

def model (X : Type) [TopologicalSpace X] [Zero X] : Diagram (Table X) where
  u := predRow X
  v := triRow X
  s := predCol X
  t := triCol X
  j := twist X
  su a := by funext i j; cases i <;> cases j <;> rfl
  sv a := by
    funext i j
    cases j
    · exact tri_zero.symm
    · rfl
  tu a := by
    funext i j
    cases i
    · exact map_zero (act (times3 (LP X)))
    · rfl
  tv a := by
    funext i j; ext s t r
    rw [triCol_at,triRow_at,triRow_at,triCol_at]
  ju a := by funext i j; cases j <;> rfl
  js a := by funext i j; cases i <;> rfl
  jv a := by
    funext i j; ext s t r
    rw [twist_at,triRow_at,triCol_at,twist_at]
  jt a := by
    funext i j; ext s t r
    rw [twist_at,triCol_at,triRow_at,twist_at]

lemma readL (a : Table X) :
    (test X).k ((model X).v a) - (test X).k ((model X).u a) = L ((test X).k a) := by
  funext i j
  rw [Pi.sub_apply,Pi.sub_apply,L,D_apply,Pi.sub_apply,Pi.smul_apply]
  change val (tri (a i j)) - val (predRow X a i j) = 3 • val (a i j) - _
  congr 1
  · rw [tri,val_trans,val_trans]; abel
  · cases i <;> rfl

lemma readR (a : Table X) :
    (test X).k ((model X).t a) - (test X).k ((model X).s a) = R ((test X).k a) := by
  funext i j
  rw [Pi.sub_apply,Pi.sub_apply,R_apply,D_apply]
  change val (cross (a i j) (cross (a i j) (a i j))) - val (predCol X a i j) = 3 • val (a i j) - _
  congr 1
  · rw [val_cross,val_cross]; abel
  · cases j <;> rfl

lemma readJ (a : Table X) :
    (test X).k ((model X).j a) = rev ((test X).k a) := by
  funext i j
  change val (swapL (LP X) (act (act (back X)) (a j i))) = val (a j i)
  rw [val_swap,val_b3,neg_neg]

lemma push_at (p : LP (Table X)) (i j : ℕ) (s t r z : I) :
    push X p i j s t r z = p z i j s t r := rfl
lemma pushU (p : LP (Table X)) :
    push X (act (model X).u p) = (model (LP X)).u (push X p) := by
  funext i j; cases i <;> rfl
lemma pushS (p : LP (Table X)) :
    push X (act (model X).s p) = (model (LP X)).s (push X p) := by
  funext i j; cases j <;> rfl
lemma pushV (p : LP (Table X)) :
    push X (act (model X).v p) = (model (LP X)).v (push X p) := by
  funext i j; ext s t r z
  change push X (act (triRow X) p) i j s t r z = triRow (LP X) (push X p) i j s t r z
  rw [push_at,act_apply,triRow_at,triRow_at,push_at]
lemma pushT (p : LP (Table X)) :
    push X (act (model X).t p) = (model (LP X)).t (push X p) := by
  funext i j; ext s t r z
  change push X (act (triCol X) p) i j s t r z = triCol (LP X) (push X p) i j s t r z
  rw [push_at,act_apply,triCol_at,triCol_at,push_at]
lemma pushJ (p : LP (Table X)) :
    push X (act (model X).j p) = (model (LP X)).j (push X p) := rfl

lemma natural {f : C(Table X,Table X)₀} {g : C(Table (LP X),Table (LP X))₀}
    (h : ∀ p, push X (act f p) = g (push X p)) (q : LP (LP (Table X))) :
    act (push X) (act (act f) q) = act g (act (push X) q) :=
  Path.ext (funext fun t ↦ h (q t))

lemma reads (X : Type) [TopologicalSpace X] [Zero X] :
    (model X).Reads (test X) (test' X) (test'' X) where
  L₀ := readL
  R₀ := readR
  L₁ p := by
    change (test (LP X)).k (push X _) - (test (LP X)).k (push X _) = _
    rw [pushU, pushV]; exact readL _
  R₁ p := by
    change (test (LP X)).k (push X _) - (test (LP X)).k (push X _) = _
    rw [pushS, pushT]; exact readR _
  J₁ p := readJ (push X p)
  L₂ p := by
    change (test (LP (LP X))).k (push (LP X) (act (push X) _)) -
      (test (LP (LP X))).k (push (LP X) (act (push X) _)) = _
    rw [natural pushV, natural pushU, pushV, pushU]; exact readL _
  R₂ p := by
    change (test (LP (LP X))).k (push (LP X) (act (push X) _)) -
      (test (LP (LP X))).k (push (LP X) (act (push X) _)) = _
    rw [natural pushT, natural pushS, pushT, pushS]; exact readR _
  J₂ p := readJ (push (LP X) (act (push X) p))

end Ternary
end
/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
/- 改编自 Topology by Example 的 PresentationMoves/Words 及 DyadicTelescope/Base。
这里把第一层圆周压成一点，并用三次映射拼接圆柱。 -/
noncomputable section
namespace Ternary.Tel
open Function Set Topology
open scoped unitInterval
/-- One positive turn, parametrized by the closed unit interval. -/
def turn : Path (0 : UnitAddCircle) 0 where
  toFun t := (t.val : UnitAddCircle)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := AddCircle.coe_zero _
  target' := AddCircle.coe_period _

theorem turn_surjective : Surjective turn := by
  intro z
  let t := AddCircle.equivIco (1 : ℝ) 0 z
  have ht : t.val ∈ Ico (0 : ℝ) 1 := by simpa using t.property
  exact ⟨⟨t.val, ht.1, ht.2.le⟩, AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := z)⟩

theorem turn_quotient : IsQuotientMap turn :=
  IsQuotientMap.of_surjective_continuous turn_surjective turn.continuous

theorem turn_symm (t : I) : turn (σ t) = -turn t := by
  change ((1 - t.val : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

/-- Descend a loop to a continuous map on the circle. -/
def loop (p : Path x x) : C(UnitAddCircle, X) :=
  ⟨AddCircle.liftIco 1 0 p.extend, AddCircle.liftIco_zero_continuous
    (p.extend_zero.trans p.extend_one.symm) p.continuous_extend.continuousOn⟩

@[simp] theorem loop_apply (p : Path x x) (t : I) : loop p (turn t) = p t := by
  have h (u : I) (hu : u.val < 1) : loop p (turn u) = p u :=
    (AddCircle.liftIco_zero_coe_apply (f := p.extend) ⟨u.property.1, hu⟩).trans
      (p.extend_extends' u)
  rcases t.property.2.eq_or_lt with ht | ht
  · have : t = 1 := Subtype.ext ht
    rw [this, turn.target, ← turn.source, h 0 zero_lt_one, p.source, p.target]
  exact h t ht

@[simp] theorem loop_zero (p : Path x x) : loop p 0 = x := by
  rw [← turn.source, loop_apply, p.source]

@[simp] theorem loop_refl (x : X) : loop (Path.refl x) = .const UnitAddCircle x := by
  ext z
  obtain ⟨t, rfl⟩ := turn_surjective z
  exact loop_apply _ t

abbrev S := UnitAddCircle
abbrev E := ℂ
def circ : S ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
def vec (x : S) : E := (circ x).val
theorem vec_cont : Continuous vec := continuous_subtype_val.comp circ.continuous
theorem vec_inj : Injective vec := Subtype.val_injective.comp circ.injective

def step : C(S,S) := loop (tri turn)
@[simp] lemma step_turn (t : I) : step (turn t) = turn (fold3 t) := by
  rw [step,loop_apply,tri_apply]
@[simp] lemma step_zero : step 0 = 0 := loop_zero _
def mul0 (n : ℕ) : ℝ := if n = 0 then 0 else 1
theorem mul0_cont : Continuous mul0 := continuous_of_discreteTopology
/-- The parameters for the successive cylinders. -/
abbrev Params := ℕ × I × S

/-- The last component separates points away from the seams. -/
def code (a : Params) : ℝ × E × E :=
  let s := a.2.1.val
  let x := a.2.2
  (a.1 + s, ((1-s)*mul0 a.1) • vec x + s • vec (step x), (s*(1-s)) • vec x)

/-- Telescope with its Euclidean subspace topology. -/
abbrev Space := range code

/-- Parametrise the whole space by cylinders. -/
def proj (a : Params) : Space := ⟨code a, mem_range_self a⟩

/-- The point at height `n + s` on the cylinder over `x`. -/
def pt (n : ℕ) (s : I) (x : S) := proj (n, s, x)

/-- The first Euclidean coordinate. -/
def height : C(Space, ℝ) := ⟨fun x ↦ x.val.1, continuous_subtype_val.fst⟩

@[simp] theorem height_pt (n : ℕ) (s : I) (x : S) :
    height (pt n s x) = (n : ℝ) + s := rfl

/-- Each outgoing end is identified with its image at the next level. -/
theorem seam (n : ℕ) (x : S) : pt n 1 x = pt (n + 1) 0 (step x) := by
  apply Subtype.ext
  simp [pt, proj, code, mul0]

lemma start (x : S) : pt 0 0 x = pt 0 0 0 := by
  apply Subtype.ext
  simp [pt, proj, code, mul0]

theorem continuous_code : Continuous code := by
  have : Continuous (fun a : Params ↦ (a.1 : ℝ)) :=
    (continuous_of_discreteTopology (f := Nat.cast (R := ℝ))).comp continuous_fst
  unfold code
  have hv := vec_cont; have hm := mul0_cont; fun_prop

theorem continuous_proj : Continuous proj := continuous_code.subtype_mk _

theorem continuous_pt (n : ℕ) : Continuous (fun z : I × S ↦ pt n z.1 z.2) :=
  continuous_proj.comp (continuous_const.prodMk continuous_id)

theorem surjective_proj : Surjective proj := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

theorem proper : IsProperMap code := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_code, fun K hK ↦ ?_⟩
  obtain ⟨r, hr⟩ := (hK.image (continuous_fst (X := ℝ) (Y := E × E))).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine ((finite_Iic N).isCompact.prod (isCompact_univ (X := I × S))).of_isClosed_subset
    (hK.isClosed.preimage continuous_code) ?_
  rintro ⟨n, s, x⟩ hx
  have he : (n : ℝ) + s.val ≤ r := hr ⟨code (n, s, x), hx, rfl⟩
  have hn : (n : ℝ) ≤ N := by linarith [s.property.1]
  exact ⟨show n ≤ N by exact_mod_cast hn, mem_univ _⟩

theorem closed : IsClosed (range code) := proper.isClosedMap.isClosed_range

theorem quotient : IsQuotientMap proj := by
  refine IsClosedMap.isQuotientMap ?_ continuous_proj surjective_proj
  intro U hu
  have eq : proj '' U = Subtype.val ⁻¹' (code '' U) := by
    ext y
    exact ⟨fun ⟨a, ha, he⟩ ↦ ⟨a, ha, congrArg Subtype.val he⟩,
      fun ⟨a, ha, he⟩ ↦ ⟨a, ha, Subtype.ext he⟩⟩
  rw [eq]
  exact (proper.isClosedMap _ hu).preimage continuous_subtype_val

private theorem inside {m n : ℕ} {s t : I} {x y : S} (hs : s ≠ 1) (ht : t ≠ 1)
    (h : pt m s x = pt n t y) : m = n ∧ s = t ∧ (x = y ∨ (m = 0 ∧ s = 0)) := by
  have he := congrArg height h
  rw [height_pt, height_pt] at he
  have h₁ : s.val < 1 := lt_of_le_of_ne s.property.2 (fun e ↦ hs (Subtype.ext e))
  have h₂ : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e ↦ ht (Subtype.ext e))
  have hn : m = n := by
    have hmn : (m : ℝ) < ↑(n + 1) := by push_cast; linarith [s.property.1]
    have hnm : (n : ℝ) < ↑(m + 1) := by push_cast; linarith [t.property.1]
    exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast hmn))
      (Nat.le_of_lt_succ (by exact_mod_cast hnm))
  subst n
  have hst := Subtype.ext (add_left_cancel he) (p := fun r : ℝ ↦ r ∈ I)
  subst t
  refine ⟨rfl,rfl,?_⟩
  by_cases h0 : s.val = 0
  · by_cases hm : m = 0
    · exact Or.inr ⟨hm,Subtype.ext h0⟩
    left
    apply vec_inj
    have e := congrArg (fun p : Space ↦ p.val.2.1) h
    simpa [pt, proj, code, h0, mul0, hm] using e
  exact Or.inl (vec_inj (smul_right_injective E (mul_ne_zero h0 (sub_ne_zero.mpr h₁.ne'))
    (congrArg (fun p : Space ↦ p.val.2.2) h)))

/-- Agreement across successive seams suffices for descent to the telescope. -/
theorem compatible {Y : Type*} (g : Params → Y)
    (hg : ∀ n x, g (n, 1, x) = g (n + 1, 0, step x))
    (h0 : ∀ x, g (0,0,x) = g (0,0,0))
    {a b : Params} (h : proj a = proj b) : g a = g b := by
  have norm (a : Params) : ∃ n s x, s ≠ (1 : I) ∧ proj a = pt n s x ∧ g a = g (n, s, x) := by
    rcases a with ⟨n, s, x⟩
    by_cases e : s = 1
    · subst s
      exact ⟨_, _, _, zero_ne_one, seam n x, hg n x⟩
    · exact ⟨n, s, x, e, rfl, rfl⟩
  obtain ⟨m, s, x, hs, ha, ga⟩ := norm a
  obtain ⟨n, t, y, ht, hb, gb⟩ := norm b
  obtain ⟨rfl, rfl, e⟩ := inside hs ht (ha.symm.trans (h.trans hb))
  rcases e with rfl | ⟨rfl,rfl⟩
  · exact ga.trans gb.symm
  · exact ga.trans ((h0 _).trans ((h0 _).symm.trans gb.symm))

instance : LocallyCompactSpace Space := closed.locallyCompactSpace

def node (n : ℕ) (x : S) := pt (n+1) 0 x

lemma pt_cont {Z : Type*} [TopologicalSpace Z] {n : Z → ℕ} {s : Z → I} {x : Z → S}
    (hn : Continuous n) (hs : Continuous s) (hx : Continuous x) :
    Continuous fun z ↦ pt (n z) (s z) (x z) :=
  continuous_proj.comp (hn.prodMk (hs.prodMk hx))

lemma continuous_node (n : ℕ) : Continuous (node n) := by unfold node; exact pt_cont continuous_const continuous_const continuous_id

def spine : Set Space := {y | ∃ n s, y = pt n s 0}

lemma spine_closed : IsClosed spine := by
  let Z : Set Params := {a | a.2.2 = 0}
  have hZ : IsClosed Z := isClosed_eq continuous_snd.snd continuous_const
  have e : spine = Subtype.val ⁻¹' (code '' Z) := by
    ext y
    constructor
    · rintro ⟨n,s,rfl⟩
      exact ⟨(n,s,0), rfl,rfl⟩
    · rintro ⟨⟨n,s,x⟩,hx,he⟩
      change x = 0 at hx
      subst x
      exact ⟨n,s,Subtype.ext he.symm⟩
  rw [e]
  exact (proper.isClosedMap _ hZ).preimage continuous_subtype_val

end Ternary.Tel
end
noncomputable section
namespace Ternary.Tel
open Function Set Topology Ternary.Rel
open scoped unitInterval ContinuousMapZero
variable {X : Type} [TopologicalSpace X] [Zero X]

structure Red (X : Type) [TopologicalSpace X] [Zero X] where
  f : C(Space × Space,LP X)
  l : ∀ a b, a ∈ spine → f (a,b) = 0
  r : ∀ a b, b ∈ spine → f (a,b) = 0
  anti : ∀ a b, f (a,b) = (f (b,a)).symm

namespace Red
variable (f : Red X)

def sample (i j : ℕ) (s t : I) : Box X where
  toFun x := {
    toFun y := f.f (pt i s (turn x),pt j t (turn y))
    continuous_toFun := by have hp := @pt_cont.{0}; fun_prop
    source' := by rw [turn.source]; exact f.r _ _ ⟨_,_,rfl⟩
    target' := by rw [turn.target]; exact f.r _ _ ⟨_,_,rfl⟩ }
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (show Continuous fun z : I × I ↦ f.f (pt i s (turn z.1),pt j t (turn z.2)) by have hp := @pt_cont.{0}; fun_prop)
  source' := Path.ext (funext fun y ↦ by
    change f.f (pt i s (turn 0),_) = 0
    rw [turn.source]; exact f.l _ _ ⟨_,_,rfl⟩)
  target' := Path.ext (funext fun y ↦ by
    change f.f (pt i s (turn 1),_) = 0
    rw [turn.target]; exact f.l _ _ ⟨_,_,rfl⟩)

lemma atS (i j : ℕ) (s t x y : I) :
    f.sample i j s t x y = f.f (pt i s (turn x),pt j t (turn y)) := rfl

lemma sample_cont {Z : Type} [TopologicalSpace Z] (i j : ℕ) {s t : Z → I}
    (hs : Continuous s) (ht : Continuous t) : Continuous fun z ↦ f.sample i j (s z) (t z) := by
  apply Path.continuous_uncurry_iff.mp
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun z : (Z × I) × I ↦
    f.f (pt i (s z.1.1) (turn z.1.2),pt j (t z.1.1) (turn z.2))
  have hp := @pt_cont.{0}; fun_prop

def layer (m n : ℕ) (s t : I) : Table X := fun i j ↦ f.sample (i+m) (j+n) s t

lemma left (n : ℕ) (t : I) :
    f.layer 0 n 0 t = (model X).u (f.layer 1 n 0 t) := by
  funext i j
  cases i with
  | succ i => rfl
  | zero =>
    ext x y r
    change f.sample 0 (j+n) 0 t x y r = (0 : X)
    rw [atS,start,f.l _ _ ⟨_,_,rfl⟩]; rfl

lemma right (n : ℕ) (t : I) :
    f.layer 0 n 1 t = (model X).v (f.layer 1 n 0 t) := by
  funext i j
  ext x y r
  change f.sample i (j+n) 1 t x y r = triRow X (f.layer 1 n 0 t) i j x y r
  rw [triRow_at,atS,seam,step_turn]; rfl

lemma low (m : ℕ) (s : I) :
    f.layer m 0 s 0 = (model X).s (f.layer m 1 s 0) := by
  funext i j
  cases j with
  | succ j => rfl
  | zero =>
    ext x y r
    change f.sample (i+m) 0 s 0 x y r = (0 : X)
    rw [atS,start,f.r _ _ ⟨_,_,rfl⟩]; rfl

lemma high (m : ℕ) (s : I) :
    f.layer m 0 s 1 = (model X).t (f.layer m 1 s 0) := by
  funext i j
  ext x y r
  change f.sample (i+m) j s 1 x y r = triCol X (f.layer m 1 s 0) i j x y r
  rw [triCol_at,atS,seam,step_turn]; rfl

def grid := (model X).quad (f.layer 1 1 0 0)
  ⟨fun s ↦ f.layer 0 1 s 0, by unfold layer; exact continuous_pi fun i ↦ continuous_pi fun j ↦ f.sample_cont _ _ (by fun_prop) (by fun_prop)⟩
  ⟨fun t ↦ f.layer 1 0 0 t, by unfold layer; exact continuous_pi fun i ↦ continuous_pi fun j ↦ f.sample_cont _ _ (by fun_prop) (by fun_prop)⟩
  ⟨fun z ↦ f.layer 0 0 z.1 z.2, by unfold layer; exact continuous_pi fun i ↦ continuous_pi fun j ↦ f.sample_cont _ _ (by fun_prop) (by fun_prop)⟩
  (f.left 1 0) (f.right 1 0) (f.low 1 0) (f.high 1 0)
  (f.left 0) (f.right 0) (f.low 0) (f.high 0)

lemma fixed : f.grid = (model X).flip f.grid := by
  have h (i j : ℕ) (s t x y : I) :
      f.sample i j s t x y = (f.sample j i t s y x).symm := f.anti _ _
  apply Link.ext
  · apply Link.ext
    · funext i j; exact Path.ext (funext fun x ↦ Path.ext (funext fun y ↦ h _ _ _ _ x y))
    · intro s; funext i j; exact Path.ext (funext fun x ↦ Path.ext (funext fun y ↦ h _ _ _ _ x y))
  intro t
  apply Link.ext
  · funext i j; exact Path.ext (funext fun x ↦ Path.ext (funext fun y ↦ h _ _ _ _ x y))
  · intro s; funext i j; exact Path.ext (funext fun x ↦ Path.ext (funext fun y ↦ h _ _ _ _ x y))

lemma nullGrid : Joined f.grid 0 :=
  Diagram.grid_zero (reads X) _ (by rw [← f.fixed])
end Red
end Ternary.Tel
end
noncomputable section
namespace Ternary.Tel
open Function Set Topology Ternary.Rel
open scoped unitInterval ContinuousMapZero
variable {X : Type} [TopologicalSpace X] [Zero X]

lemma properProj : IsProperMap proj :=
  isProperMap_of_comp_of_inj continuous_proj continuous_subtype_val proper Subtype.val_injective

lemma descend {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {p : A → B} (hp : IsProperMap p) (hs : Surjective p)
    {f : B → C} (hf : Continuous (f ∘ p)) : Continuous f :=
  (hp.isClosedMap.isQuotientMap hp.continuous hs).continuous_iff.mpr hf

lemma loopCont : Continuous (fun z : LP X × S ↦ loop z.1 z.2) := by
  apply descend (isProperMap_id.prodMap turn.continuous.isProperMap)
    (surjective_id.prodMap turn_surjective)
  change Continuous fun z : LP X × I ↦ loop z.1 (turn z.2)
  simp only [loop_apply]
  exact continuous_eval

lemma loopEv {Z : Type} [TopologicalSpace Z] {f : Z → LP X} {n : Z → S}
    (hf : Continuous f) (hn : Continuous n) : Continuous fun z ↦ loop (f z) (n z) :=
  loopCont.comp (hf.prodMk hn)

def readBox (p : Box X) (x y : S) := loop (loop p x) y
lemma read_turn (p : Box X) (x y : I) :
    readBox p (turn x) (turn y) = p x y := by simp [readBox]

def raw (g : (model X).Grid) (a b : Params) : LP X :=
  readBox ((g.edge b.2.1).edge a.2.1 a.1 b.1) a.2.2 b.2.2

lemma rawTurn (g : (model X).Grid) (i j : ℕ) (s t x y : I) :
    raw g (i,s,turn x) (j,t,turn y) = (g.edge t).edge s i j x y :=
  read_turn _ _ _

lemma rawL (g : (model X).Grid) (b : Params) {a a' : Params} (e : proj a = proj a') :
    raw g a b = raw g a' b := by
  rcases b with ⟨j,t,y⟩
  obtain ⟨y,rfl⟩ := turn_surjective y
  refine compatible (fun a ↦ raw g a (j,t,turn y)) ?_ ?_ e
  · intro i x
    obtain ⟨x,rfl⟩ := turn_surjective x
    rw [step_turn,rawTurn,rawTurn,(g.edge t).edge.source,(g.edge t).edge.target]
    exact congrArg (fun p : LP (LP X) ↦ p y) (triRow_at _ i j x)
  have hh (u : S) : raw g (0,0,u) (j,t,turn y) = 0 := by
    obtain ⟨z,rfl⟩ := turn_surjective u
    rw [rawTurn,(g.edge t).edge.source]
    rfl
  intro u
  exact (hh u).trans (hh 0).symm

lemma rawR (g : (model X).Grid) (a : Params) {b b' : Params} (e : proj b = proj b') :
    raw g a b = raw g a b' := by
  rcases a with ⟨i,s,x⟩
  obtain ⟨x,rfl⟩ := turn_surjective x
  refine compatible (raw g (i,s,turn x)) ?_ ?_ e
  · intro j y
    obtain ⟨y,rfl⟩ := turn_surjective y
    rw [step_turn,rawTurn,rawTurn,g.edge.source,g.edge.target]
    exact triCol_at (g.pt.edge s) i j x y
  have hh (u : S) : raw g (i,s,turn x) (0,0,u) = 0 := by
    obtain ⟨z,rfl⟩ := turn_surjective u
    rw [rawTurn,g.edge.source]
    rfl
  intro u
  exact (hh u).trans (hh 0).symm

def pick := surjInv surjective_proj
lemma pick_spec : RightInverse pick proj := rightInverse_surjInv _

def draw (g : (model X).Grid) (z : Space × Space) := raw g (pick z.1) (pick z.2)

lemma draw_proj (g : (model X).Grid) (a b : Params) :
    draw g (proj a,proj b) = raw g a b :=
  (rawL g _ (pick_spec (proj a))).trans (rawR g _ (pick_spec (proj b)))

lemma cont_idx {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    {f : Z → ℕ → A} {n : Z → ℕ} (hf : Continuous f) (hn : Continuous n) :
    Continuous fun z ↦ f z (n z) :=
  (show Continuous fun z : (ℕ → A) × ℕ ↦ z.1 z.2 from
    continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i).comp (hf.prodMk hn)

lemma draw_cont : Continuous fun z : (model X).Grid × Space × Space ↦ draw z.1 z.2 := by
  apply descend (isProperMap_id.prodMap (properProj.prodMap properProj))
    (surjective_id.prodMap (surjective_proj.prodMap surjective_proj))
  change Continuous fun z : (model X).Grid × Params × Params ↦ draw z.1 (proj z.2.1,proj z.2.2)
  simp only [draw_proj,raw,readBox]
  refine loopEv ?_ (by fun_prop)
  refine loopEv ?_ (by fun_prop)
  exact cont_idx (cont_idx (Link.cont_ev (Link.cont_ev continuous_fst (by fun_prop))
    (by fun_prop)) (by fun_prop)) (by fun_prop)

def render : C((model X).Grid,C(Space × Space, LP X)) :=
  ContinuousMap.curry ⟨_,draw_cont⟩

lemma render_at (g : (model X).Grid) (i j : ℕ) (s t x y : I) :
    render g (pt i s (turn x),pt j t (turn y)) = (g.edge t).edge s i j x y :=
  (draw_proj g _ _).trans (rawTurn g _ _ _ _ _ _)

lemma Red.null (f : Red X) : Joined f.f (ContinuousMap.const _ 0) := by
  have h := f.nullGrid.map (render (X:=X)).continuous
  suffices render f.grid = f.f ∧ render (0 : (model X).Grid) = ContinuousMap.const _ 0 by
    rwa [this.1,this.2] at h
  constructor <;> apply ContinuousMap.ext <;> rintro ⟨a,b⟩ <;>
    obtain ⟨⟨i,s,x⟩,rfl⟩ := surjective_proj a <;>
    obtain ⟨⟨j,t,y⟩,rfl⟩ := surjective_proj b <;>
    obtain ⟨x,rfl⟩ := turn_surjective x <;>
    obtain ⟨y,rfl⟩ := turn_surjective y
  · exact render_at _ i j s t x y
  · exact render_at _ i j s t x y

end Ternary.Tel
end
noncomputable section
namespace Ternary.Tel
open Set Topology Function
open scoped unitInterval

abbrev Half := Ici (0 : ℝ)
def stair (p : ℕ × I) : Half := ⟨p.1 + (p.2 : ℝ),add_nonneg (Nat.cast_nonneg _) p.2.property.1⟩
def ray (u : Half) : Space := pt ⌊u.val⌋₊
  ⟨u.val-⌊u.val⌋₊, sub_nonneg.mpr (Nat.floor_le u.property),
    by linarith [Nat.lt_floor_add_one u.val]⟩ 0

theorem stair_quot : IsQuotientMap stair := by
  have h : Continuous stair := by
    have hh : Continuous fun p : ℕ × I ↦ (p.1 : ℝ) :=
      (continuous_of_discreteTopology (f := Nat.cast (R := ℝ))).comp continuous_fst
    exact (hh.add continuous_snd.subtype_val).subtype_mk _
  have hp : IsProperMap stair := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨h,fun K hK ↦ ?_⟩
    obtain ⟨r,hr⟩ := (hK.image continuous_subtype_val).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt r
    refine ((finite_Iic N).isCompact.prod (isCompact_univ (X:=I))).of_isClosed_subset
      (hK.isClosed.preimage h) ?_
    rintro ⟨n,t⟩ hn
    have hx : (n : ℝ) + t.val ≤ r := hr ⟨_,hn,rfl⟩
    have : (n : ℝ) ≤ N := by linarith [t.property.1]
    exact ⟨show n ≤ N by exact_mod_cast this,trivial⟩
  refine hp.isClosedMap.isQuotientMap h ?_
  intro u
  refine ⟨(⌊u.val⌋₊,⟨u.val-⌊u.val⌋₊, sub_nonneg.mpr (Nat.floor_le u.property),
    by linarith [Nat.lt_floor_add_one u.val]⟩),Subtype.ext ?_⟩
  exact add_sub_cancel _ _

lemma ray_stair (n : ℕ) (s : I) : ray (stair (n,s)) = pt n s 0 := by
  have he : (stair (n,s)).val = (n : ℝ) + s.val := rfl
  by_cases h : s = 1
  · subst s
    have hn : ⌊(stair (n,1)).val⌋₊ = n+1 := by
      rw [he]; change ⌊(n : ℝ) + 1⌋₊ = _; rw [← Nat.cast_add_one,Nat.floor_natCast]
    rw [seam,step_zero]
    unfold ray
    congr 1
    · apply Subtype.ext; simp only [hn]; simp [he]
  have hn : ⌊(stair (n,s)).val⌋₊ = n := by
    rw [he,Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) s.property.1)]
    constructor <;> linarith [s.property.1,lt_of_le_of_ne s.property.2
      (show s.val ≠ 1 by exact fun e ↦ h (Subtype.ext e))]
  unfold ray
  congr 1
  · apply Subtype.ext; simp only [hn]; simp [he]

lemma ray_cont : Continuous ray := by
  rw [stair_quot.continuous_iff]
  change Continuous fun p : ℕ × I ↦ ray (stair (p.1,p.2))
  simp only [ray_stair]
  exact pt_cont continuous_fst continuous_snd continuous_const

lemma height_nn (z : Space) : 0 ≤ height z := by
  obtain ⟨⟨i,t,x⟩,rfl⟩ := surjective_proj z
  exact add_nonneg (Nat.cast_nonneg i) t.property.1

def slide (s : I) (z : Space) := ray ⟨(1-s.val)*height z,
  mul_nonneg (sub_nonneg.mpr s.property.2) (height_nn _)⟩

lemma slide_cont : Continuous fun p : I × Space ↦ slide p.1 p.2 := by
  unfold slide; apply ray_cont.comp; fun_prop
lemma slide_zero {z : Space} (h : z ∈ spine) : slide 0 z = z := by
  obtain ⟨i,s,rfl⟩ := h
  refine Eq.trans ?_ (ray_stair i s)
  unfold slide; congr 1; apply Subtype.ext
  simp [stair]
lemma slide_one (z : Space) : slide 1 z = pt 0 0 0 := by
  refine Eq.trans ?_ (ray_stair 0 0)
  unfold slide; congr 1; apply Subtype.ext
  simp [stair]
end Ternary.Tel
end
noncomputable section
namespace Ternary.Tel
open Set Topology Function
open scoped unitInterval

variable {V A : Type} [NormedAddCommGroup V] [TopologicalSpace A] [NormalSpace A]
    {U : Set V} [Zero U]

lemma modify (hU : IsOpen U) (x : C(A, LP U)) {B : Set A} (hB : IsClosed B)
    (F : A → I → I → V) (hF : Continuous fun z : A × I × I ↦ F z.1 z.2.1 z.2.2)
    (h0 : ∀ a t, F a 0 t = (x a t).val)
    (hs : ∀ a s, F a s 0 = (0 : U).val) (ht : ∀ a s, F a s 1 = (0 : U).val)
    (h : ∀ a ∈ B, ∀ s t, F a s t ∈ U) :
    ∃ w : C(A,I), (∀ a ∈ B, w a = 1) ∧ ∀ v : C(A,I), (∀ a, v a ≤ w a) →
      ∃ y : C(A, LP U), Joined x y ∧ ∀ a t, (y a t).val = F a (v a) t := by
  let bad := Prod.fst '' {z : A × I × I | F z.1 z.2.1 z.2.2 ∉ U}
  have hc : IsClosed bad := isClosedMap_fst_of_compactSpace _ (hU.isClosed_compl.preimage hF)
  have hd : Disjoint bad B := by
    rw [disjoint_left]
    rintro _ ⟨⟨a,s,t⟩,hh,rfl⟩ ha
    exact hh (h a ha s t)
  obtain ⟨w,hw0,hw1,hw⟩ := exists_continuous_zero_one_of_isClosed hc hB hd
  refine ⟨⟨fun a ↦ ⟨w a,hw a⟩,by fun_prop⟩,fun a ha ↦ Subtype.ext (hw1 ha),?_⟩
  intro v hv
  have ok (a : A) (s t : I) : F a (s * v a) t ∈ U := by
    by_contra he
    have hb : a ∈ bad := ⟨(a,s*v a,t),he,rfl⟩
    have hl : (v a).val ≤ w a := hv a
    have hz : w a = 0 := hw0 hb
    have e : v a = 0 := Subtype.ext (le_antisymm (hl.trans_eq hz) (v a).property.1)
    rw [e,mul_zero,h0] at he
    exact he (x a t).property
  let G : I → A → LP U := fun s a ↦ {
    toFun t := ⟨F a (s * v a) t,ok a s t⟩
    continuous_toFun := (hF.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))).subtype_mk _
    source' := Subtype.ext (hs _ _)
    target' := Subtype.ext (ht _ _) }
  have hg : Continuous fun z : I × A ↦ G z.1 z.2 := by
    apply Path.continuous_uncurry_iff.mp
    exact (hF.comp (show Continuous fun z : (I × A) × I ↦
      (z.1.2, z.1.1 * v z.1.2,z.2) by fun_prop)).subtype_mk _
  let g : C(I,C(A,LP U)) := ContinuousMap.curry ⟨_,hg⟩
  refine ⟨g 1,⟨⟨g,?_,rfl⟩⟩,?_⟩
  · ext a t
    change F a (0 * v a) t = _
    rw [zero_mul,h0]
  · intro a t
    change F a (1 * v a) t = _
    rw [one_mul]

end Ternary.Tel
end
noncomputable section
namespace Ternary.Tel
open Set Topology Function
open scoped unitInterval
variable {X V : Type} [TopologicalSpace X] [Zero X] [NormedAddCommGroup V]
  {U : Set V} [Zero U]

lemma baseLoops (hU : IsOpen U) [SimplyConnectedSpace U] (x : C(Space, LP U)) :
    ∃ y : C(Space, LP U), Joined x y ∧ ∀ a ∈ spine, y a = 0 := by
  let g : C(I,C(Space,LP U)) := ContinuousMap.curry ⟨_,x.continuous.comp slide_cont⟩
  have j : Joined (g 0) (ContinuousMap.const Space 0) := by
    refine Joined.trans (y:=g 1) ⟨⟨g,rfl,rfl⟩⟩ ?_
    have e : g 1 = ContinuousMap.const Space (x (pt 0 0 0)) :=
      ContinuousMap.ext fun a ↦ congrArg x (slide_one a)
    rw [e]
    exact (path_conn.mpr (SimplyConnectedSpace.paths_homotopic (x (pt 0 0 0)) 0)).map
      (show Continuous (ContinuousMap.const Space : LP U → C(Space, LP U)) by fun_prop)
  obtain ⟨p⟩ := j
  let F : Space → I → I → V := fun a s t ↦ (x a t).val + ((p s a t).val - (p 0 a t).val)
  have hf : ∀ a ∈ spine, ∀ s t, F a s t = (p s a t).val := by
    intro a ha s t
    have he : p 0 a = x a := by rw [p.source]; exact congrArg x (slide_zero ha)
    unfold F; rw [he]; abel
  obtain ⟨w,hw,H⟩ := modify hU x spine_closed F (by unfold F; fun_prop)
    (by intros; simp [F]) (by intros; simp [F]) (by intros; simp [F])
    (fun a ha s t ↦ by rw [hf a ha]; exact (p s a t).property)
  obtain ⟨y,hy,he⟩ := H w (fun _ ↦ le_rfl)
  refine ⟨y,hy,fun a ha ↦ ?_⟩
  ext t
  rw [he,hw a ha,hf a ha,p.target]
  rfl

def bracket (x y : LP X) : LP X := (x.trans y).trans (y.trans x).symm

lemma bracket_anti (x y : LP X) : bracket x y = (bracket y x).symm := by
  rw [bracket,bracket,Path.trans_symm (y.trans x),Path.symm_symm]

lemma bracket_cont {A : Type} [TopologicalSpace A] {f g : A → LP X}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a ↦ bracket (f a) (g a) :=
  Path.continuous_trans.comp ((Path.continuous_trans.comp (hf.prodMk hg)).prodMk
    (Path.continuous_symm.comp (Path.continuous_trans.comp (hg.prodMk hf))))

def triangle : Path (0 : I) 0 :=
  ((Path.refl 0).trans Path.id).trans (Path.id.trans (Path.refl 1)).symm

lemma bracket_zero (p : LP X) (t : I) : bracket 0 p t = p (triangle t) := by
  change _ = triangle.map p.continuous t
  rw [triangle,Path.map_trans,Path.map_trans,← Path.map_symm,Path.map_trans]
  simp only [bracket,Path.trans_apply,Path.symm_apply,Path.map_coe,Function.comp_apply,
    Path.refl_apply,Path.id_apply,zero_at,p.source,p.target]

def comm {A : Type} [TopologicalSpace A] (x : C(A, LP X)) : C(A × A, LP X) :=
  ⟨fun z ↦ bracket (x z.1) (x z.2),bracket_cont (x.continuous.comp continuous_fst) (x.continuous.comp continuous_snd)⟩

lemma comm_null_aux (hU : IsOpen U) (x : C(Space,LP U)) (hx : ∀ a ∈ spine, x a = 0) :
    Joined (comm x) (ContinuousMap.const _ 0) := by
  let d : Space → I → I → V := fun a s t ↦
    (x a (min (σ s) (triangle t))).val - (x a (triangle t)).val
  let F : Space × Space → I → I → V := fun z s t ↦
    (comm x z t).val + (d z.2 s t + d z.1 s (σ t))
  have flip (a b : Space) (s t : I) : F (a,b) s t = F (b,a) s (σ t) := by
    have e : comm x (a,b) t = comm x (b,a) (σ t) :=
      congrArg (fun p : LP U ↦ p t) (bracket_anti _ _)
    simp only [F,e,unitInterval.symm_symm]
    rw [add_comm (d b s t)]
  have first (a b : Space) (ha : a ∈ spine) (s t : I) :
      F (a,b) s t = (x b (min (σ s) (triangle t))).val := by
    have e : comm x (a,b) t = x b (triangle t) := by
      change bracket (x a) (x b) t = _
      rw [hx _ ha,bracket_zero]
    simp [F,e,d,hx a ha]
  let B : Set (Space × Space) := Prod.fst ⁻¹' spine ∪ Prod.snd ⁻¹' spine
  have hc : IsClosed B := (spine_closed.preimage continuous_fst).union
    (spine_closed.preimage continuous_snd)
  have hh : ∀ a ∈ B, ∀ s t, F a s t ∈ U := by
    rintro ⟨a,b⟩ (ha|hb) s t
    · rw [first a b ha]; exact (x b _).property
    · rw [flip,first b a hb]; exact (x a _).property
  obtain ⟨w,hw,H⟩ := modify hU (comm x) hc F (by unfold F d; fun_prop)
    (by intros; simp [F,d,unitInterval.le_one'])
    (by intros; simp [F,d]) (by intros; simp [F,d]) hh
  let v : C(Space × Space,I) := ⟨fun z ↦ min (w z) (w z.swap),by fun_prop⟩
  obtain ⟨y,hy,he⟩ := H v (fun _ ↦ min_le_left _ _)
  have ha (a b : Space) : y (a,b) = (y (b,a)).symm := by
    ext t
    change (y (a,b) t).val = (y (b,a) (σ t)).val
    rw [he,he,flip]
    simp [v,min_comm]
  have hl (a b : Space) (h : a ∈ spine) : y (a,b) = 0 := by
    have hv : v (a,b) = 1 := by
      change min (w (a,b)) (w (b,a)) = 1
      rw [hw _ (Or.inl h),hw _ (Or.inr h),min_self]
    ext t
    rw [he,hv,first a b h]
    simp
  exact hy.trans (Red.null ⟨y,hl,fun a b h ↦ by rw [ha,hl b a h]; rfl,ha⟩)

lemma comm_null (hU : IsOpen U) [SimplyConnectedSpace U] (x : C(Space,LP U)) :
    Joined (comm x) (ContinuousMap.const _ 0) := by
  obtain ⟨y,h,h'⟩ := baseLoops hU x
  have hc : Continuous (comm (A:=Space) (X:=U)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : C(Space,LP U) × Space × Space ↦
      bracket (z.1 z.2.1) (z.1 z.2.2)
    apply bracket_cont <;> fun_prop
  exact (h.map hc).trans (comm_null_aux hU y h')

end Ternary.Tel
end
noncomputable section
namespace Ternary.Tel
open Set Topology Function
open scoped unitInterval
variable {X V A : Type} [TopologicalSpace X] [Zero X] [NormedAddCommGroup V]
    [TopologicalSpace A] [LocallyCompactSpace A] {U : Set V} [Zero U]

def rotate (x : C(A,LP X)) : LP C(A,X) where
  toFun t := ⟨fun a ↦ x a t,by fun_prop⟩
  continuous_toFun := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : I × A ↦ x z.2 z.1
    fun_prop
  source' := ContinuousMap.ext fun a ↦ (x a).source
  target' := ContinuousMap.ext fun a ↦ (x a).target

lemma rotate_cont : Continuous (rotate (X:=X) (A:=A)) := by
  apply Path.continuous_uncurry_iff.mp
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (C(A,LP X) × I) × A ↦ z.1.1 z.2 z.1.2
  fun_prop

lemma eval_trans (p q : LP C(A,X)) (a : A) (t : I) :
    p.trans q t a = ((p.map (continuous_eval_const a)).trans
      (q.map (continuous_eval_const a))) t :=
  congrArg (fun u : LP X ↦ u t) (Path.map_trans p q (continuous_eval_const a))

lemma commute {p q : LP X} (h : Joined (bracket p q) 0) :
    (p.trans q).Homotopic (q.trans p) := by
  let u := p.trans q
  let v := q.trans p
  exact (Path.Homotopic.trans_refl u).symm.trans <|
    (Path.Homotopic.hcomp (.refl u) (Path.Homotopic.symm_trans v).symm).trans <|
    (Path.Homotopic.trans_assoc u v.symm v).symm.trans <|
    (Path.Homotopic.hcomp (path_conn.mp h) (.refl v)).trans (Path.Homotopic.refl_trans v)

lemma square_of_null (x : C(A,LP X)) (h : Joined (comm x) (ContinuousMap.const _ 0)) :
    ∃ F : C(I × I, C(A × A,X)), (∀ t a b, F (0,t) (a,b) = x b t) ∧
      (∀ t a b, F (1,t) (a,b) = x b t) ∧ (∀ t a b, F (t,0) (a,b) = x a t) ∧
      (∀ t a b, F (t,1) (a,b) = x a t) := by
  let p := rotate (x.comp (⟨Prod.fst,continuous_fst⟩ : C(A × A,A)))
  let q := rotate (x.comp (⟨Prod.snd,continuous_snd⟩ : C(A × A,A)))
  have hr : rotate (comm x) = bracket p q := by
    ext t z
    change bracket (x z.1) (x z.2) t = _
    have e (u v : LP C(A × A,X)) (r : I) :
        u.trans v r z = (u.map (continuous_eval_const z)).trans
          (v.map (continuous_eval_const z)) r := eval_trans _ _ _ _
    rw [bracket,bracket,e,Path.map_trans,← Path.map_symm,Path.map_trans]
    rfl
  have h' := h.map rotate_cont
  rw [hr] at h'
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ :=
    TopologyByExample.EdgeGraph.Square.fill (commute (p:=q) (q:=p)
      (show Joined (bracket q p) 0 by
        rw [bracket_anti]
        exact h'.map Path.continuous_symm))
  exact ⟨F,fun t a b ↦ DFunLike.congr_fun (h₁ t) (a,b),
    fun t a b ↦ DFunLike.congr_fun (h₂ t) (a,b),fun t a b ↦ DFunLike.congr_fun (h₃ t) (a,b),
    fun t a b ↦ DFunLike.congr_fun (h₄ t) (a,b)⟩

lemma comm_transfer (hU : IsOpen U) [SimplyConnectedSpace U] (x : C(A,LP U))
    (f : C(A,Space)) (g : C(Space,A)) (h : (g.comp f).Homotopic (.id A)) :
    Joined (comm x) (ContinuousMap.const _ 0) := by
  obtain ⟨H⟩ := h
  let k : C(I × (A × A),LP U) :=
    ⟨fun z ↦ bracket (x (H (z.1,z.2.1))) (x (H (z.1,z.2.2))),by apply bracket_cont <;> fun_prop⟩
  have h₁ : Joined (comm x) (comm ((x.comp g).comp f)) := by
    apply Joined.symm; refine ⟨⟨k.curry,?_,?_⟩⟩
    · apply ContinuousMap.ext; rintro ⟨a,b⟩
      change bracket (x (H (0,a))) (x (H (0,b))) = _
      rw [H.apply_zero,H.apply_zero]; rfl
    · apply ContinuousMap.ext; rintro ⟨a,b⟩
      change bracket (x (H (1,a))) (x (H (1,b))) = _
      rw [H.apply_one,H.apply_one]; rfl
  exact h₁.trans ((comm_null hU (x.comp g)).map
    (show Continuous fun z : C(Space × Space,LP U) ↦ z.comp (f.prodMap f) by fun_prop))

end Ternary.Tel
end

/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
/- 改编自 Topology by Example 的 CWManifoldBase 中的二开集粘合定理。 -/
noncomputable section
namespace Ternary
open Set CategoryTheory
open scoped unitInterval
universe u
private lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb1
/-- Helper: two paths with the same endpoints staying inside a simply connected subset `W` are
homotopic in the ambient space `X`. -/
private lemma path_homotopic_of_subset_simplyConnected {X : Type u} [TopologicalSpace X]
    {W : Set X} [SimplyConnectedSpace W] {a b : X} (p q : Path a b)
    (hpW : ∀ t : I, p t ∈ W) (hqW : ∀ t : I, q t ∈ W) : p.Homotopic q := by
  have haW : a ∈ W := by simpa only [p.source] using hpW 0
  have hbW : b ∈ W := by simpa only [p.target] using hpW 1
  let pW : Path (⟨a, haW⟩ : W) ⟨b, hbW⟩ :=
    { toFun := fun t ↦ ⟨p t, hpW t⟩
      continuous_toFun := p.continuous.subtype_mk hpW
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let qW : Path (⟨a, haW⟩ : W) ⟨b, hbW⟩ :=
    { toFun := fun t ↦ ⟨q t, hqW t⟩
      continuous_toFun := q.continuous.subtype_mk hqW
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic pW qW).map ⟨Subtype.val, continuous_subtype_val⟩

/-- Helper: every loop at a basepoint `x₀ ∈ U ∩ V` is nullhomotopic when `U`, `V` are open simply
connected sets covering `X` with `U ∩ V` path-connected. -/
private lemma loop_nullhomotopic_of_open_simplyConnected_cover {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] [PathConnectedSpace X]
    {x₀ : X} (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V) (δ : Path x₀ x₀) :
    δ.Homotopic (Path.refl x₀) := by
  have hcov : (Set.univ : Set I) ⊆ ⋃ b : Bool, if b then δ ⁻¹' U else δ ⁻¹' V := by
    intro t _
    rcases (hUV ▸ trivial : δ t ∈ U ∪ V) with hU | hV
    · exact Set.mem_iUnion.mpr ⟨true, hU⟩
    · exact Set.mem_iUnion.mpr ⟨false, hV⟩
  have hopen : ∀ b : Bool, IsOpen (if b then δ ⁻¹' U else δ ⁻¹' V) := fun b ↦ by
    cases b
    · exact hVo.preimage δ.continuous
    · exact hUo.preimage δ.continuous
  obtain ⟨r, hrpos, hr⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hrpos]
  have hstep : (1 : ℝ) / (N : ℝ) < r := by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hrpos).mp hN
    linarith
  classical
  let α (x : X) : Path x₀ x :=
    if hx : x = x₀ then hx ▸ Path.refl x₀
    else if hUVx : x ∈ U ∩ V then
      (PathConnectedSpace.somePath (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X)) ⟨x, hUVx⟩).map
        continuous_subtype_val
    else if hUx : x ∈ U then
      (PathConnectedSpace.somePath (⟨x₀, hx₀U⟩ : U) ⟨x, hUx⟩).map continuous_subtype_val
    else if hVx : x ∈ V then
      (PathConnectedSpace.somePath (⟨x₀, hx₀V⟩ : V) ⟨x, hVx⟩).map continuous_subtype_val
    else PathConnectedSpace.somePath x₀ x
  have hα_in_U : ∀ x, x ∈ U → ∀ t : I, α x t ∈ U := fun x hxU t ↦ by
    by_cases hx : x = x₀
    · subst hx; simp only [mem_inter_iff, dite_eq_ite, ↓reduceIte, Path.refl_apply, hx₀U, α]
    · by_cases hUVx : x ∈ U ∩ V
      · simp only [α, hx, hUVx, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X))
          ⟨x, hUVx⟩) t).property.1
      · simp only [α, hx, hUVx, hxU, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀U⟩ : U) ⟨x, hxU⟩) t).property
  have hα_in_V : ∀ x, x ∈ V → ∀ t : I, α x t ∈ V := fun x hxV t ↦ by
    by_cases hx : x = x₀
    · subst hx; simp only [mem_inter_iff, dite_eq_ite, ↓reduceIte, Path.refl_apply, hx₀V, α]
    · by_cases hUVx : x ∈ U ∩ V
      · simp only [α, hx, hUVx, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X))
          ⟨x, hUVx⟩) t).property.2
      · have hxU : x ∉ U := fun h ↦ hUVx ⟨h, hxV⟩
        simp only [α, hx, hUVx, hxU, hxV, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀V⟩ : V) ⟨x, hxV⟩) t).property
  have hα0 : α x₀ = Path.refl x₀ := by simp only [mem_inter_iff, dite_eq_ite, ↓reduceIte, α]
  let pt (m : ℕ) (hm : m ≤ N) : I :=
    ⟨(m : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N),
      div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg N)⟩
  let pref (m : ℕ) (hm : m ≤ N) : Path x₀ (δ (pt m hm)) :=
    { toFun := fun t ↦ δ ⟨((m : ℝ) / (N : ℝ)) * (t : ℝ),
        mul_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) t.property.1,
        mul_le_one_of_nonneg
          (div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg N))
          t.property.1 t.property.2⟩
      continuous_toFun :=
        δ.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      source' := (congrArg δ (Subtype.ext (by simp only [Icc.coe_zero, mul_zero]))).trans δ.source
      target' := congrArg δ (Subtype.ext (by simp only [Icc.coe_one, mul_one, pt])) }
  have hind : ∀ (m : ℕ) (hm : m ≤ N),
      (⟦pref m hm⟧ : Path.Homotopic.Quotient x₀ (δ (pt m hm))) = ⟦α (δ (pt m hm))⟧ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hδ0 : δ (pt 0 hm) = x₀ := (congrArg δ (Subtype.ext (by simp [pt]))).trans δ.source
      have hpref0 : ∀ t : I, pref 0 hm t = x₀ :=
        fun t ↦ (congrArg δ (Subtype.ext (by simp))).trans δ.source
      have hcast : ∀ {z : X} (hz : z = x₀) (p : Path x₀ z),
          (∀ t, p t = x₀) → (⟦p⟧ : Path.Homotopic.Quotient x₀ z) = ⟦α z⟧ := by
        rintro z rfl p hp
        rw [hα0]
        exact Quotient.sound (by rw [show p = Path.refl z from Path.ext (funext hp)])
      exact hcast hδ0 (pref 0 hm) hpref0
    | succ m ih =>
      intro hm
      have hm' : m ≤ N := Nat.le_of_succ_le hm
      let seg : Path (δ (pt m hm')) (δ (pt (m + 1) hm)) :=
        { toFun := fun t ↦ δ ⟨((m : ℝ) + (t : ℝ)) / (N : ℝ),
            div_nonneg (add_nonneg (Nat.cast_nonneg m) t.property.1) (Nat.cast_nonneg N),
            div_le_one_of_le₀ (by
              have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
              linarith [t.property.2]) (Nat.cast_nonneg N)⟩
          continuous_toFun := δ.continuous.comp
            (((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _)
          source' := congrArg δ (Subtype.ext (by simp only [Icc.coe_zero, add_zero, pt]))
          target' := congrArg δ (Subtype.ext (by simp [pt, Nat.cast_add])) }
      have hreparam : (⟦pref (m + 1) hm⟧ : Path.Homotopic.Quotient x₀ (δ (pt (m + 1) hm))) =
          Path.Homotopic.Quotient.trans ⟦pref m hm'⟧ ⟦seg⟧ := by
        let φ₁ : Path (0 : I) (pt (m + 1) hm) :=
          { toFun := fun t ↦ ⟨(((m + 1 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ),
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)) t.property.1,
              mul_le_one_of_nonneg
                (div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg N))
                t.property.1 t.property.2⟩
            continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
            source' := Subtype.ext (by simp)
            target' := Subtype.ext (by simp [pt]) }
        let φ₂ : Path (0 : I) (pt m hm') :=
          { toFun := fun t ↦ ⟨((m : ℝ) / (N : ℝ)) * (t : ℝ),
              mul_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) t.property.1,
              mul_le_one_of_nonneg
                (div_le_one_of_le₀ (Nat.cast_le.mpr hm') (Nat.cast_nonneg N))
                t.property.1 t.property.2⟩
            continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
            source' := Subtype.ext (by simp only [Icc.coe_zero, mul_zero])
            target' := Subtype.ext (by simp only [Icc.coe_one, mul_one, pt]) }
        let φ₃ : Path (pt m hm') (pt (m + 1) hm) :=
          { toFun := fun t ↦ ⟨((m : ℝ) + (t : ℝ)) / (N : ℝ),
              div_nonneg (add_nonneg (Nat.cast_nonneg m) t.property.1) (Nat.cast_nonneg N),
              div_le_one_of_le₀ (by
                have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
                linarith [t.property.2]) (Nat.cast_nonneg N)⟩
            continuous_toFun :=
              ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _
            source' := Subtype.ext (by simp only [Icc.coe_zero, add_zero, pt])
            target' := Subtype.ext (by simp only [Icc.coe_one, Nat.cast_add, Nat.cast_one, pt]) }
        have : ContractibleSpace I :=
          (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
        have : SimplyConnectedSpace I := SimplyConnectedSpace.ofContractible I
        have hX := (SimplyConnectedSpace.paths_homotopic φ₁ (φ₂.trans φ₃)).map δ.toContinuousMap
        have heq1 : φ₁.map δ.continuous = (pref (m + 1) hm).cast δ.source rfl := rfl
        have heq2 : (φ₂.trans φ₃).map δ.continuous =
            ((pref m hm').trans seg).cast δ.source rfl := by
          ext t
          simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.cast_coe]
          split_ifs <;> rfl
        have hcast_eq : ∀ {a b : X} (ha : b = a) (p q : Path a (δ (pt (m + 1) hm))),
            (p.cast ha rfl).Homotopic (q.cast ha rfl) → p.Homotopic q := by
          rintro a _ rfl p q h; exact h
        exact Quotient.sound (hcast_eq δ.source _ _ (heq1 ▸ heq2 ▸ hX))
      rw [hreparam, ih hm']
      obtain ⟨b, hb⟩ := hr (pt m hm') trivial
      have hseg_ball : ∀ t : I,
          (⟨((m : ℝ) + (t : ℝ)) / (N : ℝ),
            div_nonneg (add_nonneg (Nat.cast_nonneg m) t.property.1) (Nat.cast_nonneg N),
            div_le_one_of_le₀ (by
              have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
              linarith [t.property.2]) (Nat.cast_nonneg N)⟩ : I) ∈ Metric.ball (pt m hm') r := by
        intro t
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hsub : ((m : ℝ) + (t : ℝ)) / (N : ℝ) - (m : ℝ) / (N : ℝ) = (t : ℝ) / (N : ℝ) := by
          ring
        change |((m : ℝ) + (t : ℝ)) / (N : ℝ) - (m : ℝ) / (N : ℝ)| < r
        rw [hsub, abs_of_nonneg (div_nonneg t.property.1 (Nat.cast_nonneg N))]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right t.property.2 (Nat.cast_nonneg N)) hstep
      cases b with
      | true =>
        have hsegU : ∀ t : I, seg t ∈ U := fun t ↦ hb (hseg_ball t)
        have hstartU : δ (pt m hm') ∈ U := by simpa only [seg.source] using hsegU 0
        have hendU : δ (pt (m + 1) hm) ∈ U := by simpa only [seg.target] using hsegU 1
        refine Quotient.sound (path_homotopic_of_subset_simplyConnected (W := U) _ _ ?_
          (hα_in_U _ hendU))
        intro t; simp only [Path.trans_apply]; split_ifs
        · exact hα_in_U _ hstartU _
        · exact hsegU _
      | false =>
        have hsegV : ∀ t : I, seg t ∈ V := fun t ↦ hb (hseg_ball t)
        have hstartV : δ (pt m hm') ∈ V := by simpa only [seg.source] using hsegV 0
        have hendV : δ (pt (m + 1) hm) ∈ V := by simpa only [seg.target] using hsegV 1
        refine Quotient.sound (path_homotopic_of_subset_simplyConnected (W := V) _ _ ?_
          (hα_in_V _ hendV))
        intro t; simp only [Path.trans_apply]; split_ifs
        · exact hα_in_V _ hstartV _
        · exact hsegV _
  have hNend := hind N le_rfl
  have hδ1 : δ (pt N le_rfl) = x₀ :=
    (congrArg δ (Subtype.ext (div_self (Nat.cast_ne_zero.mpr hNpos.ne')))).trans δ.target
  have hprefN : ∀ t : I, pref N le_rfl t = δ t := fun t ↦
    congrArg δ (Subtype.ext (by
      change ((N : ℝ) / (N : ℝ)) * (t : ℝ) = (t : ℝ)
      rw [div_self (Nat.cast_ne_zero.mpr hNpos.ne'), one_mul]))
  have hfin : ∀ {z : X} (hz : z = x₀) (p : Path x₀ z),
      (∀ t, p t = δ t) → (⟦p⟧ : Path.Homotopic.Quotient x₀ z) = ⟦α z⟧ →
      δ.Homotopic (Path.refl x₀) := by
    rintro z rfl p hp hq
    rw [hα0, show p = δ from Path.ext (funext hp)] at hq
    exact Quotient.exact hq
  exact hfin hδ1 (pref N le_rfl) hprefN hNend

/-- Special Seifert–van Kampen theorem: if `X` is covered by two open simply connected subsets `U`
and `V` whose intersection `U ∩ V` is path-connected, then `X` is simply connected. -/
theorem simplyConnected_of_open_simplyConnected_cover {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] : SimplyConnectedSpace X := by
  obtain ⟨⟨x₀, hx₀U, hx₀V⟩⟩ := (inferInstance : PathConnectedSpace (U ∩ V : Set X)).nonempty
  have hpcX : PathConnectedSpace X := by
    refine ⟨⟨x₀⟩, fun a b ↦ ?_⟩
    have hjoin : ∀ x : X, Joined x₀ x := fun x ↦ by
      rcases (hUV ▸ trivial : x ∈ U ∪ V) with hxU | hxV
      · obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x₀, hx₀U⟩ : U) ⟨x, hxU⟩
        exact ⟨γ.map continuous_subtype_val⟩
      · obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x₀, hx₀V⟩ : V) ⟨x, hxV⟩
        exact ⟨γ.map continuous_subtype_val⟩
    exact (hjoin a).symm.trans (hjoin b)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpcX, fun y γ ↦ ?_⟩
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := X) (x₀ := y) (x₁ := x₀)
  have hsub0 : Subsingleton (FundamentalGroup X x₀) := ⟨fun a b ↦ by
    rcases a with ⟨δ₁⟩; rcases b with ⟨δ₂⟩
    exact
      (Quotient.sound
        (loop_nullhomotopic_of_open_simplyConnected_cover hUo hVo hUV hx₀U hx₀V δ₁)).trans
        (Quotient.sound
          (loop_nullhomotopic_of_open_simplyConnected_cover hUo hVo hUV hx₀U hx₀V δ₂)).symm⟩
  have hsubY : Subsingleton (FundamentalGroup X y) := @Equiv.subsingleton _ _ φ.toEquiv hsub0
  have h1 : (End.of ⟦γ⟧ : FundamentalGroup X y) = End.of ⟦Path.refl y⟧ :=
    @Subsingleton.elim _ hsubY _ _
  exact Quotient.exact (congrArg End.asHom h1)

end Ternary
end

noncomputable section
namespace Ternary
open Set Topology Function Filter
open scoped unitInterval

def clip : C(ℝ,I) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩
@[simp] lemma clip0 {x : ℝ} : clip x = 0 ↔ x ≤ 0 := projIcc_eq_zero
@[simp] lemma clip1 {x : ℝ} : clip x = 1 ↔ 1 ≤ x := projIcc_eq_one
lemma clip_eq {x : ℝ} (h : x ∈ I) : (clip x).val = x := by
  simp [clip,projIcc,max_eq_right h.1,min_eq_right h.2]

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

open ContinuousMap in
lemma squeeze (P : Set Y) [ContractibleSpace P] [PathConnectedSpace Y] (e : Y) :
    ∃ k : I → Y → Y, ContinuousOn (fun z : I × Y ↦ k z.1 z.2) (univ ×ˢ P) ∧
      (∀ y ∈ P, k 0 y = y) ∧ (∀ y ∈ P, k 1 y = e) := by
  classical
  let j : C(P,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨a,ha⟩ := id_nullhomotopic P
  have h : j.Homotopic (.const _ e) :=
    (Homotopic.comp (.refl j) ha).trans
      (homotopic_const_iff.mpr (PathConnectedSpace.joined (j a) e))
  obtain ⟨H⟩ := h
  let k (s : I) (y : Y) := if hy : y ∈ P then H (s,⟨y,hy⟩) else y
  have hk (s : I) (y : Y) (hy : y ∈ P) : k s y = H (s,⟨y,hy⟩) := dif_pos hy
  refine ⟨k,?_,fun y hy ↦ (hk 0 y hy).trans (H.apply_zero _),
    fun y hy ↦ (hk 1 y hy).trans (H.apply_one _)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact (H.continuous.comp (continuous_subtype_val.fst.prodMk
    (continuous_subtype_val.snd.subtype_mk (fun z ↦ z.property.2)))).congr
      (fun z ↦ (hk _ _ z.property.2).symm)

structure Collar (P Q : Set Y) (e : Y) where
  t : C(Y,I)
  left : ∀ y, (t y).val ≤ 1/2 → y ∈ P
  right : ∀ y, 1/2 ≤ (t y).val → y ∈ Q
  out : ∀ y, y ∉ P ∩ Q → (∀ᶠ z in 𝓝 y, t z = 0) ∨ (∀ᶠ z in 𝓝 y, t z = 1)
  base : t e = 0

namespace Collar
variable {P Q : Set Y} {e : Y} (c : Collar P Q e)

lemma across {A : Type} [TopologicalSpace A] (f : A → Y) (r : A → I)
    (hf : Continuous f) (hr : Continuous r)
    (u v : I → Y → Y) (hu : ContinuousOn (fun z : I × Y ↦ u z.1 z.2) (univ ×ˢ P))
    (hv : ContinuousOn (fun z : I × Y ↦ v z.1 z.2) (univ ×ˢ Q))
    (hu0 : ∀ y ∈ P, u 0 y = y) (hv0 : ∀ y ∈ Q, v 0 y = y)
    (s : A → I) (hs : Continuous s)
    (l : ∀ a, (r a).val ≤ 1/2 → f a ∈ P) (g : ∀ a, 1/2 ≤ (r a).val → f a ∈ Q) :
    Continuous fun a ↦ if (r a).val ≤ 1/2 then u (s a * clip (1-2*(r a).val)) (f a)
      else v (s a * clip (2*(r a).val-1)) (f a) := by
  refine continuous_if_le hr.subtype_val continuous_const ?_ ?_ ?_
  · exact hu.comp (show Continuous fun a ↦ (s a * clip (1-2*(r a).val),f a) by
      fun_prop).continuousOn (fun a h ↦ ⟨trivial,l a h⟩)
  · exact hv.comp (show Continuous fun a ↦ (s a * clip (2*(r a).val-1),f a) by
      fun_prop).continuousOn (fun a h ↦ ⟨trivial,g a h⟩)
  · intro a ha
    rw [clip0.mpr (by linarith),clip0.mpr (by linarith),mul_zero,
      hu0 _ (l a ha.le),hv0 _ (g a ha.ge)]

open scoped Classical in
def label (B : Set Y) [Nonempty B] (y : Y) : B :=
  if h : y ∈ B then ⟨y,h⟩ else Classical.arbitrary B

lemma label_in (B : Set Y) [Nonempty B] {y : Y} (h : y ∈ B) :
    label B y = ⟨y,h⟩ := dif_pos h

end Collar
end Ternary
end

noncomputable section
namespace Ternary.Collar
open Set Topology Function Filter
open scoped unitInterval
variable {Y Z A : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace A]
    {P Q : Set Y} {e : Y} (c : Collar P Q e)
variable [Nonempty (P ∩ Q : Set Y)]

lemma mount (ho : IsOpen (P ∩ Q : Set Y)) {f : A → Y} (hf : Continuous f)
    (F : A → I → (P ∩ Q : Set Y) → Z) (h : Continuous fun z : A × I × (P ∩ Q : Set Y) ↦ F z.1 z.2.1 z.2.2)
    (h0 : ∀ a u v, F a 0 u = F a 0 v) (h1 : ∀ a u v, F a 1 u = F a 1 v) :
    Continuous fun a ↦ F a (c.t (f a)) (label (P ∩ Q : Set Y) (f a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases h' : f a ∈ (P ∩ Q : Set Y)
  · have hl : ContinuousOn (label (P ∩ Q : Set Y)) (P ∩ Q : Set Y) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_id.congr fun b ↦ (label_in (P ∩ Q : Set Y) b.property).symm
    exact h.continuousAt.comp (continuousAt_id.prodMk
      ((c.t.continuous.comp hf).continuousAt.prodMk
        ((hl.continuousAt (ho.mem_nhds h')).comp hf.continuousAt)))
  let b := label (P ∩ Q : Set Y) (f a)
  rcases c.out _ h' with hl|hl
  · refine (h.comp (show Continuous fun a : A ↦ (a,(0 : I),b) by
      fun_prop)).continuousAt.congr ?_
    filter_upwards [hf.continuousAt.eventually hl] with z hz
    change c.t (f z) = 0 at hz
    change F z 0 b = _
    rw [hz,h0 z b (label (P ∩ Q : Set Y) (f z))]
  · refine (h.comp (show Continuous fun a : A ↦ (a,(1 : I),b) by
      fun_prop)).continuousAt.congr ?_
    filter_upwards [hf.continuousAt.eventually hl] with z hz
    change c.t (f z) = 1 at hz
    change F z 1 b = _
    rw [hz,h1 z b (label (P ∩ Q : Set Y) (f z))]

variable [Zero Y] [PathConnectedSpace Y] [ContractibleSpace P] [ContractibleSpace Q]

lemma curves (c : Collar P Q (0 : Y)) :
    ∃ x : C((P ∩ Q : Set Y), LP Y), ∃ r : C(Y,Y), (∀ y, r y = x (label (P ∩ Q : Set Y) y) (c.t y)) ∧
      r.Homotopic (.id Y) := by
  obtain ⟨u,hu,hu0,hu1⟩ := squeeze P (0 : Y)
  obtain ⟨v,hv,hv0,hv1⟩ := squeeze Q (0 : Y)
  let k (s t : I) (y : Y) := if t.val ≤ 1/2 then u (s * clip (1-2*t.val)) y
      else v (s * clip (2*t.val-1)) y
  have h0 (y : Y) (h : y ∈ P) : k 1 0 y = 0 := by
    norm_num [k]; rw [clip1.mpr le_rfl,hu1 y h]
  have h1 (y : Y) (h : y ∈ Q) : k 1 1 y = 0 := by
    norm_num [k]; rw [clip1.mpr le_rfl,hv1 y h]
  have hk : Continuous fun z : (P ∩ Q : Set Y) × I ↦ k 1 z.2 z.1.val :=
    across _ _ continuous_fst.subtype_val continuous_snd u v hu hv hu0 hv0
      (fun _ ↦ 1) continuous_const (fun a _ ↦ a.1.property.1) (fun a _ ↦ a.1.property.2)
  let x : C((P ∩ Q : Set Y),LP Y) := ⟨fun a ↦ ⟨⟨fun t ↦ k 1 t a.val,
    hk.comp (continuous_const.prodMk continuous_id)⟩,h0 _ a.property.1,h1 _ a.property.2⟩,
    Path.continuous_uncurry_iff.mp hk⟩
  have hc : Continuous fun z : I × Y ↦ k z.1 (c.t z.2) z.2 :=
    across _ _ continuous_snd (c.t.continuous.comp continuous_snd) u v hu hv hu0 hv0
      _ continuous_fst (fun z ↦ c.left _) (fun z ↦ c.right _)
  let r : C(Y,Y) := ⟨fun y ↦ k 1 (c.t y) y,hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨x,r,?_,ContinuousMap.Homotopic.symm ⟨⟨⟨_,hc⟩,?_,fun _ ↦ rfl⟩⟩⟩
  · intro y
    change k 1 (c.t y) y = k 1 (c.t y) (label (P ∩ Q : Set Y) y).val
    by_cases h : y ∈ (P ∩ Q : Set Y)
    · rw [label_in (P ∩ Q : Set Y) h]
    rcases c.out _ h with hh|hh
    · rw [hh.self_of_nhds,h0 _ (c.left _ (by rw [hh.self_of_nhds]; norm_num)),
        h0 _ (label (P ∩ Q : Set Y) y).property.1]
    · rw [hh.self_of_nhds,h1 _ (c.right _ (by rw [hh.self_of_nhds]; norm_num)),
        h1 _ (label (P ∩ Q : Set Y) y).property.2]
  · intro y
    change k 0 (c.t y) y = y
    unfold k; split
    · rename_i h; rw [zero_mul,hu0 _ (c.left _ h)]
    · rename_i h; rw [zero_mul,hv0 _ (c.right _ (le_of_not_ge h))]

end Ternary.Collar
end

noncomputable section
namespace Ternary.Collar
open Set
open scoped unitInterval
variable {Y : Type} [TopologicalSpace Y] [Zero Y] {P Q : Set Y}

lemma unit [Nonempty (P ∩ Q : Set Y)] [LocallyCompactSpace (P ∩ Q : Set Y)] [PathConnectedSpace Y]
    [ContractibleSpace P] [ContractibleSpace Q] (c : Collar P Q (0 : Y))
    (ho : IsOpen (P ∩ Q : Set Y)) (hsq : ∀ x : C((P ∩ Q : Set Y),LP Y),
    ∃ F : C(I × I, C((P ∩ Q : Set Y) × (P ∩ Q : Set Y),Y)), (∀ t a b, F (0,t) (a,b) = x b t) ∧
      (∀ t a b, F (1,t) (a,b) = x b t) ∧ (∀ t a b, F (t,0) (a,b) = x a t) ∧
      (∀ t a b, F (t,1) (a,b) = x a t)) :
    ∃ m : C(Y × Y,Y), OMA.S_mo_109711.HasHomotopyUnit 0 m := by
  obtain ⟨x,r,hr,hr'⟩ := curves c
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ := hsq x
  let m := fun z : Y × Y ↦ F (c.t z.1,c.t z.2) (label (P ∩ Q : Set Y) z.1,label (P ∩ Q : Set Y) z.2)
  have hm : Continuous m := by
    refine c.mount ho continuous_fst
      (fun z t b ↦ F (t,c.t z.2) (b,label (P ∩ Q : Set Y) z.2)) ?_
      (by intros; rw [h₁,h₁]) (by intros; rw [h₂,h₂])
    refine c.mount ho continuous_fst.snd (fun (z : (Y × Y) × I × (P ∩ Q : Set Y)) t b ↦ F (z.2.1,t) (z.2.2,b))
      (by fun_prop) (by intros; rw [h₃,h₃]) (by intros; rw [h₄,h₄])
  let mul : C(Y × Y,Y) := ⟨m,hm⟩
  have hL : mul.comp ((ContinuousMap.const Y 0).prodMk (.id Y)) = r := by
    apply ContinuousMap.ext; intro y
    change F (c.t 0,c.t y) (label (P ∩ Q : Set Y) 0,label (P ∩ Q : Set Y) y) = r y
    rw [c.base,h₁,hr]
  have hR : mul.comp ((ContinuousMap.id Y).prodMk (.const Y 0)) = r := by
    apply ContinuousMap.ext; intro y
    change F (c.t y,c.t 0) (label (P ∩ Q : Set Y) y,label (P ∩ Q : Set Y) 0) = r y
    rw [c.base,h₃,hr]
  exact ⟨mul,by rw [hL]; exact hr',by rw [hR]; exact hr'⟩
end Ternary.Collar
end

noncomputable section
namespace Ternary.Sus
open Set Topology Function Filter ContinuousMap
open scoped unitInterval
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def M (U : Set V) : Set (ℝ × V) := {p | p.1 < 0 ∨ p.2 ∈ U ∨ 1 < p.1}
def P (U : Set V) : Set (M U) := {p | p.val.1 < 1}
def Q (U : Set V) : Set (M U) := {p | 0 < p.val.1}
abbrev A (U : Set V) := (P U ∩ Q U : Set (M U))
def pole (U : Set V) : M U := ⟨(-1,0), Or.inl (by norm_num)⟩

variable {U : Set V}
theorem op (hU : IsOpen U) : IsOpen (M U) :=
  (isOpen_lt continuous_fst continuous_const).union ((hU.preimage continuous_snd).union
    (isOpen_lt continuous_const continuous_fst))

theorem opP (U : Set V) : IsOpen (P U) :=
  isOpen_lt continuous_subtype_val.fst continuous_const
theorem opQ (U : Set V) : IsOpen (Q U) :=
  isOpen_lt continuous_const continuous_subtype_val.fst

theorem cover (U : Set V) : P U ∪ Q U = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  change y.val.1 < 1 ∨ 0 < y.val.1
  by_cases h : y.val.1 < 1
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le zero_lt_one (le_of_not_gt h))

def lin (x y : ℝ) (s : I) := (1-s.val)*x + s.val*y
@[simp] lemma lin0 (x y : ℝ) : lin x y 0 = x := by simp [lin]
@[simp] lemma lin1 (x y : ℝ) : lin x y 1 = y := by simp [lin]
lemma lin_lt {x y z : ℝ} (hx : x < z) (hy : y < z) (s : I) : lin x y s < z := by
  unfold lin
  rcases s.property.1.eq_or_lt with h|h
  · rw [← h]; simpa using hx
  nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hx.le),
    mul_pos h (sub_pos.mpr hy)]
lemma lt_lin {x y z : ℝ} (hx : z < x) (hy : z < y) (s : I) : z < lin x y s := by
  unfold lin
  rcases s.property.1.eq_or_lt with h|h
  · rw [← h]; simpa using hx
  nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hx.le),
    mul_pos h (sub_pos.mpr hy)]

private lemma side (B : Set (M U))
    (r : ℝ) (hr : ∀ x : V, ∃ h : (r,x) ∈ M U, (⟨(r,x),h⟩ : M U) ∈ B)
    (h : ∀ p : B, ∀ s : I, ∃ h : (lin p.val.val.1 r s,p.val.val.2) ∈ M U,
      (⟨(lin p.val.val.1 r s,p.val.val.2),h⟩ : M U) ∈ B) : ContractibleSpace B := by
  let i : C(V,B) := ⟨fun x ↦ ⟨⟨(r,x),(hr x).choose⟩,(hr x).choose_spec⟩,by fun_prop⟩
  let f : C(B,V) := ⟨fun p ↦ p.val.val.2,by fun_prop⟩
  have e : (ContinuousMap.id B).Homotopic (i.comp f) := by
    refine ⟨⟨⟨fun z ↦ ⟨⟨_,(h z.2 z.1).choose⟩,(h z.2 z.1).choose_spec⟩,
      by unfold lin; fun_prop⟩,?_,?_⟩⟩
    · intro p; exact Subtype.ext (Subtype.ext (Prod.ext (lin0 _ _) rfl))
    · intro p; exact Subtype.ext (Subtype.ext (Prod.ext (lin1 _ _) rfl))
  obtain ⟨x,hx⟩ := ((id_nullhomotopic V).comp_left f).comp_right i
  exact (contractible_iff_id_nullhomotopic B).mpr ⟨x,e.trans hx⟩

instance cP (U : Set V) : ContractibleSpace (P U) := by
  refine side (P U) (-1) (fun _ ↦ ⟨Or.inl (by norm_num),show (-1:ℝ) < 1 by norm_num⟩) ?_
  intro p s
  have hp : p.val.val.1 < 1 := p.property
  refine ⟨?_,lin_lt hp (by norm_num) s⟩
  rcases p.val.property with h|h|h
  · exact Or.inl (lin_lt h (by norm_num) s)
  · exact Or.inr (Or.inl h)
  · exact (lt_asymm hp h).elim

instance cQ (U : Set V) : ContractibleSpace (Q U) := by
  refine side (Q U) 2 (fun _ ↦ ⟨Or.inr (Or.inr (by norm_num)),show (0:ℝ) < 2 by norm_num⟩) ?_
  intro p s
  have hp : 0 < p.val.val.1 := p.property
  refine ⟨?_,lt_lin hp (by norm_num) s⟩
  rcases p.val.property with h|h|h
  · exact (lt_asymm hp h).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (lt_lin h (by norm_num) s))

lemma inside (p : A U) : p.val.val.2 ∈ U := by
  rcases p.val.property with h|h|h
  · exact (lt_asymm p.property.2 h).elim
  · exact h
  · exact (lt_asymm p.property.1 h).elim

def middle (U : Set V) : (A U) ≃ₕ U where
  toFun := ⟨fun p ↦ ⟨_,inside p⟩,by fun_prop⟩
  invFun := ⟨fun x ↦ ⟨⟨(1/2,x.val),Or.inr (Or.inl x.property)⟩,
    show (1:ℝ)/2 < 1 by norm_num,show (0:ℝ) < 1/2 by norm_num⟩,by fun_prop⟩
  right_inv := .refl _
  left_inv := by
    refine ⟨⟨⟨fun z : I × A U ↦ ⟨⟨(lin (1/2) z.2.val.val.1 z.1,z.2.val.val.2),
      Or.inr (Or.inl (inside _))⟩,lin_lt (by norm_num) z.2.property.1 z.1,
      lt_lin (by norm_num) z.2.property.2 z.1⟩,by unfold lin; fun_prop⟩,?_,?_⟩⟩
    · intro p; exact Subtype.ext (Subtype.ext (Prod.ext (lin0 _ _) rfl))
    · intro p; exact Subtype.ext (Subtype.ext (Prod.ext (lin1 _ _) rfl))

def collar (U : Set V) : Collar (P U) (Q U) (pole U) where
  t := ⟨fun p ↦ clip (3*p.val.1-1),by fun_prop⟩
  left y h := by
    change y.val.1 < 1
    by_contra! he
    change (clip (3*y.val.1-1)).val ≤ 1/2 at h
    rw [clip1.mpr (by linarith)] at h
    norm_num at h
  right y h := by
    change 0 < y.val.1
    by_contra! he
    change 1/2 ≤ (clip (3*y.val.1-1)).val at h
    rw [clip0.mpr (by linarith)] at h
    norm_num at h
  out y h := by
    have hh : 1 ≤ y.val.1 ∨ y.val.1 ≤ 0 := by
      change ¬ (y.val.1 < 1 ∧ 0 < y.val.1) at h
      grind
    rcases hh with h|h
    · right
      filter_upwards [(isOpen_lt (continuous_const (y:=(2:ℝ)/3))
        (continuous_subtype_val (p:=fun p ↦ p ∈ M U)).fst).mem_nhds
          (show 2/3 < y.val.1 by linarith)] with z hz
      exact clip1.mpr (by change 2/3 < z.val.1 at hz; linarith)
    · left
      filter_upwards [(isOpen_lt (continuous_subtype_val (p:=fun p ↦ p ∈ M U)).fst
        (continuous_const (y:=(1:ℝ)/3))).mem_nhds (show y.val.1 < 1/3 by linarith)] with z hz
      exact clip0.mpr (by change z.val.1 < 1/3 at hz; linarith)
  base := clip0.mpr (show 3*(-1:ℝ)-1 ≤ 0 by norm_num)
end Ternary.Sus
end

noncomputable section
namespace Ternary
open Set Topology ContinuousMap
open scoped unitInterval
namespace Tel
instance pathS : PathConnectedSpace S where
  nonempty := ⟨0⟩
  joined x y := by
    obtain ⟨a,rfl⟩ := turn_surjective x
    obtain ⟨b,rfl⟩ := turn_surjective y
    exact ⟨turn.subpath a b⟩

lemma join_sp (z : Space) (h : z ∈ spine) : Joined z (pt 0 0 0) := by
  have hc : Continuous fun t : I ↦ slide t z := by unfold slide; apply ray_cont.comp; fun_prop
  exact ⟨⟨⟨_,hc⟩,slide_zero h,slide_one z⟩⟩

instance pathSpace : PathConnectedSpace Space where
  nonempty := ⟨pt 0 0 0⟩
  joined x y := by
    have h (a : Space) : Joined a (pt 0 0 0) := by
      obtain ⟨⟨n,s,z⟩,rfl⟩ := surjective_proj a
      refine ((PathConnectedSpace.joined z (0 : S)).map
        (show Continuous (pt n s) from continuous_proj.comp (show Continuous fun x : S ↦ (n,s,x) by fun_prop))).trans ?_
      exact join_sp _ ⟨n,s,rfl⟩
    exact (h x).trans (h y).symm

lemma pathOfEquiv {X : Type} [TopologicalSpace X] (e : X ≃ₕ Space) :
    PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  have h (x : X) : Joined (e.invFun (e.toFun x)) x :=
    ⟨⟨⟨fun t ↦ H (t,x),by fun_prop⟩,H.apply_zero _,H.apply_one _⟩⟩
  exact ⟨⟨e.invFun (pt 0 0 0)⟩,fun x y ↦ (h x).symm.trans
    (((PathConnectedSpace.joined _ _).map e.invFun.continuous).trans (h y))⟩
end Tel

namespace Sus
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V}

theorem manifold (hU : IsOpen U) :
    ∃ d : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (M U)) := by
  letI : Nonempty (M U) := ⟨pole U⟩
  let d := Module.finrank ℝ (ℝ × V)
  let e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  exact ⟨d,⟨(e.toHomeomorph.isOpenEmbedding.comp
    (op hU).isOpenEmbedding_subtypeVal).singletonChartedSpace⟩⟩

lemma simple (e : U ≃ₕ Tel.Space) : SimplyConnectedSpace (M U) := by
  letI := Tel.pathOfEquiv ((middle U).trans e)
  exact simplyConnected_of_open_simplyConnected_cover (opP U) (opQ U) (cover U)

lemma hspace (hU : IsOpen U) (e : U ≃ₕ Tel.Space) :
    ∃ (a : M U) (m : C(M U × M U,M U)), OMA.S_mo_109711.HasHomotopyUnit a m := by
  letI : Zero (M U) := ⟨pole U⟩
  letI := simple e
  letI : LocallyCompactSpace (M U) := (op hU).locallyCompactSpace
  have ho := (opP U).inter (opQ U)
  letI : LocallyCompactSpace (A U) := ho.locallyCompactSpace
  let E := (middle U).trans e
  letI := Tel.pathOfEquiv E
  refine ⟨0,Collar.unit (collar U) ho ?_⟩
  intro x
  exact Tel.square_of_null x (Tel.comm_transfer (op hU) x E.toFun E.invFun E.left_inv)
end Sus
end Ternary
end

noncomputable section
namespace Ternary
open Function Set Topology CategoryTheory TopologyByExample
open scoped unitInterval

variable {X Y Z R : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CommRing R]

lemma map_comp (g : C(Y,Z)) (f : C(X,Y)) {n : ℕ} (x : SingularHomology R X n) :
    singularHomologyMap R (g.comp f) n x =
    singularHomologyMap R g n (singularHomologyMap R f n x) := by
  rw [singularHomologyMap_comp]; rfl

lemma map_id {n : ℕ} (x : SingularHomology R X n) :
    singularHomologyMap R (.id X) n x = x := by rw [singularHomologyMap_id]; rfl

lemma map_null {f : C(X,Y)} (h : f.Nullhomotopic) {n : ℕ} (hn : 1 ≤ n)
    (x : SingularHomology R X n) : singularHomologyMap R f n x = 0 := by
  obtain ⟨a,ha⟩ := h
  rw [singularHomologyMap_congr_homotopic R ha]
  let j := ContinuousMap.const X ()
  let k := ContinuousMap.const Unit a
  have hh := contractible_singularHomology_subsingleton R (X:=Unit) hn
  change singularHomologyMap R (k.comp j) n x = 0
  rw [map_comp,Subsingleton.elim (singularHomologyMap R j n x) 0,map_zero]

lemma eqv_map (e : ContinuousMap.HomotopyEquiv X Y) (R : Type) [CommRing R] (n : ℕ) :
    Bijective (singularHomologyMap R e.toFun n) :=
  (homotopyEquivSingularHomologyEquiv R e n).bijective

lemma zero_aug {x : SingularHomology R X 0} [PathConnectedSpace X] (f : C(X,Y))
    (h : singularHomologyMap R f 0 x = 0) : x = 0 := by
  have ha := congrArg (singularHomologyZeroAug R Y) h
  rw [singularHomologyZeroAug_naturality, map_zero] at ha
  exact (pathConnectedSingularHomologyZeroEquiv R).injective
    (by simpa only [pathConnectedSingularHomologyZeroEquiv_apply, map_zero] using ha)

lemma parts {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (he : U ∪ V = univ)
    [PathConnectedSpace (U ∩ V : Set X)] (x : SingularHomology R X 1) :
    ∃ u v, singularHomologyMap R (mvInclUToX U) 1 u +
      singularHomologyMap R (mvInclVToX V) 1 v = x := by
  have e := (mayerVietoris_exact_left R hu hv he 0 _).mpr ⟨x,rfl⟩
  obtain ⟨⟨u,v⟩,h⟩ := (mayerVietoris_exact_right R hu hv he 0 x).mp
    (zero_aug (mvInclUVToU U V) (congrArg Prod.fst e))
  exact ⟨u,v,h⟩

namespace Tel

lemma arc : ∃ C : Set S, 0 ∈ C ∧ IsOpen C ∧ ContractibleSpace C := by
  let e := AddCircle.openPartialHomeomorphCoe (1:ℝ) (-1/2)
  have h : (0:ℝ) ∈ e.source := by
    change (0:ℝ) ∈ Ioo (-1/2) (-1/2+1); norm_num
  have ha : (0:S) ∈ e.target := by
    have hh := e.map_source h
    change ((0:ℝ) : S) ∈ _ at hh
    rwa [AddCircle.coe_zero] at hh
  refine ⟨e.target,ha,e.open_target,?_⟩
  exact e.toHomeomorphSourceTarget.contractibleSpace_iff.mp
    ((convex_Ioo _ _).contractibleSpace ⟨0,h⟩)

def plus (f g : C(X,S)) : C(X,S) := ⟨fun z ↦ f z + g z,by fun_prop⟩

lemma plus_vanish (f g : C(X,S)) (hf : f.Homotopic (.const _ 0)) (x : SingularHomology R X 1) :
    singularHomologyMap R (plus f g) 1 x =
    singularHomologyMap R f 1 x + singularHomologyMap R g 1 x := by
  have h : (plus f g).Homotopic g := by
    obtain ⟨p⟩ := hf
    refine ⟨⟨⟨fun z ↦ p z + g z.2,by fun_prop⟩,?_,?_⟩⟩
    · intro z; change p (0,z) + g z = _; rw [p.apply_zero]; rfl
    · intro z; change p (1,z) + g z = _; rw [p.apply_one]; exact zero_add _
  rw [map_null ⟨0,hf⟩ le_rfl,singularHomologyMap_congr_homotopic R h,zero_add]

lemma within_arc {C : Set S} [ContractibleSpace C] (hc : 0 ∈ C)
    (f : C(X,S)) (h : ∀ x, f x ∈ C) : f.Homotopic (.const _ 0) := by
  let g : C(X,C) := ⟨fun x ↦ ⟨f x,h x⟩,f.continuous.subtype_mk h⟩
  obtain ⟨b,hb⟩ := id_nullhomotopic C
  have h' : (ContinuousMap.id C).Homotopic (.const _ (⟨0,hc⟩ : C)) :=
    hb.trans (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _))
  exact ContinuousMap.Homotopic.comp (.refl (mvInclUToX C)) (h'.comp (.refl g))

lemma plus_map (f g : C(X,S)) (x : SingularHomology R X 1) {C : Set S}
    (ho : IsOpen C) (hc : 0 ∈ C) [ContractibleSpace C]
    (h : ∀ z, f z ∈ C ∨ g z ∈ C)
    [PathConnectedSpace (f ⁻¹' C ∩ g ⁻¹' C : Set X)] :
    singularHomologyMap R (plus f g) 1 x =
      singularHomologyMap R f 1 x + singularHomologyMap R g 1 x := by
  obtain ⟨u,v,rfl⟩ := parts (ho.preimage f.continuous) (ho.preimage g.continuous)
    (eq_univ_of_forall h) x
  let i := mvInclUToX (f ⁻¹' C)
  let j := mvInclVToX (g ⁻¹' C)
  have hu := plus_vanish (f.comp i) (g.comp i) (within_arc hc _ (fun z ↦ z.property)) u
  have hv := plus_vanish (g.comp j) (f.comp j) (within_arc hc _ (fun z ↦ z.property)) v
  have he : plus (g.comp j) (f.comp j) = (plus f g).comp j :=
    ContinuousMap.ext fun z ↦ add_comm _ _
  rw [he] at hv
  change singularHomologyMap R ((plus f g).comp i) 1 u = _ at hu
  rw [map_comp,map_comp,map_comp] at hu hv
  rw [map_add,map_add,map_add,hu,hv]
  abel

end Tel
end Ternary
end

noncomputable section
namespace Ternary.Tel
open Set Function TopologyByExample
open scoped unitInterval

variable {R : Type} [CommRing R]

lemma plus_axis (f g : C(S,S)) (h : ∀ z, f z = 0 ∨ g z = 0)
    (x : SingularHomology R S 1) :
    singularHomologyMap R (plus f g) 1 x =
      singularHomologyMap R f 1 x + singularHomologyMap R g 1 x := by
  obtain ⟨C,hc,ho,hC⟩ := arc
  let W : Set (S × S) := {z | z.1 ∈ C ∨ z.2 ∈ C}
  let a : C(W,S) := ⟨fun z ↦ z.val.1,by fun_prop⟩
  let b : C(W,S) := ⟨fun z ↦ z.val.2,by fun_prop⟩
  let T : Set W := a ⁻¹' C ∩ b ⁻¹' C
  let d : C(C × C,T) := ⟨fun z ↦ ⟨⟨(z.1.val,z.2.val),Or.inl z.1.property⟩,
    z.1.property,z.2.property⟩,by fun_prop⟩
  have ht : PathConnectedSpace T := by
    have hd : Surjective d := fun z ↦ ⟨(⟨a z.val,z.property.1⟩,⟨b z.val,z.property.2⟩),rfl⟩
    refine ⟨⟨d (⟨0,hc⟩,⟨0,hc⟩)⟩,fun x y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := hd x
    obtain ⟨y,rfl⟩ := hd y
    exact (PathConnectedSpace.joined x y).map d.continuous
  have inside (z : S) : (f z,g z) ∈ W := by
    change f z ∈ C ∨ g z ∈ C
    rcases h z with e|e
    · exact Or.inl (by rw [e]; exact hc)
    · exact Or.inr (by rw [e]; exact hc)
  let w : C(S,W) := ⟨fun z ↦ ⟨_,inside z⟩,by fun_prop⟩
  have hh := plus_map a b (singularHomologyMap R w 1 x) ho hc (fun z ↦ z.property)
  rw [← map_comp,← map_comp,← map_comp] at hh
  exact hh

lemma loop_hom {p q : LP S} (h : p.Homotopic q) : (loop p).Homotopic (loop q) := by
  obtain ⟨v⟩ := path_conn.mpr h
  refine ⟨⟨⟨fun z ↦ loop (v z.1) z.2,loopEv (v.continuous.comp continuous_fst)
    continuous_snd⟩,?_,?_⟩⟩
  · intro x; change loop (v 0) x = _; rw [v.source]
  · intro x; change loop (v 1) x = _; rw [v.target]

lemma hom_add (p q : LP S) (x : SingularHomology R S 1) :
    singularHomologyMap R (loop (p.trans q)) 1 x =
    singularHomologyMap R (loop p) 1 x + singularHomologyMap R (loop q) 1 x := by
  let a := loop (p.trans (Path.refl 0))
  let b := loop ((Path.refl 0).trans q)
  have e (z : S) : loop (p.trans q) z = a z + b z ∧ (a z = 0 ∨ b z = 0) := by
    obtain ⟨t,rfl⟩ := turn_surjective z
    unfold a b
    simp only [loop_apply,Path.trans_apply]
    split <;> simp
  have he : loop (p.trans q) = plus a b := ContinuousMap.ext fun z ↦ (e z).1
  rw [he,plus_axis a b (fun z ↦ (e z).2)]
  unfold a b
  rw [singularHomologyMap_congr_homotopic R (loop_hom (Path.Homotopic.trans_refl p)),
    singularHomologyMap_congr_homotopic R (loop_hom (Path.Homotopic.refl_trans q))]

lemma degree (x : SingularHomology R S 1) :
    singularHomologyMap R step 1 x = 3 • x := by
  have h : loop turn = ContinuousMap.id S := by
    apply ContinuousMap.ext; intro z
    obtain ⟨t,rfl⟩ := turn_surjective z
    exact loop_apply _ _
  rw [step,tri,hom_add,hom_add,h,map_id]; abel

def circleOne (R : Type) [CommRing R] : SingularHomology R S 1 ≃ₗ[R] R :=
  (homotopyEquivSingularHomologyEquiv R circ.toHomotopyEquiv 1).trans
    (singularHomologyCircleEquiv R).2.1

lemma circleHigh (R : Type) [CommRing R] {n : ℕ} (h : 2 ≤ n) :
    Subsingleton (SingularHomology R S n) := by
  haveI := singularHomology_euclSphere_subsingleton R 1 le_rfl n (by omega) (by omega)
  exact (homotopyEquivSingularHomologyEquiv R
    (circ.trans circleHomeomorphEuclSphereOne).toHomotopyEquiv n).toEquiv.subsingleton
end Ternary.Tel
end

/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
/- 改编自 PointStar 和 CompactHomologySupport。这里的空间都是 Hausdorff 空间。 -/
noncomputable section
open Set Topology CategoryTheory Function
open scoped unitInterval

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every singular homology class is the image of a class on a compact subspace. -/
theorem compact_support_singularHomology (R : Type) [CommRing R] (n : ℕ)
    (x : SingularHomology R X n) :
    ∃ S : Set X, IsCompact S ∧ ∃ y : SingularHomology R S n,
      singularHomologyMap R ⟨Subtype.val, continuous_subtype_val⟩ n y = x := by
  classical
  let K := concreteSingularChainComplex R X
  let e := singularHomologyIsoConcrete R X n
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance (e.hom x)
  let c : ConcreteChain R X n := K.iCycles n z
  let S := ⋃ s ∈ c.support, range s
  let i : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hm : ∀ s ∈ c.support, ∀ t, s t ∈ S := fun s hs t ↦
    mem_iUnion₂.mpr ⟨s, hs, mem_range_self t⟩
  let lift (s : {s // s ∈ c.support}) : C(stdSimplex ℝ (Fin (n + 1)), S) :=
    ⟨fun t ↦ ⟨s.val t, hm _ s.property t⟩, s.val.continuous.subtype_mk (hm _ s.property)⟩
  have hs : IsCompact S :=
    c.support.finite_toSet.isCompact_biUnion fun s _ ↦ isCompact_range s.continuous
  let L := concreteSingularChainComplex R S
  let φ : L ⟶ K := concreteSingularChainMap R i
  let d : ConcreteChain R S n :=
    ∑ s ∈ c.support.attach, Finsupp.single (lift s) (c s.val)
  have hd : (φ.f n) d = c := by
    change concreteMapChain R i n d = c
    simp only [d, map_sum, concreteMapChain_single]
    have he : ∀ s, i.comp (lift s) = s.val := fun s ↦ ContinuousMap.ext fun _ ↦ rfl
    simp_rw [he]
    rw [Finset.sum_attach c.support (fun s ↦ Finsupp.single s (c s))]
    exact Finsupp.sum_single c
  have hd₀ : (L.sc n).g d = 0 := by
    let q := (ComplexShape.down ℕ).next n
    have hi : Injective (φ.f q) := Finsupp.mapDomain_injective fun s t h ↦
      ContinuousMap.ext fun u ↦ Subtype.ext (ContinuousMap.congr_fun h u)
    apply hi
    erw [map_zero]
    change (L.d n q ≫ φ.f q) d = 0
    erw [← φ.comm, ConcreteCategory.comp_apply, hd]
    change (K.iCycles n ≫ K.d n q) z = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  let t : L.cycles n := (L.sc n).moduleCatCyclesIso.inv ⟨d, hd₀⟩
  have ht : L.iCycles n t = d := by
    change (L.sc n).iCycles t = _
    unfold t
    erw [← ConcreteCategory.comp_apply, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  have he : HomologicalComplex.cyclesMap φ n t = z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
      ConcreteCategory.comp_apply, ht]
    exact hd
  let g := singularHomologyIsoConcrete R S n
  refine ⟨S, hs, g.inv (L.homologyπ n t), ?_⟩
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [← hz, ← ConcreteCategory.comp_apply, singularHomologyMap,
    singularHomologyIsoConcrete_naturality, ConcreteCategory.comp_apply]
  change HomologicalComplex.homologyMap φ n (g.hom (g.inv (L.homologyπ n t))) = _
  rw [← ConcreteCategory.comp_apply g.inv, Iso.inv_hom_id, ModuleCat.id_apply,
    ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, he]

end TopologyByExample
end
noncomputable section
open Set Function CategoryTheory

namespace TopologyByExample

universe u

variable {R : Type} [CommRing R] {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]

namespace CompactHomologySupport

/-- A concrete cycle represents zero exactly when it is the boundary of a chain. -/
private theorem class_zero_iff (n : ℕ) (z : (concreteSingularChainComplex R X).cycles n) :
    (concreteSingularChainComplex R X).homologyπ n z = 0 ↔
      ∃ c, concreteBoundary R X n c = (concreteSingularChainComplex R X).iCycles n z := by
  let L := concreteSingularChainComplex R X
  let S := ShortComplex.mk (L.toCycles (n + 1) n) (L.homologyπ n)
    (L.toCycles_comp_homologyπ (n + 1) n)
  have hS : S.Exact := S.exact_of_g_is_cokernel (L.homologyIsCokernel (n + 1) n (by simp))
  have hd (c : ConcreteChain R X (n + 1)) :
      L.iCycles n (L.toCycles (n + 1) n c) = concreteBoundary R X n c := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i,
      concreteSingularChainComplex_d_succ]
    rfl
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := S.moduleCat_exact_iff.mp hS z hz
    exact ⟨c, (hd c).symm.trans (congrArg (L.iCycles n) hc)⟩
  · rintro ⟨c, hc⟩
    have he : L.toCycles (n + 1) n c = z :=
      (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance ((hd c).trans hc)
    rw [← he]
    exact S.moduleCat_zero_apply c

/-- Read the vanishing of a mapped class on a chosen representative of the source. -/
private theorem map_zero_iff (f : C(A, X)) (n : ℕ) (v : SingularHomology R A n)
    (z : (concreteSingularChainComplex R A).cycles n)
    (hz : (concreteSingularChainComplex R A).homologyπ n z =
      (singularHomologyIsoConcrete R A n).hom v) :
    singularHomologyMap R f n v = 0 ↔
      ∃ c, concreteBoundary R X n c =
        concreteMapChain R f n ((concreteSingularChainComplex R A).iCycles n z) := by
  let e := singularHomologyIsoConcrete R X n
  let φ := concreteSingularChainMap R f
  have hnat : singularHomologyMap R f n ≫ e.hom =
      (singularHomologyIsoConcrete R A n).hom ≫ HomologicalComplex.homologyMap φ n :=
    singularHomologyIsoConcrete_naturality R f n
  have hinj := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [← hinj.eq_iff, map_zero, ← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply,
    ← hz, ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, class_zero_iff, ← ConcreteCategory.comp_apply,
    HomologicalComplex.cyclesMap_i]
  rfl

/-- Take a single compact Hausdorff image containing the map and every simplex in a chain. -/
private theorem support [CompactSpace A] [T2Space A] [T2Space X]
    (f : C(A, X)) {m : ℕ} (c : ConcreteChain R X m) :
    ∃ K : Set X, IsCompact K ∧ IsClosed K ∧ T2Space K ∧ range f ⊆ K ∧
      ∃ d : ConcreteChain R K m, concreteMapChain R (mvInclUToX K) m d = c := by
  classical
  let Δ := stdSimplex ℝ (Fin (m + 1))
  let p : A ⊕ (Σ _ : ↥c.support, Δ) → X := Sum.elim f fun y ↦ y.1.val y.2
  have hp : Continuous p :=
    continuous_sum_dom.mpr ⟨f.continuous, continuous_sigma_iff.mpr fun s ↦ s.val.continuous⟩
  let K := range p
  refine ⟨K, isCompact_range hp, (isCompact_range hp).isClosed,
    inferInstance, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · have hmem (s : ↥c.support) (x : Δ) : s.val x ∈ K := ⟨.inr ⟨s, x⟩, rfl⟩
    let lift (s : ↥c.support) : C(Δ, K) :=
      ⟨fun x ↦ ⟨s.val x, hmem s x⟩, s.val.continuous.subtype_mk _⟩
    refine ⟨∑ s ∈ c.support.attach, Finsupp.single (lift s) (c s.val), ?_⟩
    have hcomp (s : ↥c.support) : (mvInclUToX K).comp (lift s) = s.val := rfl
    simp only [map_sum, concreteMapChain_single, hcomp]
    rw [Finset.sum_attach c.support (fun s ↦ Finsupp.single s (c s))]
    exact c.sum_single

end CompactHomologySupport

open CompactHomologySupport in
/-- If a map from a compact Hausdorff space to a weak Hausdorff space kills a singular
homology class, it already kills it in a closed compact Hausdorff subspace. -/
theorem compact_homology_support [CompactSpace A] [T2Space A] [T2Space X]
    (f : C(A, X)) (n : ℕ) (v : SingularHomology R A n) (h : singularHomologyMap R f n v = 0) :
    ∃ K : Set X, IsCompact K ∧ IsClosed K ∧ T2Space K ∧
      ∃ g : C(A, K), (∀ a, (g a).val = f a) ∧ singularHomologyMap R g n v = 0 := by
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective ((concreteSingularChainComplex R A).homologyπ n)).mp
      inferInstance ((singularHomologyIsoConcrete R A n).hom v)
  obtain ⟨c, hc⟩ := (map_zero_iff f n v z hz).mp h
  obtain ⟨K, hK, hcl, hT, hf, d, hd⟩ := support f c
  let g : C(A, K) := ⟨fun a ↦ ⟨f a, hf (mem_range_self a)⟩, f.continuous.subtype_mk _⟩
  refine ⟨K, hK, hcl, hT, g, fun _ ↦ rfl, (map_zero_iff g n v z hz).mpr ⟨d, ?_⟩⟩
  let ι := mvInclUToX K
  have hinj : Injective (concreteMapChain R ι n) :=
    Finsupp.mapDomain_injective fun _ _ he ↦
      ContinuousMap.ext fun t ↦ Subtype.ext (ContinuousMap.congr_fun he t)
  apply hinj
  rw [← LinearMap.comp_apply, ← concreteBoundary_comp_mapChain, LinearMap.comp_apply, hd, hc,
    ← LinearMap.comp_apply (concreteMapChain R ι n), ← concreteMapChain_comp]
  rfl

end TopologyByExample
end

/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
/- 改编自 DyadicTelescope/Push。只在去掉锥顶后的开集上向前移动。 -/
noncomputable section
namespace Ternary.Tel
open Function Set Topology
open scoped unitInterval

def cap : Set Space := {z | height z < 1}
def tail : Set Space := {z | 0 < height z}
abbrev belt := (cap ∩ tail : Set Space)
lemma capOp : IsOpen cap := isOpen_lt height.continuous continuous_const
lemma tailOp : IsOpen tail := isOpen_lt continuous_const height.continuous
lemma both : cap ∪ tail = univ := by
  apply eq_univ_of_forall; intro z
  change height z < 1 ∨ 0 < height z
  by_cases h : height z < 1
  · exact Or.inl h
  · exact Or.inr (zero_lt_one.trans_le (le_of_not_gt h))

lemma cont_piece {Y : Type} [TopologicalSpace Y] {D : Set Space} (ho : IsOpen D)
    {F : I × D → Y} (G : I × Params → Y) (hg : Continuous G)
    (h : ∀ t a (ha : proj a ∈ D), F (t,⟨proj a,ha⟩) = G (t,a)) : Continuous F := by
  apply (quotient.restrictPreimage_isOpen ho).continuous_lift_prod_right
  exact (hg.comp (continuous_fst.prodMk continuous_snd.subtype_val)).congr
    (fun z ↦ (h z.1 z.2.val z.2.property).symm)

lemma agree {Y : Type} (f : Params → Y) (h : ∀ n x, f (n,1,x) = f (n+1,0,step x))
    {a b : Params} (ha : proj a ∈ tail) (e : proj a = proj b) : f a = f b := by
  let g := fun z ↦ if 0 < height (proj z) then f z else f a
  have hg (n : ℕ) (x : S) : g (n,1,x) = g (n+1,0,step x) := by
    unfold g
    rw [h,show proj (n,1,x) = proj (n+1,0,step x) from seam n x]
  have h' (x : S) : g (0,0,x) = g (0,0,0) := by
    have hh (y : S) : height (proj (0,0,y)) = 0 := by change height (pt 0 0 y) = 0; simp
    simp [g,hh]
  have hh := compatible g hg h' e
  change 0 < height (proj a) at ha
  simpa only [g,← e,ha,if_true] using hh

def move (n : ℕ) (t : I) (a : Params) : Space :=
  if a.1 < n then pt n t (step^[n - a.1] a.2.2)
  else if a.1 = n then pt n (max t a.2.1) a.2.2
  else proj a

private theorem crossing (n : ℕ) (t : I) (m : ℕ) (x : S) :
    move n t (m, 1, x) = move n t (m + 1, 0, step x) := by
  rcases lt_trichotomy m n with h | rfl | h
  · have he : n - m = (n - (m + 1)) + 1 := by omega
    rcases (Nat.succ_le_iff.mpr h).eq_or_lt with rfl | h'
    · simp [move]
    · simp [move, h, h', he, iterate_succ_apply]
  · simpa [move, max_eq_right (show t ≤ (1 : I) from t.property.2), show ¬ m + 1 < m by omega,
      show m + 1 ≠ m by omega, pt] using seam m x
  · simpa [move, not_lt.mpr h.le, h.ne', show ¬ m + 1 < n by omega,
      show m + 1 ≠ n by omega, pt] using seam m x

lemma move_mem (n : ℕ) (t : I) (a : Params) (ha : proj a ∈ tail) : move n t a ∈ tail := by
  rcases a with ⟨m,s,x⟩
  change 0 < height (pt m s x) at ha
  rw [height_pt] at ha
  unfold move
  dsimp only
  split
  · rename_i h
    change 0 < height (pt n t _)
    rw [height_pt]
    exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.zero_le m|>.trans_lt h)) t.property.1
  split
  · rename_i e; subst m
    change 0 < height (pt n _ _)
    rw [height_pt]
    exact ha.trans_le (add_le_add_right (show (s:ℝ) ≤ (max t s).val from le_max_right _ _) _)
  exact ha

def push (n : ℕ) (t : I) (z : tail) : tail :=
  ⟨move n t (pick z.val),move_mem n t _ (by rw [pick_spec _]; exact z.property)⟩

lemma push_proj (n : ℕ) (t : I) (a : Params) (ha : proj a ∈ tail) :
    (push n t ⟨proj a,ha⟩).val = move n t a :=
  (agree _ (crossing n t) ha (pick_spec _).symm).symm

lemma push_pt (n : ℕ) (t : I) (m : ℕ) (s : I) (x : S) (h : pt m s x ∈ tail) :
    (push n t ⟨pt m s x,h⟩).val = if m < n then pt n t (step^[n - m] x)
      else if m = n then pt n (max t s) x else pt m s x :=
  push_proj _ _ (m,s,x) h

lemma move_cont (n : ℕ) : Continuous fun z : I × Params ↦ move n z.1 z.2 := by
  suffices h : Continuous (fun z : ℕ × I × I × S ↦ move n z.2.1 (z.1, z.2.2)) from
    h.comp (show Continuous (fun z : I × Params ↦ (z.2.1, z.1, z.2.2)) by fun_prop)
  apply continuous_prod_of_discrete_left.mpr
  intro m
  by_cases h : m < n
  · simp only [move, h, ite_true]
    exact (continuous_pt n).comp
      (continuous_fst.prodMk ((step.continuous.iterate _).comp continuous_snd.snd))
  by_cases he : m = n
  · simp only [move, he, lt_self_iff_false, ite_false, ite_true]
    exact (continuous_pt n).comp
      ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)
  · simp only [move, h, he, ite_false]
    exact (continuous_pt m).comp continuous_snd

lemma push_cont (n : ℕ) : Continuous fun z : I × tail ↦ push n z.1 z.2 := by
  apply continuous_induced_rng.mpr
  exact cont_piece tailOp _ (move_cont n) (push_proj n)

lemma beginning (z : tail) : push 0 0 z = z := by
  rcases z with ⟨z,hz⟩
  obtain ⟨⟨m,s,x⟩,rfl⟩ := surjective_proj z
  apply Subtype.ext
  rw [push_proj]
  simp only [move,Nat.not_lt_zero,ite_false]
  split <;> simp_all [pt]

lemma finish (n : ℕ) (z : tail) : push n 1 z = push (n+1) 0 z := by
  rcases z with ⟨z,hz⟩
  obtain ⟨⟨m,s,x⟩,rfl⟩ := surjective_proj z
  apply Subtype.ext
  change (push n 1 ⟨pt m s x,hz⟩).val = (push (n+1) 0 ⟨pt m s x,hz⟩).val
  erw [push_pt,push_pt]
  rcases lt_trichotomy m n with h | rfl | h
  · rw [if_pos h, if_pos (by omega), seam, show n + 1 - m = n - m + 1 by omega,
      iterate_succ_apply']
  · simp [max_eq_left (show (1 : I) ≥ s from s.property.2), seam]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), max_eq_right
      (show (0 : I) ≤ s from s.property.1)]
    split <;> simp_all

def shift (n : ℕ) : C(tail,tail) :=
  ⟨push n 0,(push_cont n).comp (continuous_const.prodMk continuous_id)⟩

lemma shift_id (n : ℕ) : (shift n).Homotopic (.id _) := by
  induction n with
  | zero =>
      have e : shift 0 = .id _ := ContinuousMap.ext beginning
      rw [e]
  | succ n ih =>
      have h : (shift n).Homotopic (shift (n+1)) :=
        ⟨⟨⟨_,push_cont n⟩,fun _ ↦ rfl,finish n⟩⟩
      exact h.symm.trans ih

def level (n : ℕ) : C(S,tail) :=
  ⟨fun z ↦ ⟨node n z,by change 0 < height (pt (n+1) 0 z); simp; positivity⟩,
    (continuous_node n).subtype_mk _⟩

lemma level_inj (n : ℕ) : Injective (level n) := by
  intro x y h
  have e : pt (n+1) 0 x = pt (n+1) 0 y := congrArg Subtype.val h
  exact ((inside zero_ne_one zero_ne_one e).2.2).resolve_right (by simp)

lemma shift_level {m n : ℕ} (h : m ≤ n) (x : S) :
    shift (n+1) (level m x) = level n (step^[n-m] x) := by
  apply Subtype.ext
  change (push (n+1) 0 ⟨pt (m+1) 0 x,_⟩).val = pt (n+1) 0 _
  erw [push_pt]
  rcases h.eq_or_lt with rfl|h <;> simp [*]

lemma factor {X : Type} [TopologicalSpace X] [CompactSpace X] (f : C(X,tail)) (m : ℕ) :
    ∃ n ≥ m, ∃ g : C(X,S), (level n).comp g = (shift (n+1)).comp f := by
  obtain ⟨r,hr⟩ := (isCompact_range (show Continuous fun p ↦ height (f p).val by fun_prop)).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt r
  let n := max m N
  have hn : r < (↑(n+1) : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr ((le_max_right m N).trans (Nat.le_succ _)))
  have hh (z : tail) (hz : height z.val ≤ r) :
      ∃ x, level n x = shift (n+1) z := by
    rcases z with ⟨z,hz'⟩
    obtain ⟨⟨k,s,x⟩,rfl⟩ := surjective_proj z
    have he : (k : ℝ) + s.val ≤ r := hz
    have hk : k < n+1 := by exact_mod_cast (show (k:ℝ) < ↑(n+1) by linarith [s.property.1])
    refine ⟨step^[n+1-k] x,Subtype.ext ?_⟩
    change pt (n+1) 0 _ = (push (n+1) 0 ⟨pt k s x,hz'⟩).val
    erw [push_pt,if_pos hk]
  choose g hg using fun p ↦ hh (f p) (hr (mem_range_self p))
  have hc : Continuous g := by
    have emb := (level n).continuous.isClosedEmbedding (level_inj n)
    apply emb.isEmbedding.continuous_iff.mpr
    exact ((shift (n+1)).continuous.comp f.continuous).congr (fun p ↦ (hg p).symm)
  exact ⟨n,le_max_left _ _,⟨g,hc⟩,ContinuousMap.ext hg⟩

end Ternary.Tel
end

noncomputable section
namespace Ternary.Tel
open Function Set Topology
open scoped unitInterval

lemma low_pt (s : I) (x : S) : height (pt 0 s x) = s.val := by simp
lemma low {a : Params} (ha : proj a ∈ cap) : a.1 = 0 ∧ a.2.1.val < 1 := by
  change (a.1:ℝ) + a.2.1.val < 1 at ha
  have h : (a.1:ℝ) < 1 := by linarith [a.2.1.property.1]
  have hh : a.1 < 1 := by exact_mod_cast h
  exact ⟨by omega,by linarith [Nat.cast_nonneg (α:=ℝ) a.1]⟩

lemma low_pick {y : Space} (h : y ∈ cap) :
    pt 0 (pick y).2.1 (pick y).2.2 = y ∧ (pick y).2.1.val < 1 := by
  have hl := low (a:=pick y) (by rw [pick_spec]; exact h)
  refine ⟨?_,hl.2⟩
  rw [← hl.1]
  exact pick_spec y

lemma cap_eq (a : Params) (ha : proj a ∈ cap) :
    (pick (proj a)).2.1 = a.2.1 ∧ ((pick (proj a)).2.2 = a.2.2 ∨ a.2.1 = 0) := by
  obtain ⟨h,k⟩ := low_pick ha
  have e := inside (unitInterval.coe_ne_one.mp k.ne)
    (unitInterval.coe_ne_one.mp (low ha).2.ne) (show pt 0 _ _ = pt a.1 a.2.1 a.2.2 from h)
  exact ⟨e.2.1,e.2.2.imp_right fun hh ↦ e.2.1.symm.trans hh.2⟩

instance capContr : ContractibleSpace cap := by
  let o : cap := ⟨pt 0 0 0,by change height (pt 0 0 0) < 1; simp⟩
  let H (t : I) (z : cap) := pt 0 (t * (pick z.val).2.1) (pick z.val).2.2
  have hm (t : I) (z : cap) : H t z ∈ cap := by
    change height (pt 0 _ _) < 1
    rw [low_pt]
    exact lt_of_le_of_lt (show (t * (pick z.val).2.1).val ≤ (pick z.val).2.1.val from
      unitInterval.mul_le_right) (low_pick z.property).2
  have hc : Continuous fun z : I × cap ↦ H z.1 z.2 := by
    refine cont_piece capOp (fun z ↦ pt 0 (z.1 * z.2.2.1) z.2.2.2) (pt_cont continuous_const (by fun_prop) continuous_snd.snd.snd) ?_
    intro t a ha
    change pt 0 (t * (pick (proj a)).2.1) (pick (proj a)).2.2 = pt 0 (t * a.2.1) a.2.2
    obtain ⟨e,h⟩ := cap_eq a ha
    rw [e]
    rcases h with h|h
    · rw [h]
    · rw [h,mul_zero,start,start a.2.2]
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨o,
    ContinuousMap.Homotopic.symm ⟨⟨⟨_,hc.subtype_mk (fun z ↦ hm z.1 z.2)⟩,?_,?_⟩⟩⟩
  · intro z; apply Subtype.ext
    change pt 0 (0 * _) _ = pt 0 0 0
    rw [zero_mul,start]
  · intro z; apply Subtype.ext
    change pt 0 (1 * _) _ = z.val
    rw [one_mul]; exact (low_pick z.property).1

lemma belt_spec (a : Params) (ha : proj a ∈ belt) : pick (proj a) = a := by
  obtain ⟨e,h⟩ := cap_eq a ha.1
  have he : a.1 = 0 := (low ha.1).1
  have he' : (pick (proj a)).1 = 0 :=
    (low (a:=pick (proj a)) (by rw [pick_spec]; exact ha.1)).1
  refine Prod.ext (he'.trans he.symm) (Prod.ext e (h.resolve_right ?_))
  intro hs
  have hh : 0 < (a.1 : ℝ) + a.2.1.val := ha.2
  simp [he,hs] at hh

lemma pickB : Continuous fun z : belt ↦ pick z.val := by
  rw [(quotient.restrictPreimage_isOpen (capOp.inter tailOp)).continuous_iff]
  exact continuous_subtype_val.congr (fun z ↦ (belt_spec z.val z.property).symm)

def idx : C(belt,S) := ⟨fun z ↦ (pick z.val).2.2,pickB.snd.snd⟩
def midPt : I := ⟨1/2,by norm_num⟩
lemma circle_mem (x : S) : pt 0 midPt x ∈ belt := by
  change height (pt 0 midPt x) < 1 ∧ 0 < height (pt 0 midPt x)
  rw [low_pt]; norm_num [midPt]

def circle : C(S,belt) :=
  ⟨fun x ↦ ⟨pt 0 midPt x,circle_mem x⟩,
    (pt_cont continuous_const continuous_const continuous_id).subtype_mk circle_mem⟩

lemma mid_mem (z : belt) (s : I) :
    pt 0 (Icc.convexComb midPt (pick z.val).2.1 s) (idx z) ∈ belt := by
  obtain ⟨he,hl⟩ := low_pick z.property.1
  have hh : 0 < (pick z.val).2.1.val := by
    rw [← low_pt _ (pick z.val).2.2,he]
    exact z.property.2
  change height (pt 0 _ _) < 1 ∧ 0 < height (pt 0 _ _)
  rw [low_pt]
  exact ⟨Sus.lin_lt (show (1:ℝ)/2 < 1 by norm_num) hl s,
    Sus.lt_lin (show 0 < (1:ℝ)/2 by norm_num) hh s⟩

def beltEq : ContinuousMap.HomotopyEquiv belt S where
  toFun := idx
  invFun := circle
  left_inv := by
    refine ⟨⟨⟨fun z : I × belt ↦ ⟨_,mid_mem z.2 z.1⟩,?_⟩,?_,?_⟩⟩
    · have hc : Continuous fun z : I × belt ↦ Icc.convexComb midPt (pick z.2.val).2.1 z.1 :=
        Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk ((pickB.snd.fst.comp continuous_snd).prodMk continuous_fst))
      exact (pt_cont continuous_const hc (idx.continuous.comp continuous_snd)).subtype_mk _
    · intro z
      apply Subtype.ext
      change pt 0 (Icc.convexComb _ _ 0) _ = _
      rw [Icc.convexComb_zero]; rfl
    · intro z
      apply Subtype.ext
      change pt 0 (Icc.convexComb _ _ 1) _ = _
      rw [Icc.convexComb_one]; exact (low_pick z.property.1).1
  right_inv := by
    have e : idx.comp circle = .id S := by
      apply ContinuousMap.ext; intro x
      exact congrArg (fun a : Params ↦ a.2.2) (belt_spec (0,midPt,x) (circle x).property)
    rw [e]

instance pathBelt : PathConnectedSpace belt := by
  obtain ⟨H⟩ := beltEq.left_inv
  have h (x : belt) : Joined (circle (idx x)) x :=
    ⟨⟨⟨fun t ↦ H (t,x),by fun_prop⟩,H.apply_zero _,H.apply_one _⟩⟩
  exact ⟨⟨circle 0⟩,fun x y ↦ (h x).symm.trans
    (((PathConnectedSpace.joined _ _).map circle.continuous).trans (h y))⟩

def inclB : C(belt,tail) := ⟨fun z ↦ ⟨z.val,z.property.2⟩,by fun_prop⟩
lemma shift_belt : (shift 1).comp inclB = (level 0).comp (step.comp idx) := by
  apply ContinuousMap.ext
  rintro ⟨z,hz⟩
  obtain ⟨⟨n,t,x⟩,rfl⟩ := surjective_proj z
  have hn : n = 0 := (low hz.1).1
  subst n
  apply Subtype.ext
  change (push 1 0 ⟨proj (0,t,x),hz.2⟩).val = pt 1 0 (step (pick (proj (0,t,x))).2.2)
  rw [push_proj,belt_spec _ hz]; rfl

end Ternary.Tel
end

noncomputable section
namespace Ternary.Tel
open Set Function TopologyByExample
open scoped unitInterval

variable {R : Type} [CommRing R] {n : ℕ}

lemma shifted (m : ℕ) (x : SingularHomology R tail n) :
    singularHomologyMap R (shift m) n x = x := by
  rw [singularHomologyMap_congr_homotopic R (shift_id m),map_id]

lemma reaches (x : SingularHomology R tail n) :
    ∃ m y, singularHomologyMap R (level m) n y = x := by
  obtain ⟨K,hK,y,rfl⟩ := compact_support_singularHomology R n x
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let i := mvInclUToX K
  obtain ⟨m,_,g,he⟩ := factor i 0
  refine ⟨m,singularHomologyMap R g n y,?_⟩
  rw [← map_comp,he,map_comp,shifted]
  rfl

lemma step_iso (hn : 1 ≤ n) : Bijective (singularHomologyMap ℚ step n) := by
  rcases hn.eq_or_lt with rfl|hl
  · let e := circleOne ℚ
    have H (x : SingularHomology ℚ S 1) :
        e (singularHomologyMap ℚ step 1 x) = 3 * e x := by
      rw [degree,map_nsmul,nsmul_eq_mul]; norm_num
    constructor
    · intro x y h
      apply e.injective
      have he := congrArg e h
      rw [H,H] at he
      linarith
    · intro y
      refine ⟨e.symm (e y / 3),e.injective ?_⟩
      rw [H,e.apply_symm_apply]; ring
  · have := circleHigh ℚ hl
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun x ↦ ⟨x,Subsingleton.elim _ _⟩⟩

def iter (m : ℕ) : C(S,S) := ⟨step^[m],step.continuous.iterate _⟩
lemma iter_iso (hn : 1 ≤ n) (m : ℕ) :
    Bijective (singularHomologyMap ℚ (iter m) n) := by
  induction m with
  | zero =>
    change Bijective (singularHomologyMap ℚ (.id S) n)
    rw [singularHomologyMap_id]; exact bijective_id
  | succ k ih =>
    have e : iter (k+1) = step.comp (iter k) :=
      ContinuousMap.ext (fun x ↦ iterate_succ_apply' step k x)
    rw [e,singularHomologyMap_comp]
    exact (step_iso hn).comp ih

lemma first_shift (m : ℕ) :
    (shift (m+1)).comp (level 0) = (level m).comp (iter m) :=
  ContinuousMap.ext fun x ↦ shift_level (Nat.zero_le m) x

lemma level_iso (hn : 1 ≤ n) : Bijective (singularHomologyMap ℚ (level 0) n) := by
  constructor
  · suffices h : ∀ x, singularHomologyMap ℚ (level 0) n x = 0 → x = 0 from
      fun x y he ↦ sub_eq_zero.mp (h _ (by rw [map_sub,he,sub_self]))
    intro x hx
    obtain ⟨K,hK,_,_,g,hg,hz⟩ := compact_homology_support _ _ _ hx
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let i := mvInclUToX K
    obtain ⟨m,_,f,hf⟩ := factor i 0
    have h : f.comp g = iter m := by
      apply ContinuousMap.ext; intro a; apply level_inj m
      exact (DFunLike.congr_fun hf (g a)).trans
        ((congrArg (shift (m+1)) (hg a)).trans (DFunLike.congr_fun (first_shift m) a))
    apply (iter_iso hn m).injective
    rw [← h,map_comp,hz,map_zero,map_zero]
  · intro x
    obtain ⟨m,y,rfl⟩ := reaches x
    obtain ⟨z,rfl⟩ := (iter_iso hn m).surjective y
    refine ⟨z,?_⟩
    rw [← map_comp,← first_shift,map_comp,shifted]

lemma belt_map (x : SingularHomology R belt n) :
    singularHomologyMap R inclB n x =
    singularHomologyMap R (level 0) n (singularHomologyMap R step n
      (singularHomologyMap R idx n x)) := by
  rw [← shifted 1 (singularHomologyMap R inclB n x),← map_comp,shift_belt,map_comp,map_comp]

lemma belt_iso (hn : 1 ≤ n) : Bijective (singularHomologyMap ℚ inclB n) := by
  have e : (fun x ↦ singularHomologyMap ℚ inclB n x) =
      (singularHomologyMap ℚ (level 0) n) ∘ (singularHomologyMap ℚ step n) ∘
        (singularHomologyMap ℚ idx n) := funext belt_map
  exact (congrArg Bijective e).mpr ((level_iso hn).comp ((step_iso hn).comp (eqv_map beltEq ℚ n)))

lemma belt_mod (x : SingularHomology (ZMod 3) belt 1) :
    singularHomologyMap (ZMod 3) inclB 1 x = 0 := by
  rw [belt_map,degree]
  have h (y : SingularHomology (ZMod 3) S 1) : 3 • y = 0 := by
    apply (circleOne _).injective
    rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self]
    simp
  rw [h,map_zero]

end Ternary.Tel
end

noncomputable section
namespace Ternary
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologyByExample

namespace Tel

lemma rational {m : ℕ} (hm : 1 ≤ m) : Subsingleton (SingularHomology ℚ Space m) := by
  cases m with
  | zero => omega
  | succ n =>
    have hi : Function.Injective (singularHomologyMap ℚ inclB n) := by
      by_cases hn : n = 0
      · subst n
        intro x y e
        exact sub_eq_zero.mp (zero_aug inclB (x:=x-y) (by rw [map_sub,e,sub_self]))
      exact (belt_iso (by omega)).injective
    have hc := contractible_singularHomology_subsingleton ℚ (X:=cap) (n:=n+1) (by omega)
    have hx (x : SingularHomology ℚ Space (n+1)) : x = 0 := by
      let d := mayerVietorisBoundary ℚ capOp tailOp both n
      have h0 : d x = 0 := by
        have ha := (mayerVietoris_exact_left ℚ capOp tailOp both n (d x)).mpr ⟨x,rfl⟩
        have hb : -singularHomologyMap ℚ inclB n (d x) = 0 := congrArg Prod.snd ha
        exact hi ((neg_eq_zero.mp hb).trans (map_zero _).symm)
      obtain ⟨⟨a,b⟩,hab⟩ := (mayerVietoris_exact_right ℚ capOp tailOp both n x).mp h0
      obtain ⟨y,hy⟩ := (belt_iso (n:=n+1) (by omega)).surjective (-b)
      rw [← hab]
      refine (mayerVietoris_exact_mid ℚ capOp tailOp both (n+1) (a,b)).mpr ⟨y,?_⟩
      exact Prod.ext (Subsingleton.elim _ _) (show -singularHomologyMap ℚ inclB (n+1) y = b by
        rw [hy,neg_neg])
    exact ⟨fun x y ↦ (hx x).trans (hx y).symm⟩

lemma nonzero : ¬ Subsingleton (SingularHomology (ZMod 3) Space 2) := by
  intro hz
  let R := ZMod 3
  let e := (homotopyEquivSingularHomologyEquiv R beltEq 1).trans (circleOne R)
  let x := e.symm 1
  have hc := contractible_singularHomology_subsingleton R (X:=cap) (n:=1) le_rfl
  have h : mayerVietorisIn R cap tail 1 x = 0 :=
    Prod.ext (Subsingleton.elim _ _) (show -singularHomologyMap R inclB 1 x = 0 by
      rw [belt_mod,neg_zero])
  obtain ⟨y,hy⟩ := (mayerVietoris_exact_left R capOp tailOp both 1 x).mp h
  have he : x = 0 := hy.symm.trans (by rw [Subsingleton.elim y 0,map_zero])
  exact one_ne_zero (e.apply_symm_apply 1 |>.symm.trans
    ((congrArg e he).trans (map_zero _)))

end Tel

namespace Sus
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}

lemma rational (e : ContinuousMap.HomotopyEquiv U Tel.Space) (n : ℕ) (hn : 0 < n) :
    Subsingleton (SingularHomology ℚ (M U) n) := by
  have h := Tel.pathOfEquiv ((middle U).trans e)
  cases n with
  | zero => omega
  | succ n =>
    by_cases h0 : n = 0
    · subst n
      exact mayerVietoris_trivial_H1_of_pathConnected_inter ℚ (opP U) (opQ U) (cover U)
    have hh : 1 ≤ n := by omega
    have h' := Tel.rational hh
    exact ((mayerVietorisIsoOfContractibleCover ℚ (opP U) (opQ U) (cover U) hh).trans
      (homotopyEquivSingularHomologyEquiv ℚ ((middle U).trans e) n)).toEquiv.subsingleton

lemma noncontr (e : ContinuousMap.HomotopyEquiv U Tel.Space) : ¬ ContractibleSpace (M U) := by
  intro h
  have h' := contractible_singularHomology_subsingleton (ZMod 3) (X:=M U) (n:=3) (by decide)
  apply Tel.nonzero
  exact ((mayerVietorisIsoOfContractibleCover (ZMod 3) (opP U) (opQ U) (cover U)
    (n:=2) (by decide)).trans
    (homotopyEquivSingularHomologyEquiv (ZMod 3) ((middle U).trans e) 2)).symm.toEquiv.subsingleton

lemma zeroQ (e : ContinuousMap.HomotopyEquiv U Tel.Space) (n : ℕ) (hn : 0 < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (M U))) := by
  let i : ModuleCat.of ℚ (ULift.{0} ℚ) ≅ ModuleCat.of ℚ ℚ :=
    (ULift.moduleEquiv (R:=ℚ)).toModuleIso
  let j := ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).mapIso i).app (TopCat.of (M U))
  have h := rational e n hn
  exact ModuleCat.isZero_iff_subsingleton.mpr j.symm.toLinearEquiv.toEquiv.subsingleton

end Sus
end Ternary
end

noncomputable section
namespace Ternary.Tel.Thick
open Set Function Topology Filter
open scoped unitInterval InnerProductSpace
abbrev V := ℂ × ℂ
abbrev Amb := ℝ × V

lemma vn (x : S) : vec x ≠ 0 := Circle.coe_ne_zero _
lemma nv (x : S) : ‖vec x‖ = 1 := Circle.norm_coe _

lemma normalized {z : ℂ} (h : z ≠ 0) : ‖z‖⁻¹ • z ∈ (Metric.sphere (0 : ℂ) 1) := by
  rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def dir (z : ℂ) : S :=
  if h : z = 0 then 0 else circ.symm ⟨_,normalized h⟩

lemma vd {z : ℂ} (h : z ≠ 0) : vec (dir z) = ‖z‖⁻¹ • z := by
  unfold vec dir; rw [dif_neg h]; exact congrArg Subtype.val (circ.apply_symm_apply ⟨_,normalized h⟩)

@[simp] lemma dv (x : S) : dir (vec x) = x := by
  apply vec_inj
  rw [vd (vn x),nv,inv_one,one_smul]

lemma ds {z : ℂ} (h : z ≠ 0) {r : ℝ} (hr : 0 < r) : dir (r • z) = dir z := by
  apply vec_inj
  rw [vd (smul_ne_zero hr.ne' h),vd h,norm_smul,Real.norm_of_nonneg hr.le,
    smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

lemma dc {Z : Type} [TopologicalSpace Z] {f : Z → ℂ} (hf : Continuous f)
    (h : ∀ z, f z ≠ 0) : Continuous fun z ↦ dir (f z) := by
  have hn : Continuous fun z ↦ ‖f z‖⁻¹ • f z :=
    (hf.norm.inv₀ (fun z ↦ norm_ne_zero_iff.mpr (h z))).smul hf
  exact (circ.symm.continuous.comp (hn.subtype_mk (fun z ↦ normalized (h z)))).congr
    (fun z ↦ by unfold dir; rw [dif_neg (h z)]; rfl)

def mix {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (a b : W) (t : I) : W :=
  (1-t.val) • a + t.val • b

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
@[simp] lemma mix0 (a b : W) : mix a b 0 = a := by simp [mix]
@[simp] lemma mix1 (a b : W) : mix a b 1 = b := by simp [mix]
@[simp] lemma mix_eq (a : W) (t : I) : mix a a t = a := by
  rw [mix,← add_smul,sub_add_cancel,one_smul]
lemma mixC {Z : Type} [TopologicalSpace Z] {a b : Z → W} {s : Z → I}
    (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) :
    Continuous fun z ↦ mix (a z) (b z) (s z) := by unfold mix; fun_prop

lemma mp {v a b : ℂ} (ha : 0 < ⟪v,a⟫_ℝ) (hb : 0 < ⟪v,b⟫_ℝ) (t : I) :
    0 < ⟪v,mix a b t⟫_ℝ := by
  rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact Sus.lt_lin ha hb t

lemma dn {v a : ℂ} (h : 0 < ⟪v,a⟫_ℝ) : a ≠ 0 := by
  rintro rfl; simp at h

lemma posD {v a : ℂ} (h : 0 < ⟪v,a⟫_ℝ) : 0 < ⟪v,vec (dir a)⟫_ℝ := by
  rw [vd (dn h),real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (dn h))) h

lemma pos (v : ℂ) (h : v ≠ 0) : 0 < ⟪v,v⟫_ℝ := real_inner_self_pos.mpr h
lemma mixdir {v : ℂ} (h : v ≠ 0) (t : I) : dir (mix v (vec (dir v)) t) = dir v := by
  rw [mix,vd h,smul_smul,← add_smul]
  apply ds h
  simpa [Sus.lin] using Sus.lt_lin (show (0:ℝ) < 1 by norm_num)
    (inv_pos.mpr (norm_pos_iff.mpr h)) t

def rot (n : ℕ) (v : V) := if Even n then v else v.swap
lemma alt (n : ℕ) (v : V) : rot (n+1) v = (rot n v).swap := by
  by_cases h : Even n <;> simp [rot,Nat.even_add_one,h]
@[simp] lemma rot2 (n : ℕ) (v : V) : rot n (rot n v) = v := by
  unfold rot; split <;> simp
lemma rc (n : ℕ) : Continuous (rot n) := by
  unfold rot; by_cases h : Even n <;> simp [h,continuous_swap,continuous_fst,continuous_snd]
def z (n : ℕ) (v : V) := (rot n v).1
lemma zn (n : ℕ) (v : V) : z (n+1) v = (rot n v).2 := by rw [z,alt]; rfl
lemma zc (n : ℕ) : Continuous (z n) := (rc n).fst
lemma zm (n : ℕ) (a b : V) (t : I) :
    z n (mix a b t) = mix (z n a) (z n b) t := by
  unfold z rot; split <;> rfl
def pair (n : ℕ) (x y : ℂ) := rot n (x,y)
@[simp] lemma pz (n : ℕ) (x y : ℂ) : z n (pair n x y) = x := by simp [pair,z]
@[simp] lemma pz' (n : ℕ) (x y : ℂ) : z (n+1) (pair n x y) = y := by rw [zn]; simp [pair]
lemma pair_swap (n : ℕ) (x y : ℂ) : pair (n+1) x y = pair n y x := by
  unfold pair; rw [alt]; unfold rot; split <;> rfl
end Ternary.Tel.Thick
end

noncomputable section
namespace Ternary.Tel.Thick
open Set Function Topology Filter
open scoped unitInterval InnerProductSpace

def base (n : ℕ) : ℝ := 4 * (n : ℝ)
lemma bs (n : ℕ) : base (n+1) = base n + 4 := by simp [base]; ring
lemma bn (n : ℕ) : 0 ≤ base n := by unfold base; positivity
lemma gap {m n : ℕ} (h : m < n) : base m + 4 ≤ base n := by
  rw [← bs]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)

def vert (n : ℕ) := Icc (base n - 1) (base n + 1)
def span (n : ℕ) := Icc (base n + 1) (base n + 3)
def corner (n : ℕ) : Set V := {v | n = 0 ∨ z n v ≠ 0}
def poleV (n : ℕ) (v : V) := vec (step (dir (z n v)))
def bridge (n : ℕ) : Set V := {v | z n v ≠ 0 ∧ 0 < ⟪poleV n v,z (n+1) v⟫_ℝ}
lemma opC (n : ℕ) : IsOpen (corner n) := by
  by_cases h : n = 0
  · simpa [corner,h] using (isOpen_univ : IsOpen (univ : Set V))
  simpa [corner,h] using (isOpen_ne_fun (zc n) (continuous_const (y:=(0:ℂ))))

lemma opB (n : ℕ) : IsOpen (bridge n) := by
  let W := {v | z n v ≠ 0}
  have ho : IsOpen W := isOpen_ne_fun (zc n) continuous_const
  let f : W → ℝ := fun v ↦ ⟪poleV n v.val,z (n+1) v.val⟫_ℝ
  have hf : Continuous f :=
    (vec_cont.comp (step.continuous.comp
      (dc ((zc n).comp continuous_subtype_val) (fun v ↦ v.property)))).inner
        ((zc (n+1)).comp continuous_subtype_val)
  have e : bridge n = Subtype.val '' (f ⁻¹' Ioi 0) := by
    ext v
    exact ⟨fun h ↦ ⟨⟨v,h.1⟩,h.2,rfl⟩,by rintro ⟨v,h,rfl⟩; exact ⟨v.property,h⟩⟩
  rw [e]
  exact ho.isOpenMap_subtype_val _ (isOpen_Ioi.preimage hf)

lemma adjacent {n : ℕ} {v : V} (h : v ∈ bridge n) :
    v ∈ corner n ∧ v ∈ corner (n+1) := ⟨Or.inr h.1,Or.inr (dn h.2)⟩

def patch (i : ℕ × Bool) := if i.2 then span i.1 else vert i.1
def room (i : ℕ × Bool) := if i.2 then bridge i.1 else corner i.1
lemma finitePatch : LocallyFinite patch := by
  intro r
  obtain ⟨N,hN⟩ := exists_nat_gt (r+2)
  refine ⟨Iio (r+1),Iio_mem_nhds (by linarith),?_⟩
  refine ((finite_Iic N).prod (finite_univ (α:=Bool))).subset ?_
  rintro ⟨n,b⟩ ⟨t,ht,hr⟩
  change t < r+1 at hr
  have h1 : 4*(n:ℝ)-1 ≤ t := by
    cases b
    · exact ht.1
    · have h : 4*(n:ℝ)+1 ≤ t := ht.1
      linarith
  exact ⟨show n ≤ N by exact_mod_cast (show (n:ℝ) ≤ N by linarith [Nat.cast_nonneg (α:=ℝ) n]),trivial⟩

lemma pc (i : ℕ × Bool) : IsClosed (patch i) := by
  unfold patch span vert; split <;> exact isClosed_Icc
lemma ro (i : ℕ × Bool) : IsOpen (room i) := by
  unfold room; split
  · exact opB _
  · exact opC _

def U : Set Amb := {p | -1 < p.1 ∧ ∀ i, p.1 ∈ patch i → p.2 ∈ room i}
lemma opened : IsOpen U := by
  let bad := fun i ↦ (Prod.fst ⁻¹' patch i : Set Amb) ∩ Prod.snd ⁻¹' (room i)ᶜ
  have h : LocallyFinite bad := (finitePatch.preimage_continuous continuous_fst).subset
    (fun _ ↦ inter_subset_left)
  have hc := h.isClosed_iUnion (fun i ↦ ((pc i).preimage continuous_fst).inter
    ((ro i).isClosed_compl.preimage continuous_snd))
  have he : U = (Prod.fst ⁻¹' Ioi (-1) : Set Amb) ∩ (⋃ i, bad i)ᶜ := by
    ext p; simp [U,bad]
  rw [he]; exact (isOpen_Ioi.preimage continuous_fst).inter hc.isOpen_compl

lemma member {r : ℝ} {v : V} (hr : -1 < r)
    (ha : ∀ m, r ∈ vert m → v ∈ corner m) (hb : ∀ m, r ∈ span m → v ∈ bridge m) :
    (r,v) ∈ U := by
  refine ⟨hr,?_⟩
  rintro ⟨m,b⟩; cases b
  · exact ha m
  · exact hb m

lemma cv {p : U} {n : ℕ} (h : p.val.1 ∈ vert n) : p.val.2 ∈ corner n :=
  p.property.2 (n,false) h
lemma cb {p : U} {n : ℕ} (h : p.val.1 ∈ span n) : p.val.2 ∈ bridge n :=
  p.property.2 (n,true) h

lemma casesU {r : ℝ} (h : -1 < r) : ∃ i, r ∈ patch i := by
  let n := ⌊(r+1)/4⌋₊
  have hm : (n:ℝ) ≤ (r+1)/4 := Nat.floor_le (by linarith)
  have hl : (r+1)/4 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases e : r ≤ base n + 1
  · exact ⟨(n,false),show r ∈ vert n from ⟨by unfold base; linarith,e⟩⟩
  · exact ⟨(n,true),show r ∈ span n from ⟨(not_le.mp e).le,by unfold base; linarith⟩⟩

lemma vertexIn {n : ℕ} {r : ℝ} {v : V} (h : v ∈ corner n)
    (hl : base n - 1 < r) (hr : r < base n + 1) : (r,v) ∈ U := by
  refine member (by linarith [bn n]) ?_ ?_
  · rintro m ⟨a,b⟩
    rcases lt_trichotomy m n with h'|rfl|h'
    · linarith [gap h']
    · exact h
    · linarith [gap h']
  · rintro m ⟨a,b⟩
    rcases lt_or_ge m n with h'|h'
    · linarith [gap h']
    · have e : base n ≤ base m := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') (by norm_num)
      linarith

lemma center {n : ℕ} {v : V} (h : v ∈ corner n) : (base n,v) ∈ U :=
  vertexIn h (by linarith) (by linarith)

lemma bridgeIn {n : ℕ} {r : ℝ} {v : V} (h : v ∈ bridge n)
    (hl : base n ≤ r) (hr : r ≤ base (n+1)) : (r,v) ∈ U := by
  refine member (by linarith [bn n]) ?_ ?_
  · rintro m ⟨a,b⟩
    by_cases e : m = n
    · subst m; exact (adjacent h).1
    by_cases e' : m = n+1
    · subst m; exact (adjacent h).2
    rcases lt_or_gt_of_ne e with g|g
    · linarith [gap g]
    · linarith [gap (show n+1 < m by omega)]
  · rintro m ⟨a,b⟩
    rcases lt_trichotomy m n with h'|rfl|h'
    · linarith [gap h']
    · exact h
    · linarith [gap h',bs n]

end Ternary.Tel.Thick
end

noncomputable section
namespace Ternary.Tel.Thick
open Set Function Topology
open scoped unitInterval InnerProductSpace

def a (s : I) := clip (3*s.val)
def b (s : I) := clip (3*s.val-1)
def c (s : I) := clip (3*s.val-2)

def mid (n : ℕ) (x : S) := pair n (vec x) (vec (step x))
def cornerPt (n : ℕ) (x : S) := pair n (mul0 n • vec x) 0
def bottom (n : ℕ) (x : S) : Amb := (base n,cornerPt n x)
def line (n : ℕ) (s : I) (x : S) : Amb :=
  (base n + 4 * (b s).val,
    pair n (((mul0 n + (1-mul0 n)*(a s).val)*(1-(c s).val)) • vec x)
      ((a s).val • vec (step x)))

lemma linelow {s : I} (h : 3*s.val ≤ 1) (n : ℕ) (x : S) :
    line n s x = (base n,pair n ((mul0 n + (1-mul0 n)*(a s).val) • vec x)
      ((a s).val • vec (step x))) := by
  have h1 : b s = 0 := clip0.mpr (by linarith)
  have h2 : c s = 0 := clip0.mpr (by linarith)
  simp [line,h1,h2]
lemma linemid {s : I} (h : 1 ≤ 3*s.val) (k : 3*s.val ≤ 2) (n : ℕ) (x : S) :
    line n s x = (base n + 4*(b s).val,mid n x) := by
  have h1 : a s = 1 := clip1.mpr h
  have h2 : c s = 0 := clip0.mpr (by linarith)
  simp [line,h1,h2,mid]
lemma linehigh {s : I} (h : 2 ≤ 3*s.val) (n : ℕ) (x : S) :
    line n s x = (base (n+1),pair n ((1-(c s).val) • vec x) (vec (step x))) := by
  have h1 : a s = 1 := clip1.mpr (by linarith)
  have h2 : b s = 1 := clip1.mpr (by linarith)
  simp [line,h1,h2,bs]
@[simp] lemma line0 (n : ℕ) (x : S) : line n 0 x = bottom n x := by
  have h : a 0 = 0 := clip0.mpr (by norm_num)
  rw [linelow (by norm_num)]; simp [h,bottom,cornerPt]
@[simp] lemma line1 (n : ℕ) (x : S) : line n 1 x = bottom (n+1) (step x) := by
  have h : c 1 = 1 := clip1.mpr (by norm_num)
  rw [linehigh (by norm_num)]
  simp [h,bottom,cornerPt,pair_swap,mul0]
lemma midIn (n : ℕ) (x : S) : mid n x ∈ bridge n := by
  change z n _ ≠ 0 ∧ 0 < ⟪poleV _ _,z (n+1) _⟫_ℝ
  simp only [mid,poleV,pz,pz',dv]
  exact ⟨vn _,pos _ (vn _)⟩

lemma lineIn (n : ℕ) (s : I) (x : S) : line n s x ∈ U := by
  rcases le_total (3*s.val) 1 with h|h
  · rw [linelow h]
    apply center
    by_cases e : n = 0
    · exact Or.inl e
    exact Or.inr (by simp [mul0,e,vn])
  rcases le_total (3*s.val) 2 with k|k
  · rw [linemid h k]
    apply bridgeIn (midIn n x) <;> linarith [(b s).property.1,(b s).property.2,bs n]
  · rw [linehigh k]
    exact center (Or.inr (by rw [pz']; exact vn _))

def glue (p : Params) : U := ⟨_,lineIn p.1 p.2.1 p.2.2⟩
lemma glue_eq (p q : Params) (h : proj p = proj q) : glue p = glue q := by
  refine compatible glue ?_ ?_ h
  · intro n x; apply Subtype.ext
    change line n 1 x = line (n+1) 0 (step x)
    rw [line0,line1]
  · intro x; apply Subtype.ext
    change line 0 0 x = line 0 0 0
    simp [bottom,cornerPt,mul0]

def G : C(Space,U) where
  toFun y := glue (pick y)
  continuous_toFun := by
    rw [quotient.continuous_iff]
    have h : Continuous glue := by
      apply continuous_prod_of_discrete_left.mpr
      intro n
      change Continuous fun p : I × S ↦ (⟨_,lineIn n p.1 p.2⟩ : U)
      apply Continuous.subtype_mk
      unfold line pair a b c
      have hr := rc n; have hv := vec_cont; fun_prop
    exact h.congr fun p ↦ glue_eq p _ (pick_spec _).symm

lemma Gpt (n : ℕ) (s : I) (x : S) : (G (pt n s x)).val = line n s x :=
  congrArg Subtype.val (glue_eq _ (n,s,x) (pick_spec (pt n s x)))

end Ternary.Tel.Thick
end

noncomputable section
namespace Ternary.Tel.Thick
open Set Function Topology
open scoped unitInterval InnerProductSpace

def spot (n : ℕ) (v : V) := pt n 0 (dir (z n v))
def dr (n : ℕ) (v : V) (s : I) := mix (poleV n v) (z (n+1) v) s
def cross (n : ℕ) (p : Amb) :=
  if p.1 ≤ base n + 2 then pt n (clip (p.1-base n-1)) (dir (z n p.2))
  else pt (n+1) 0 (dir (dr n p.2 (clip (p.1-base n-2))))
def value (i : ℕ × Bool) (p : Amb) :=
  if i.2 then cross i.1 p else spot i.1 p.2

lemma dp {n : ℕ} {v : V} (h : v ∈ bridge n) (s : I) :
    0 < ⟪poleV n v,dr n v s⟫_ℝ := mp (pos _ (vn _)) h.2 s

lemma crel (n : ℕ) (p : Amb) (h : p.1 = base n + 2) :
    pt n (clip (p.1-base n-1)) (dir (z n p.2)) =
      pt (n+1) 0 (dir (dr n p.2 (clip (p.1-base n-2)))) := by
  rw [clip1.mpr (by linarith),clip0.mpr (by linarith),seam]
  simp [dr,poleV]

lemma compatibleVC {n m : ℕ} {p : Amb} (h : p.1 ∈ vert n) (k : p.1 ∈ span m) :
    spot n p.2 = cross m p := by
  obtain ⟨a,b⟩ := h
  obtain ⟨d,e⟩ := k
  rcases lt_trichotomy n m with f|rfl|f
  · linarith [gap f]
  · unfold cross
    rw [if_pos (by linarith),clip0.mpr (by linarith)]; rfl
  · by_cases g : n = m+1
    · subst n
      rw [bs] at a
      unfold cross
      rw [if_neg (by linarith),clip1.mpr (by linarith)]
      simp [dr,spot]
    · linarith [gap (show m+1 < n by omega),bs m]

lemma equal {i j : ℕ × Bool} {p : Amb} (h : p.1 ∈ patch i) (k : p.1 ∈ patch j) :
    value i p = value j p := by
  rcases i with ⟨m,b⟩
  rcases j with ⟨n,c⟩
  cases b <;> cases c
  · change p.1 ∈ vert m at h; change p.1 ∈ vert n at k
    rcases lt_trichotomy m n with e|rfl|e
    · linarith [gap e,h.2,k.1]
    · rfl
    · linarith [gap e,h.1,k.2]
  · exact compatibleVC (n:=m) (m:=n) h k
  · exact (compatibleVC (n:=n) (m:=m) k h).symm
  · change p.1 ∈ span m at h; change p.1 ∈ span n at k
    rcases lt_trichotomy m n with e|rfl|e
    · linarith [gap e,h.2,k.1]
    · rfl
    · linarith [gap e,h.1,k.2]

lemma valC (i : ℕ × Bool) :
    ContinuousOn (fun p : U ↦ value i p.val) {p | p.val.1 ∈ patch i} := by
  rw [continuousOn_iff_continuous_domRestrict]
  rcases i with ⟨n,b⟩
  cases b
  · let D := {p : U | p.val.1 ∈ vert n}
    change Continuous fun p : D ↦ pt n 0 (dir (z n p.val.val.2))
    by_cases e : n = 0
    · subst n
      exact (continuous_const (y:=pt 0 0 0)).congr fun p ↦ (start _).symm
    exact pt_cont continuous_const continuous_const (dc ((zc n).comp continuous_subtype_val.subtype_val.snd)
      (fun p ↦ (cv (p:=p.val) (n:=n) p.property).resolve_left e))
  · let D := {p : U | p.val.1 ∈ span n}
    let w : D → V := fun p ↦ p.val.val.2
    have hw : Continuous w := by unfold w; fun_prop
    have h (p : D) : w p ∈ bridge n := cb (p:=p.val) (n:=n) p.property
    have hd := dc ((zc n).comp hw) (fun p ↦ (h p).1)
    have hp : Continuous fun p ↦ poleV n (w p) := vec_cont.comp (step.continuous.comp hd)
    change Continuous fun p : D ↦ cross n p.val.val
    unfold cross
    refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ (fun p ↦ crel n _)
    · exact (pt_cont continuous_const (by fun_prop) hd).continuousOn
    · apply Continuous.continuousOn
      refine pt_cont continuous_const continuous_const (dc ?_ (fun p ↦ dn (dp (h p) _)))
      unfold dr
      exact mixC hp ((zc _).comp hw) (by fun_prop)

def F0 (p : U) : Space := value (casesU p.property.1).choose p.val
lemma F0at (i : ℕ × Bool) (p : U) (h : p.val.1 ∈ patch i) : F0 p = value i p.val :=
  equal (casesU p.property.1).choose_spec h
def F : C(U,Space) where
  toFun := F0
  continuous_toFun := by
    refine (finitePatch.preimage_continuous
      (show Continuous fun p : U ↦ p.val.1 by fun_prop)).continuous ?_
      (fun i ↦ (pc i).preimage (by fun_prop)) ?_
    · refine eq_univ_of_forall fun p ↦ mem_iUnion.mpr ?_
      exact casesU p.property.1
    · intro i
      exact (valC i).congr fun p hp ↦ F0at i p hp

lemma Fv {p : U} {n : ℕ} (h : p.val.1 ∈ vert n) : F p = spot n p.val.2 :=
  F0at (n,false) p h
lemma Fb {p : U} {n : ℕ} (h : p.val.1 ∈ span n) : F p = cross n p.val :=
  F0at (n,true) p h

end Ternary.Tel.Thick
end

noncomputable section
namespace Ternary.Tel.Thick
open Set Function Topology
open scoped unitInterval InnerProductSpace

def clock (s : I) := clip (4*(b s).val-1)
lemma clock_low {s : I} (h : 3*s.val ≤ 1) : clock s = 0 := by
  have hb : b s = 0 := clip0.mpr (by linarith)
  simp [clock,hb]
lemma clock_high {s : I} (h : 2 ≤ 3*s.val) : clock s = 1 := by
  have hb : b s = 1 := clip1.mpr (by linarith)
  norm_num [clock,hb]
@[simp] lemma clock_zero : clock 0 = 0 := clock_low (by norm_num)
@[simp] lemma clock_one : clock 1 = 1 := clock_high (by norm_num)

lemma Fmid {p : U} {n : ℕ} {s : I} {x : S}
    (h : p.val = (base n+4*(b s).val,mid n x)) :
    F p = pt n (clock s) x := by
  have h₁ : p.val.1 = base n+4*(b s).val := congrArg Prod.fst h
  have hz : p.val.2 = mid n x := congrArg Prod.snd h
  have hx : z n p.val.2 = vec x := by rw [hz,mid,pz]
  have hy : z (n+1) p.val.2 = vec (step x) := by rw [hz,mid,pz']
  have hd (u : I) : dr n p.val.2 u = vec (step x) := by
    unfold dr poleV; rw [hx,hy,dv,mix_eq]
  by_cases hl : 4*(b s).val ≤ 1
  · have hv : p.val.1 ∈ vert n :=
      ⟨by linarith [(b s).property.1],by linarith⟩
    rw [Fv hv,spot,hx,dv,clock,clip0.mpr (by linarith)]
  by_cases hr : 3 ≤ 4*(b s).val
  · have hv : p.val.1 ∈ vert (n+1) :=
      ⟨by linarith [bs n],by linarith [(b s).property.2,bs n]⟩
    rw [Fv hv,spot,hy,dv,clock,clip1.mpr (by linarith),seam]
  have hv : p.val.1 ∈ span n := ⟨by linarith,by linarith⟩
  rw [Fb hv,cross]
  split
  · rw [hx,dv,h₁,add_sub_cancel_left]; rfl
  · rename_i hh; rw [hd,dv,clock,clip1.mpr (by linarith),seam]

lemma FGpt (n : ℕ) (s : I) (x : S) :
    F (G (pt n s x)) = pt n (clock s) x := by
  let p := G (pt n s x)
  have h := Gpt n s x
  change p.val = _ at h
  rcases le_total (3*s.val) 1 with l|l
  · rw [linelow l] at h
    have hv : p.val.1 ∈ vert n := by rw [h]; exact ⟨by dsimp;linarith,by dsimp;linarith⟩
    rw [Fv hv,clock_low l]
    by_cases e : n = 0
    · subst n; exact (start _).trans (start _).symm
    unfold spot
    rw [h]; simp [mul0,e]
  rcases le_total (3*s.val) 2 with k|k
  · rw [linemid l k] at h
    exact Fmid h
  · rw [linehigh k] at h
    have hv : p.val.1 ∈ vert (n+1) := by rw [h]; exact ⟨by dsimp;linarith,by dsimp;linarith⟩
    rw [Fv hv,clock_high k,seam,spot,h]; simp

def dial (s t : I) : I := Icc.convexComb (clock s) s t
@[simp] lemma dial0 (t : I) : dial 0 t = 0 := by simp [dial,Icc.convexComb_eq]
@[simp] lemma dial1 (t : I) : dial 1 t = 1 := by simp [dial,Icc.convexComb_eq]
def roll (t : I) (a : Params) := pt a.1 (dial a.2.1 t) a.2.2
lemma roll_eq (t : I) (a b : Params) (h : proj a = proj b) : roll t a = roll t b :=
  compatible (roll t) (by intros; simp [roll,seam]) (by intro x; simp [roll,start x]) h

lemma FG : (F.comp G).Homotopic (.id _) := by
  let H : I × Space → Space := fun z ↦ roll z.1 (pick z.2)
  have hc : Continuous H := by
    apply quotient.continuous_lift_prod_right
    have hh : Continuous fun z : I × Params ↦ roll z.1 z.2 := by
      unfold roll dial clock b Icc.convexComb; apply pt_cont <;> fun_prop
    exact hh.congr fun z ↦ roll_eq _ _ _ (pick_spec _).symm
  refine ⟨⟨⟨_,hc⟩,?_,?_⟩⟩
  · intro y
    obtain ⟨⟨n,s,x⟩,rfl⟩ := surjective_proj y
    change roll 0 (pick (proj (n,s,x))) = F (G (pt n s x))
    rw [roll_eq 0 _ (n,s,x) (pick_spec _),FGpt]
    simp [roll,dial]
  · intro y
    change roll 1 (pick y) = y
    unfold roll dial; rw [Icc.convexComb_one]; exact pick_spec y

end Ternary.Tel.Thick
end

noncomputable section
namespace Ternary.Tel.Thick
open Set Function Topology
open scoped unitInterval InnerProductSpace
open Sus (lin)

def safe (p y : Amb) := ∀ t : I, (lin p.1 y.1 t,p.2) ∈ U ∧ (y.1,mix p.2 y.2 t) ∈ U

lemma vmix {n : ℕ} {v w : V} (h : v ∈ corner n)
    (e : n ≠ 0 → z n w = vec (dir (z n v))) (t : I) : mix v w t ∈ corner n := by
  by_cases hn : n = 0
  · exact Or.inl hn
  have hv := h.resolve_left hn
  right
  rw [zm,e hn]
  exact dn (mp (pos _ hv) (posD (pos _ hv)) t)

lemma wmix {n : ℕ} {v w : V} (h : v ∈ bridge n)
    (e : 0 < ⟪poleV n v,z (n+1) w⟫_ℝ) (t : I) : mix v w t ∈ corner (n+1) := by
  right
  rw [zm]
  exact dn (mp h.2 e t)

lemma mmix {n : ℕ} {v : V} (h : v ∈ bridge n) (t : I) :
    mix v (mid n (dir (z n v))) t ∈ bridge n := by
  have e : z n (mid n (dir (z n v))) = vec (dir (z n v)) := pz _ _ _
  refine ⟨?_,?_⟩
  · rw [zm,e]; exact dn (mp (pos _ h.1) (posD (pos _ h.1)) t)
  · unfold poleV
    rw [zm,zm,e,mixdir h.1,mid,pz']
    exact mp h.2 (pos _ (vn _)) t

lemma safeV {n : ℕ} (p : U) (hp : p.val.1 ∈ vert n) :
    safe p.val (bottom n (dir (z n p.val.2))) := by
  intro t
  constructor
  · change (lin p.val.1 (base n) t,p.val.2) ∈ U
    by_cases ht : t = 0
    · rw [ht,Sus.lin0]; exact p.property
    have h : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e ↦ ht (Subtype.ext e.symm))
    have hl := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hp.1)
    have hr := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hp.2)
    apply vertexIn (cv hp) <;> unfold lin <;> nlinarith
  · change (base n,mix p.val.2 (cornerPt n (dir (z n p.val.2))) t) ∈ U
    exact center (vmix (cv hp) (fun hn ↦ by simp [cornerPt,mul0,hn]) t)

lemma height_path {p : U} {n : ℕ} (hp : p.val.1 ∈ span n) {r : ℝ}
    (l : base n ≤ r) (u : r ≤ base (n+1)) (t : I) : (lin p.val.1 r t,p.val.2) ∈ U := by
  have h₁ : base n ≤ p.val.1 := by linarith [hp.1]
  have h₂ : p.val.1 ≤ base (n+1) := by linarith [hp.2,bs n]
  have a := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h₁)
  have b := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h₂)
  have c := mul_nonneg t.property.1 (sub_nonneg.mpr l)
  have d := mul_nonneg t.property.1 (sub_nonneg.mpr u)
  apply bridgeIn (cb hp) <;> unfold lin <;> nlinarith

lemma safeB {p : U} {n : ℕ} (hp : p.val.1 ∈ span n) (s : I) :
    safe p.val (line n s (dir (z n p.val.2))) := by
  have h := cb hp
  intro t
  rcases le_total (3*s.val) 1 with hl|hl
  · rw [linelow hl]
    refine ⟨height_path hp le_rfl (by linarith [bs n]) t,?_⟩
    exact center (vmix (adjacent h).1 (fun hn ↦ by simp [mul0,hn]) t)
  rcases le_total (3*s.val) 2 with hr|hr
  · rw [linemid hl hr]
    have h₁ : base n ≤ base n+4*(b s).val := by linarith [(b s).property.1]
    have h₂ : base n+4*(b s).val ≤ base (n+1) := by linarith [bs n,(b s).property.2]
    exact ⟨height_path hp h₁ h₂ t,bridgeIn (mmix h t) h₁ h₂⟩
  · rw [linehigh hr]
    refine ⟨height_path hp (by linarith [bs n]) le_rfl t,?_⟩
    apply center
    apply wmix h
    dsimp only
    rw [pz']
    exact pos _ (vn _)

lemma safeEnd {p : U} {n : ℕ} (hp : p.val.1 ∈ span n) (s : I) :
    safe p.val (bottom (n+1) (dir (dr n p.val.2 s))) := by
  intro t
  refine ⟨height_path hp (by linarith [bs n]) le_rfl t,?_⟩
  apply center
  apply wmix (cb hp)
  simp only [bottom,cornerPt,pz,mul0,Nat.succ_ne_zero,if_false,one_smul]
  exact posD (dp (cb hp) s)

lemma safeGF (p : U) : safe p.val (G (F p)).val := by
  obtain ⟨⟨n,d⟩,h⟩ := casesU p.property.1
  cases d
  · change p.val.1 ∈ vert n at h
    rw [Fv h,spot,Gpt,line0]; exact safeV p h
  · change p.val.1 ∈ span n at h
    rw [Fb h,cross]
    split
    · rw [Gpt]; exact safeB h _
    · rw [Gpt,line0]; exact safeEnd h _

lemma GF : (G.comp F).Homotopic (.id _) := by
  have HC : Continuous fun p : U ↦ (G (F p)).val :=
    (G.continuous.comp F.continuous).subtype_val
  have H₁ : Continuous fun z : I × U ↦ (G (F z.2)).val.1 := HC.fst.comp continuous_snd
  have H₂ : Continuous fun z : I × U ↦ (G (F z.2)).val.2 := HC.snd.comp continuous_snd
  let K : C(U,U) := ⟨fun p ↦ ⟨((G (F p)).val.1,p.val.2),by
    simpa using (safeGF p 1).1⟩,(HC.fst.prodMk continuous_subtype_val.snd).subtype_mk (fun p ↦ by simpa using (safeGF p 1).1)⟩
  have h : (ContinuousMap.id U).Homotopic K := by
    refine ⟨⟨⟨fun z : I × U ↦ ⟨_,(safeGF z.2 z.1).1⟩,?_⟩,?_,?_⟩⟩
    · apply Continuous.subtype_mk
      exact (Continuous.add (show Continuous fun z : I × U ↦ (1-z.1.val)*z.2.val.1 by
        fun_prop) (continuous_fst.subtype_val.mul H₁)).prodMk
        continuous_snd.subtype_val.snd
    · intro p; exact Subtype.ext (Prod.ext (Sus.lin0 _ _) rfl)
    · intro p; exact Subtype.ext (Prod.ext (Sus.lin1 _ _) rfl)
  apply ContinuousMap.Homotopic.symm
  apply h.trans
  refine ⟨⟨⟨fun z : I × U ↦ ⟨_,(safeGF z.2 z.1).2⟩,?_⟩,?_,?_⟩⟩
  · exact (H₁.prodMk (mixC continuous_snd.subtype_val.snd H₂ continuous_fst)).subtype_mk (fun z ↦ (safeGF z.2 z.1).2)
  · intro p; exact Subtype.ext (Prod.ext rfl (mix0 _ _))
  · intro p; exact Subtype.ext (Prod.ext rfl (mix1 _ _))

def equiv : ContinuousMap.HomotopyEquiv U Space := ⟨F,G,GF,FG⟩
end Ternary.Tel.Thick
end


open Ternary Ternary.Tel.Thick in
theorem OMA.solution : type_of% @OMA.S_mo_109711.main := by
  exact ⟨Sus.M U, inferInstance, Sus.manifold opened, inferInstance, inferInstance,
    Sus.simple equiv, Sus.noncontr equiv, Sus.hspace opened equiv, Sus.zeroQ equiv⟩
