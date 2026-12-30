import Mathlib

namespace OMA.S_mo_216330

open CategoryTheory HomologicalComplex

noncomputable section

variable {R : Type} [CommRing R]

/-- 张量一个两项 Koszul 因子后，总复形的微分为 (dx + a • y, -dy)。 -/
def koszulD (C : CochainComplex (ModuleCat.{0} R) ℤ) (a : R) (i : ℤ) :
    (C.X i × C.X (i + 1)) →ₗ[R] (C.X (i + 1) × C.X (i + 1 + 1)) :=
  ((C.d i (i + 1)).hom.comp (LinearMap.fst R _ _) + a • LinearMap.snd R _ _).prod
    (- (C.d (i + 1) (i + 1 + 1)).hom.comp (LinearMap.snd R _ _))

/-- 添加一个次数为 -1、微分为 a 的外代数生成元，取底层上链复形。 -/
def koszulStep (C : CochainComplex (ModuleCat.{0} R) ℤ) (a : R) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun i : ℤ => ModuleCat.of R (C.X i × C.X (i + 1)))
    (fun i => ModuleCat.ofHom (koszulD C a i)) (by
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have dd (j : ℤ) (u : C.X j) :
          (C.d (j + 1) (j + 1 + 1)).hom ((C.d j (j + 1)).hom u) = 0 := by
        change (C.d j (j + 1) ≫ C.d (j + 1) (j + 1 + 1)).hom u = 0
        rw [C.d_comp_d]
        rfl
      change koszulD C a (i + 1) (koszulD C a i x) = 0
      simp [koszulD, dd])

/-- 用逐次取锥的坐标表示 K(rs) ⊗ C，无需假设 C 有界。 -/
def koszulTensor (rs : List R) (C : CochainComplex (ModuleCat.{0} R) ℤ) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  rs.foldl koszulStep C

/-- 任意交换环上的有限 Koszul 复形满足 K-flat 条件，且有显式的振幅界。
对于弱正则序列，其到商环的增广是拟同构。 -/
theorem main :
    ∀ (R : Type) [CommRing R] (rs : List R),
      let S := single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0
      let K := koszulTensor rs (S.obj (ModuleCat.of R R))
      (∀ C : CochainComplex (ModuleCat.{0} R) ℤ,
        C.Acyclic → (koszulTensor rs C).Acyclic) ∧
      (∀ i : ℤ, Module.Free R (K.X i) ∧ Module.Finite R (K.X i) ∧
        (i < -(rs.length : ℤ) ∨ 0 < i → Subsingleton (K.X i))) ∧
      (RingTheory.Sequence.IsWeaklyRegular R rs →
        ∃ π : K ⟶ S.obj (ModuleCat.of R (R ⧸ Ideal.ofList rs)),
          QuasiIso π ∧ ∃ e : K.X 0 ≃ₗ[R] R, ∀ x : K.X 0,
            (singleObjXSelf (ComplexShape.up ℤ) 0
              (ModuleCat.of R (R ⧸ Ideal.ofList rs))).hom (π.f 0 x) =
              Ideal.Quotient.mk (Ideal.ofList rs) (e x)) := by sorry

end

end OMA.S_mo_216330
