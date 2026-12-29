import Mathlib

namespace OMA.S_mo_238530

open scoped Manifold
open AlgebraicGeometry CategoryTheory

noncomputable section

variable {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  (I : ModelWithCorners ℂ E H) (ρ : ℂˣ → P → P) (R : P → P → Prop)

/-- 在对偶线丛的局部坐标中，用权重为 n 的全纯函数表示原线丛 n 次幂的截面。
ρ 是纤维伸缩，R 记录粘合关系。截面环由满足粘合条件的非负权重函数生成。 -/
def sectionRing : Subalgebra ℂ (P → ℂ) :=
  Algebra.adjoin ℂ {f | MDifferentiable I 𝓘(ℂ, ℂ) f ∧
    (∀ p q, R p q → f p = f q) ∧
    ∃ n : ℕ, ∀ t : ℂˣ, ∀ p, f (ρ t p) = (t : ℂ) ^ n * f p}

/-- 截面环的 n 次齐次部分。 -/
def piece (n : ℕ) : Submodule ℂ (sectionRing I ρ R) where
  carrier := {f | ∀ t : ℂˣ, ∀ p, f.val (ρ t p) = (t : ℂ) ^ n * f.val p}
  zero_mem' := by intro t p; exact (mul_zero _).symm
  add_mem' := by
    intro f g hf hg t p
    change f.val _ + g.val _ = _ * (f.val p + g.val p)
    rw [hf t p, hg t p, mul_add]
  smul_mem' := by
    intro c f hf t p
    change c * f.val (ρ t p) = _ * (c * f.val p)
    rw [hf t p, mul_left_comm]

/-- 在轨形图册的各坐标域上，对偶典范丛的纤维是最高次切多向量。
坐标变换 g 通过复 Jacobian 行列式作用于纤维，包含稳定子在纤维上的作用。 -/
def canonicalRelation (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Type} [TopologicalSpace U] [ChartedSpace W U]
    (Γ : Set {g : OpenPartialHomeomorph U U // g.MDifferentiable 𝓘(ℂ, W) 𝓘(ℂ, W)})
    (p q : U × ℂ) : Prop :=
  ∃ g ∈ Γ, p.1 ∈ g.val.source ∧
    q = (g.val p.1, LinearMap.det (fderiv ℂ
      (writtenInExtChartAt 𝓘(ℂ, W) 𝓘(ℂ, W) p.1 g.val)
      (extChartAt 𝓘(ℂ, W) p.1 p.1)).toLinearMap * p.2)

/-- 第 3 问的常值映射情形（β = 0，g ≥ 2）的乘积引理。U 取稳定曲线
模空间的局部坐标域的不交并，Γ 取图册的局部双全纯变换。用 X 上处处非零
的全纯体积形式平凡化 K_X 后，乘积的对偶典范丛局部写作 X × (U × ℂ)。
对任意这样的图册，投影拉回给出典范环的分次代数同构，且 Proj 概形同构。 -/
theorem main :
    ∀ (V E : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (X U : Type) [TopologicalSpace X] [ChartedSpace V X]
      [IsManifold 𝓘(ℂ, V) 1 X] [CompactSpace X] [ConnectedSpace X]
      [TopologicalSpace U] [ChartedSpace E U]
      (Γ : Set {g : OpenPartialHomeomorph U U // g.MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E)}),
    let I := 𝓘(ℂ, E).prod 𝓘(ℂ, ℂ)
    let J := 𝓘(ℂ, V).prod I
    let ρ := fun (t : ℂˣ) (p : U × ℂ) ↦ (p.1, (t : ℂ) * p.2)
    let σ := fun (t : ℂˣ) (q : X × U × ℂ) ↦ (q.1, ρ t q.2)
    let R := canonicalRelation E Γ
    let S := fun p q : X × U × ℂ ↦ p.1 = q.1 ∧ R p.2 q.2
    (∃ e : sectionRing I ρ R ≃ₐ[ℂ] sectionRing J σ S,
      (∀ f x p, (e f).val (x, p) = f.val p) ∧
      ∀ n f, e f ∈ piece J σ S n ↔ f ∈ piece I ρ R n) ∧
    (∃ (_a : GradedAlgebra (piece I ρ R)) (_b : GradedAlgebra (piece J σ S)),
      Nonempty (Proj (piece J σ S) ≅ Proj (piece I ρ R))) := by sorry

end

end OMA.S_mo_238530
