import Mathlib

namespace OMA.S_mo_405984

open NumberField Filter
open scoped Topology

/-- 全实数域的实嵌入向量。 -/
noncomputable def embed (K : Type) [Field K] [IsTotallyReal K] (a : K) :
    InfinitePlace K → ℝ :=
  fun i => InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal i) a

/-- 整数环格中所有全正点。 -/
def positiveIntegers (K : Type) [Field K] [IsTotallyReal K] :
    Set (InfinitePlace K → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∃ a : K, IsIntegral ℤ a ∧ embed K a = x}

variable {ι : Type} [Fintype ι]

/-- 用高度 1 归一化的下支撑不等式，允许等号集为空。 -/
def lowerBound (P : Set (ι → ℝ)) (w : ι → ℝ) : Prop :=
  0 ≤ w ∧ ∀ a ∈ P, 1 ≤ w ⬝ᵥ a

def contacts (P : Set (ι → ℝ)) (w : ι → ℝ) : Set (ι → ℝ) :=
  {a ∈ P | w ⬝ᵥ a = 1}

noncomputable def cell (P : Set (ι → ℝ)) (w : ι → ℝ) : PointedCone ℝ (ι → ℝ) :=
  PointedCone.hull ℝ (contacts P w)

/-- 对任意全实数域，在整数环格上取全正格点凸包的下支撑面并从原点张锥。
这些锥有限生成、覆盖正正交域、沿公共面相交、对取暴露面封闭且在正正交域局部有限。
全正单位群 U 保持此分解，且模其作用只需有限多个格点来生成代表锥。 -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    let P := positiveIntegers K
    let U := {u ∈ P | u⁻¹ ∈ P}
    (∀ w, lowerBound P w → (contacts P w).Finite ∧
      ∀ x ∈ cell P w, x = 0 ∨ ∀ i, 0 < x i) ∧
    (∀ x : InfinitePlace K → ℝ, (∀ i, 0 < x i) →
      ∃ w, lowerBound P w ∧ x ∈ cell P w) ∧
    (∀ w v, lowerBound P w → lowerBound P v → ∀ x ∈ cell P w,
      w ⬝ᵥ x ≤ v ⬝ᵥ x ∧ (x ∈ cell P v ↔ w ⬝ᵥ x = v ⬝ᵥ x)) ∧
    (∀ w, lowerBound P w → ∀ d : InfinitePlace K → ℝ, (∀ x ∈ cell P w, 0 ≤ d ⬝ᵥ x) →
      ∃ v, lowerBound P v ∧ ∀ x, x ∈ cell P v ↔ x ∈ cell P w ∧ d ⬝ᵥ x = 0) ∧
    (∀ x : InfinitePlace K → ℝ, (∀ i, 0 < x i) →
      ∃ F : Set (InfinitePlace K → ℝ), F.Finite ∧
        ∀ᶠ y in 𝓝 x, ∀ w, lowerBound P w → y ∈ cell P w → contacts P w ⊆ F) ∧
    (∀ w, lowerBound P w → ∀ u ∈ U, lowerBound P (w * u) ∧
      ∀ x, x ∈ cell P (w * u) ↔ u * x ∈ cell P w) ∧
    (∃ F : Set (InfinitePlace K → ℝ), F.Finite ∧ F ⊆ P ∧
      ∀ w, lowerBound P w → ∃ u ∈ U, contacts P (w * u) ⊆ F) := by sorry

end OMA.S_mo_405984
