import Mathlib

namespace OMA.S_mo_515388

open Matrix

abbrev V := Fin 3 → ℂ
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev Tri := V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ

/-- 零截面一点的实旋转在复化标架中的作用。 -/
def IsRotation (R : M) : Prop :=
  Rᵀ * R = 1 ∧ R.det = 1 ∧ ∀ i j, star (R i j) = R i j

/-- 对称无迹的自旋二分量。 -/
def SpinTwo (H : M) : Prop := Hᵀ = H ∧ H.trace = 0

/-- 在零截面一点取定向正交标架。x、y 是全纯坐标，z 是反全纯标架中的坐标。
体积收缩把矩阵与全体 (2,1) 分量等变地对应起来，普通拉回只读出迹。
在自旋二源上，等变的复线性 (2,1) 偏振选择恰为此收缩的常数倍。 -/
theorem main :
    ∃ L : M →ₗ[ℂ] Tri,
      (∀ (H : M) (x y z : V), L H x y z = (H *ᵥ z) ⬝ᵥ (x ⨯₃ y)) ∧
      Function.Injective L ∧
      (∀ F : Tri, F ∈ LinearMap.range L ↔ ∀ x z : V, F x x z = 0) ∧
      (∀ R : M, IsRotation R → ∀ (H : M) (x y z : V),
        L (R * H * Rᵀ) (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) = L H x y z) ∧
      (∀ (H : M) (x y z : V), L H x y z + L H y z x + L H z x y =
        H.trace * (x ⬝ᵥ (y ⨯₃ z))) ∧
      (∀ T : M →ₗ[ℂ] Tri,
        ((∀ H : M, SpinTwo H → ∀ x z : V, T H x x z = 0) ∧
         (∀ R : M, IsRotation R → ∀ H : M, SpinTwo H → ∀ x y z : V,
           T (R * H * Rᵀ) (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) = T H x y z)) ↔
        ∃! c : ℂ, ∀ H : M, SpinTwo H → T H = c • L H) := by sorry

end OMA.S_mo_515388
