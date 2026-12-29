import Mathlib

namespace OMA.S_mo_199298

open Metric
open scoped ContDiff RealInnerProductSpace

/-- 在球的坐标中，n 是指向 ρ 减小一侧的负梯度。
由 Koszul 公式，右侧是负协变 Hessian 在切向量 v 上的值，
等于外法向第二基本形式在 v 上的值乘以梯度长度。 -/
def StrictLevelAt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (ρ : E → ℝ) (x : E) : Prop :=
  fderiv ℝ ρ x ≠ 0 ∧
  ∃ n : E, g x n = -fderiv ℝ ρ x ∧
    ∀ v : E, v ≠ 0 → fderiv ℝ ρ x v = 0 →
      0 < -(fderiv ℝ (fderiv ℝ ρ) x v v) - fderiv ℝ g x v n v +
        fderiv ℝ g x n v v / 2

/-- 零层是球的边界。低于 T 的各层均正则且严格凸，其并集在闭球中稠密。 -/
def ConvexFoliation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ) (ρ : E → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ ∞ ρ ∧
  (∀ x ∈ closedBall (0 : E) R, 0 ≤ ρ x ∧ (ρ x = 0 ↔ x ∈ sphere (0 : E) R)) ∧
  closedBall (0 : E) R ⊆ closure {x | x ∈ closedBall (0 : E) R ∧ ρ x < T} ∧
  ∀ x ∈ closedBall (0 : E) R, ρ x < T → StrictLevelAt g ρ x

/-- 若径向与同心球面关于 g 正交，则同心球面给出严格凸叶状分解
当且仅当度量沿径向伸缩的 Lie 导数在球面切空间上正定。 -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] (R : ℝ) (g : E → E →L[ℝ] E →L[ℝ] ℝ),
      0 < R →
      (∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ ∞ g x ∧
        (∀ u v : E, g x u v = g x v u) ∧ (∀ v : E, v ≠ 0 → 0 < g x v v)) →
      (∀ x ∈ closedBall (0 : E) R, ∀ v : E, ⟪x, v⟫ = 0 → g x v x = 0) →
      (ConvexFoliation g R (fun x => R ^ 2 - ‖x‖ ^ 2) (R ^ 2) ↔
        ∀ x ∈ closedBall (0 : E) R, x ≠ 0 → ∀ v : E, v ≠ 0 → ⟪x, v⟫ = 0 →
          0 < 2 * g x v v + fderiv ℝ g x x v v) := by sorry

end OMA.S_mo_199298
