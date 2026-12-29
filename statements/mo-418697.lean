import Mathlib

namespace OMA.S_mo_418697

open Filter MeasureTheory Metric
open scoped Topology

/-- 设有理点群分解为高度格 Λ 和有限挠子群 T，且高度为格向量的范数平方。
对任意在 1 处解析的 L 和正数 C，秩等式与首项公式合起来等价于一个高度计数极限。
应用于 BSD 时，L 取椭圆曲线 L 函数的解析延拓，C 取 #Sha · Ω · ∏ cₚ，
格基的 Gram 行列式即调节子。 -/
theorem main :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℕ)
      (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
      (b : Module.Basis (Fin r) ℤ Λ) (T : Type) [AddCommGroup T] [Finite T]
      (e : E.toAffine.Point ≃+ Λ × T) (ht : E.toAffine.Point → ℝ),
      (∀ P, ht P = ‖((e P).1 : EuclideanSpace ℝ (Fin r))‖ ^ 2) →
      ∀ (L : ℂ → ℂ), AnalyticAt ℂ L 1 → ∀ (C : ℝ), 0 < C →
      ((analyticOrderAt L 1 = r ∧
        iteratedDeriv r L 1 / (r.factorial : ℂ) =
          (C : ℂ) * ((Matrix.gram ℝ (fun i ↦ (b i : EuclideanSpace ℝ (Fin r)))).det : ℂ) /
            (Nat.card T : ℂ) ^ 2) ↔
        Tendsto (fun n : ℕ ↦ L (1 + ((n : ℂ)⁻¹) ^ 2) *
          (Nat.card {P : E.toAffine.Point // ht P ≤ (n : ℝ) ^ 2} : ℂ) ^ 2)
          atTop (𝓝 ((C : ℂ) *
            (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) : ℂ) ^ 2))) := by sorry

end OMA.S_mo_418697
