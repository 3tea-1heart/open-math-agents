import Mathlib

namespace OMA.S_mo_275983

open Laplacian

/-- 射影直线的仿射坐标中，S 是删去的点集。对共形线元 ρ(z)|dz|，
在正密度处曲率 K ≤ -1 即 Δ log ρ ≥ ρ²。允许密度退化为零。
若度量不恒为零，S 至少含两个不同的点，且每个避开 S 的穿孔圆盘
上都有如下尖点估计。取无穷远为另一个删去的点时，这给出三点障碍。 -/
theorem main :
    ∀ (S : Set ℂ) (ρ : ℂ → ℝ),
      (∃ z ∉ S, 0 < ρ z) →
      (∀ z ∉ S, 0 ≤ ρ z ∧ ContinuousAt ρ z) →
      (∀ z ∉ S, 0 < ρ z →
        ContDiffAt ℝ 2 (Real.log ∘ ρ) z ∧ ρ z ^ 2 ≤ Δ (Real.log ∘ ρ) z) →
      S.Nontrivial ∧
        ∀ (a z : ℂ) (R : ℝ), z ≠ a → ‖z - a‖ < R →
          (∀ w : ℂ, w ≠ a → ‖w - a‖ < R → w ∉ S) →
          ρ z * ‖z - a‖ * Real.log (R / ‖z - a‖) ≤ 1 := by sorry

end OMA.S_mo_275983
