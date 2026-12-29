import Mathlib

namespace OMA.S_mo_165984

open UpperHalfPlane EisensteinSeries
open scoped MatrixGroups Real Manifold

/-- 两条模曲线的乘积上，权 (2, 2) 的变换律。 -/
def Modular22 (F : ℍ → ℍ → ℂ) : Prop :=
  ∀ (γ δ : SL(2, ℤ)) (z w : ℍ),
    F (γ • z) (δ • w) = denom γ z ^ 2 * denom δ w ^ 2 * F z w

/-- 全纯部分为 E₂(z) E₂(w)，每个虚部的倒数至多出现一次的补全。
单个倒数的系数只依赖另一个变量，混合项系数为常数。 -/
noncomputable def completion (a b : ℍ → ℂ) (c : ℂ) (z w : ℍ) : ℂ :=
  E2 z * E2 w + a w / z.im + b z / w.im + c / ((z.im : ℂ) * w.im)

/-- Maass 降算子 L = y²(∂y − i ∂x)。 -/
noncomputable def lower (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  let D := fderiv ℝ (f ∘ ofComplex) (z : ℂ)
  (z.im : ℂ) ^ 2 * (D Complex.I - Complex.I * D 1)

/-- 权 2 的双曲 Laplace 算子 Δ₂ = −R₀ L，其中 R₀ = ∂y + i ∂x。 -/
noncomputable def laplace2 (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  let D := fderiv ℝ (lower f ∘ ofComplex) (z : ℂ)
  (-(D Complex.I + Complex.I * D 1))

/-- 在上述修正项中，E₂(z) E₂(w) 有唯一的模补全。补全在每个方向的
尖点有界，分别满足权 2 调和方程。沿不同方向依次降算给出非零常数。 -/
theorem main :
    let k : ℂ := 3 / (π : ℂ)
    let A : ℍ → ℂ := fun z ↦ -k * E2 z
    let F := completion A A (k ^ 2)
    MDiff A ∧ Modular22 F ∧
    (∀ (a b : ℍ → ℂ) (c : ℂ), MDiff a → MDiff b →
      (Modular22 (completion a b c) ↔ a = A ∧ b = A ∧ c = k ^ 2)) ∧
    ¬ Modular22 (fun z w ↦ E2 z * E2 w) ∧
    (∀ z w : ℍ,
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ E2 (ofComplex p.1) * E2 (ofComplex p.2))
        ((z : ℂ), (w : ℂ)) ∧
      AnalyticAt ℝ (fun p : ℂ × ℂ ↦ F (ofComplex p.1) (ofComplex p.2))
        ((z : ℂ), (w : ℂ))) ∧
    (∀ w : ℍ, IsBoundedAtImInfty (fun z ↦ F z w) ∧ IsBoundedAtImInfty (F w)) ∧
    (∀ z w : ℍ,
      laplace2 (fun u ↦ F u w) z = 0 ∧ laplace2 (F z) w = 0 ∧
      lower (fun u ↦ F u w) z = k * (E2 w - k / w.im) ∧
      lower (F z) w = k * (E2 z - k / z.im) ∧
      lower (fun v ↦ lower (fun u ↦ F u v) z) w = k ^ 2) ∧
    k ^ 2 ≠ 0 := by sorry

end OMA.S_mo_165984
