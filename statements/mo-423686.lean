import Mathlib

namespace OMA.S_mo_423686

open Polynomial

/-- 多重次数为 D 的完全交的法丛总 Chern 类，X 表示超平面类。 -/
noncomputable def normalChern (D : List ℕ) : ℤ[X] :=
  (D.map fun (d : ℕ) => 1 + C (d : ℤ) * X).prod

/-- 单个射影空间中光滑 Calabi–Yau 完全交三折叠的数值条件。
    环境空间为 ℙ^(D.length + 3)。采用 Lefschetz 给出的 h11、伴随公式
    （c₁ = 0，模 X⁴）和 Euler 特征数公式，允许一次方程。 -/
def CIHodge (D : List ℕ) (h11 h12 : ℕ) : Prop :=
  (∀ d ∈ D, 0 < d) ∧ h11 = 1 ∧
  ∃ c₂ c₃ : ℤ,
    X ^ 4 ∣ (1 + X) ^ (D.length + 4) -
      (1 + C c₂ * X ^ 2 + C c₃ * X ^ 3) * normalChern D ∧
    c₃ * D.prod = 2 * ((h11 : ℤ) - h12)

/-- 此类数值数据的 Hodge 数之和最小为 66，且等号恰对应去掉一次方程后的四个二次方程。 -/
theorem main :
    IsLeast {s : ℕ | ∃ D : List ℕ, ∃ a b : ℕ, CIHodge D a b ∧ s = a + b} 66 ∧
    ∀ (D : List ℕ) (a b : ℕ), CIHodge D a b →
      (a + b = 66 ↔ D.filter (· != 1) = [2, 2, 2, 2]) ∧
      (a + b = 66 ∨ a + b = 74 ∨ a + b = 90 ∨ a + b = 102) := by sorry

end OMA.S_mo_423686
