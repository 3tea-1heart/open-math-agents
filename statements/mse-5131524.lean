import Mathlib

namespace OMA.S_mse_5131524

/-- 曲线 y² = x³ + ax 在模 p 下的仿射解数加上唯一的无穷远点。 -/
noncomputable def pointCount (a : ℤ) (p : ℕ) : ℕ :=
  Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + (a : ZMod p) * P.1} + 1

/-- 第二条曲线恰好多出两个有理点，且三个仿射有理点在每个奇素数处
仍然互异。两条曲线的局部点数和所有截断乘积却完全相同。 -/
theorem main :
    (∀ x y : ℚ, y ^ 2 = x ^ 3 + x ↔ x = 0 ∧ y = 0) ∧
    (∀ x y : ℚ, y ^ 2 = x ^ 3 - 4 * x ↔ (x = 0 ∨ x = 2 ∨ x = -2) ∧ y = 0) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ({0, 2, -2} : Finset (ZMod p)).card = 3) ∧
    (∀ p : ℕ, p.Prime → pointCount 1 p = pointCount (-4) p) ∧
    ∀ X : ℕ, (∏ p ∈ X.primesLE, (pointCount 1 p : ℚ) / p) =
      ∏ p ∈ X.primesLE, (pointCount (-4) p : ℚ) / p := by sorry

end OMA.S_mse_5131524
