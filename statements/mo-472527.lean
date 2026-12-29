import Mathlib

namespace OMA.S_mo_472527

/-- 二维仿射环面簇的特征标幺半群，边射线由 (0,1) 和 (r,p) 张成。 -/
def cone (r : ℕ) (p : ℤ) : Set (ℤ × ℤ) :=
  {m | 0 ≤ m.1 ∧ p * m.1 ≤ (r : ℤ) * m.2}

/-- 在对偶格中交换两个坐标。环面点的赋值向量属于此集，当且仅当
所有正则单项式在该点的赋值均非负。 -/
def integral (r : ℕ) (p : ℤ) : Set (ℤ × ℤ) :=
  {v | ∀ m ∈ cone r p, 0 ≤ m.1 * v.2 + m.2 * v.1}

/-- 二维环面簇的局部对偶。首先判定何时两个元素可生成整个幺半群，
再识别对偶锥，最后给出非分歧局部格点和的精确收敛域及有理表达式。
以 -p 代替 p 即得到反方向。 -/
theorem main :
    ∀ (r : ℕ), 0 < r → ∀ (p : ℤ),
      ((∃ u ∈ cone r p, ∃ v ∈ cone r p, ∀ w ∈ cone r p,
          ∃ a b : ℕ, a • u + b • v = w) ↔ (r : ℤ) ∣ p) ∧
      integral r p = cone r (-p) ∧
      ∀ (x y : ℂ), x ≠ 0 → y ≠ 0 → ∀ z : ℂ,
        HasSum (fun v : integral r p ↦ x ^ v.val.1 * y ^ v.val.2) z ↔
          ‖x ^ r * y ^ (-p)‖ < 1 ∧ ‖y‖ < 1 ∧
          z = (∑ i : Fin r, x ^ i.val * y ^ (-(p * (i.val : ℤ) / (r : ℤ)))) /
            ((1 - x ^ r * y ^ (-p)) * (1 - y)) := by sorry

end OMA.S_mo_472527
