import Mathlib

namespace OMA.S_mo_233461

open MvPolynomial

abbrev W := Equiv.Perm (Fin 3)
abbrev P := MvPolynomial (Fin 3) ℤ

noncomputable section

/-- 完全旗簇 Fl₃ 的 Borel 表示中，三个初等对称多项式生成的理想。 -/
def relations : Ideal P :=
  let x : P := X 0
  let y : P := X 1
  let z : P := X 2
  Ideal.span {x + y + z, x * y + (x + y) * z, x * y * z}

abbrev Flag := P ⧸ relations

/-- 按排列首尾两项选取标准 Schubert 多项式的剩余类，排列从 0 编号。 -/
def schubert (w : W) : Flag :=
  let x := Ideal.Quotient.mk relations (X 0)
  let y := Ideal.Quotient.mk relations (X 1)
  match w 0, w 2 with
  | 0, 2 => 1
  | 0, _ => x + y
  | 1, 2 => x
  | 1, _ => x * y
  | 2, 1 => x ^ 2
  | 2, _ => x ^ 2 * y

end

/-- 用两个除子类 x 和 x+y 表示各 Schubert 类时选取的指数对。 -/
def weight (w : W) : ℕ × ℕ :=
  match w 0, w 2 with
  | 0, 2 => (0, 0)
  | 0, _ => (0, 1)
  | 1, 2 => (1, 0)
  | 1, _ => (0, 2)
  | 2, 1 => (2, 0)
  | 2, _ => (2, 1)

/-- Fl₃ 的全部结构常数。把 u、v 和 w₀w 的指数相加，
恰在得到 (2,1) 或 (1,2) 时系数为 1，其余情形为 0。 -/
theorem main :
    ∃ B : Module.Basis W ℤ Flag, (∀ w, B w = schubert w) ∧
      ∀ u v w : W, B.repr (schubert u * schubert v) w =
        let d := weight u + weight v + weight (Equiv.swap 0 2 * w)
        if d = (2, 1) ∨ d = (1, 2) then (1 : ℤ) else 0 := by sorry

end OMA.S_mo_233461
