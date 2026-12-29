import Mathlib

namespace OMA.S_mo_511644

open Polynomial Function

/-- 在 U₄ 的旗标中固定中间的二维空间。直线和超平面各由一条射影直线参数化，
其中 `none` 表示无穷远点。这是 w = s₁s₃ 对应的光滑 Schubert 纤维。 -/
abbrev FlagFiber (K : Type) := Option K × Option K

def linePow {K : Type} [Field K] (m : ℕ) (x : Option K) : Option K :=
  x.map (fun a => a ^ m)

/-- 在互为对偶的坐标中，酉群的有理点条件交换两个因子并取 q 次幂。
此处用算术 Frobenius 计算固定点，它与其逆有相同的固定点。 -/
def flagFrob {K : Type} [Field K] (q : ℕ) (x : FlagFiber K) : FlagFiber K :=
  (linePow q x.2, linePow q x.1)

/-- 在 r 次扩域的有理旗标上对中间旗标求和。 -/
noncomputable def flagConv {K : Type} [Field K] (q r : ℕ)
    (a b : FlagFiber K → FlagFiber K → ℚ) (x y : FlagFiber K) : ℚ :=
  ∑ᶠ z : fixedPoints ((flagFrob (K := K) q)^[r]), a x z.val * b z.val y

open Classical in
/-- U₄ 的迹函数障碍。纤维上 Frobenius 固定的两个指标为 e 和 s₁s₃，
对应对角核与常数核。常数核的自卷积随扩域次数的奇偶性变化。
即使清除公共分母 D，也不能统一写成这两个核的有理函数线性组合。
这尤其排除了由有限个移位和整数 Tate 扭转给出的 Laurent 多项式系数。 -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p] (d : ℕ),
      p.Prime → 0 < d →
      let q := p ^ d
      let c := fun r => flagConv (K := K) q r (fun _ _ => 1) (fun _ _ => 1)
      (∀ r : ℕ, 0 < r → ∀ x y : FlagFiber K,
        c r x y = if Even r then ((q : ℚ) ^ r + 1) ^ 2 else ((q : ℚ) ^ r) ^ 2 + 1) ∧
      ¬ ∃ D A B : ℚ[X], D ≠ 0 ∧ ∀ r : ℕ, 0 < r →
        ∀ x y : FlagFiber K, (flagFrob q)^[r] x = x → (flagFrob q)^[r] y = y →
          let t := (q : ℚ) ^ r
          D.eval t * c r x y = (if x = y then A.eval t else 0) + B.eval t := by sorry

end OMA.S_mo_511644
