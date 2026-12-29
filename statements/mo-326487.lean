import Mathlib

namespace OMA.S_mo_326487

/-- 不经过尖点 [0:0:1] 的二次曲线，将 z² 的系数归一为 1。 -/
structure Conic where
  xx : ℂ
  xy : ℂ
  yy : ℂ
  xz : ℂ
  yz : ℂ

/-- 沿尖点三次曲线 x²z = y³ 的参数 [1:t:t³] 拉回二次式。 -/
noncomputable def onCubic (q : Conic) : Polynomial ℂ :=
  open Polynomial in
  C q.xx + C q.xy * X + C q.yy * X^2 + C q.xz * X^3 + C q.yz * X^4 + X^6

noncomputable def osculating (a : ℂ) : Conic :=
  ⟨-5*a^6, 24*a^5, -45*a^4, 40*a^3, -15*a^2⟩

abbrev P := MvPolynomial (Fin 4) ℂ

/- 在 [1:b:b³] 处爆破。坐标 (x,u,v,w) 对应 [x:bx+uw:b³x+vw]，
   w = 0 为例外曲线。代入两个方程并各除去一个 w 得到以下严格变换。 -/
noncomputable def strictCubic (b : ℂ) : P :=
  open MvPolynomial in
  X 0 ^ 2 * (X 2 - 3 * C b ^ 2 * X 1) -
    3 * C b * X 0 * X 1 ^ 2 * X 3 - X 1 ^ 3 * X 3 ^ 2

noncomputable def strictConic (q : Conic) (b : ℂ) : P :=
  open MvPolynomial in
  X 0 * ((C q.xy + 2 * C q.yy * C b + C q.yz * C b ^ 3) * X 1 +
    (C q.xz + C q.yz * C b + 2 * C b ^ 3) * X 2) +
    X 3 * (C q.yy * X 1 ^ 2 + C q.yz * X 1 * X 2 + X 2 ^ 2)

/-- 爆破的齐次坐标有两个缩放参数。 -/
noncomputable def rescale (s : ℂ × ℂ) (p : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![s.1 * s.2 * p 0, s.1 * p 1, s.1 * p 2, s.2 * p 3]

/-- 去掉两个严格变换后，将其方程的值同时归一为 1。 -/
noncomputable def surfaceIdeal (q : Conic) (b : ℂ) : Ideal P :=
  Ideal.span {strictCubic b - 1, strictConic q b - 1}

open Polynomial

/-- Ramanujam 构造的一个分类特例。五重接触唯一决定二次曲线和剩余交点。
    补集的每个轨道有唯一的归一化，所得仿射模型的复坐标环与接触点无关。 -/
theorem main :
    ∀ a : ℂ, a ≠ 0 →
      (∀ q : Conic, (X - C a)^5 ∣ onCubic q ↔ q = osculating a) ∧
      onCubic (osculating a) = (X - C a)^5 * (X - C (-5*a)) ∧
      (∀ p : Fin 4 → ℂ,
        MvPolynomial.eval p (strictCubic (-5*a)) ≠ 0 →
        MvPolynomial.eval p (strictConic (osculating a) (-5*a)) ≠ 0 →
        ∃! s : ℂ × ℂ,
          MvPolynomial.eval (rescale s p) (strictCubic (-5*a)) = 1 ∧
          MvPolynomial.eval (rescale s p) (strictConic (osculating a) (-5*a)) = 1) ∧
      Nonempty ((P ⧸ surfaceIdeal (osculating a) (-5*a)) ≃ₐ[ℂ]
        (P ⧸ surfaceIdeal (osculating 1) (-5))) := by sorry

end OMA.S_mo_326487
