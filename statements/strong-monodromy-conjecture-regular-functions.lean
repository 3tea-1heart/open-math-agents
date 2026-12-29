import Mathlib

/-!
单项式情形的强单值猜想。
原题 https://lefttosolve.com/p/strong-monodromy-conjecture-regular-functions

在复仿射空间上取 f = x^m，各个 mᵢ 均为正。坐标超平面已成正规交叉，
恒等消解给出 νᵢ = 1、Nᵢ = mᵢ。原点以外的各层都含有 ℂˣ 因子，
Euler 特征数为零，因此 zeta 函数仅余原点的贡献。
-/

namespace OMA.S_strong_monodromy_conjecture_regular_functions

open Polynomial

/-- 按给定的坐标序列迭代偏导，最左侧的偏导最后作用。 -/
noncomputable def partials {d : ℕ} :
    List (Fin d) → MvPowerSeries (Fin d) ℂ → MvPowerSeries (Fin d) ℂ
  | [], g => g
  | i :: w, g => MvPowerSeries.pderiv ℂ i (partials w g)

/-- 原点处的 Bernstein 方程，使用所有非负整数次幂来检验同一个算子。
每一项为 cⱼ(s) aⱼ(x) ∂^{wⱼ}，允许 aⱼ 是任意形式幂级数。
局部正则或解析系数可取 Taylor 展开。 -/
def BernsteinEq {d : ℕ} (m : Fin d →₀ ℕ) (q : ℂ[X]) : Prop :=
  let f := MvPowerSeries.monomial m (1 : ℂ)
  ∃ (r : ℕ) (c : Fin r → ℂ[X]) (a : Fin r → MvPowerSeries (Fin d) ℂ)
    (w : Fin r → List (Fin d)), ∀ k : ℕ,
    q.eval (k : ℂ) • f ^ k =
      ∑ j, (c j).eval (k : ℂ) • (a j * partials (w j) (f ^ (k + 1)))

/-- 坐标超平面消解给出的拓扑 zeta 函数。 -/
noncomputable def topZeta {d : ℕ} (m : Fin d →₀ ℕ) : RatFunc ℂ :=
  1 / algebraMap ℂ[X] (RatFunc ℂ) (∏ i, ((m i : ℂ[X]) * X + 1))

/-- 计算原点处 Bernstein 理想的首一生成元，并证明 zeta 函数的既约分母
整除它。因此每个极点都是该生成元的根，根的重数至少为极点的阶数。 -/
theorem main :
    ∀ (n : ℕ) (m : Fin (n + 1) →₀ ℕ), (∀ i, 0 < m i) →
    let b := normalize (∏ i, ∏ j ∈ Finset.range (m i),
      ((m i : ℂ[X]) * (X + 1) - (j : ℂ[X])))
    b.Monic ∧ (∀ q : ℂ[X], BernsteinEq m q ↔ b ∣ q) ∧
      (topZeta m).denom ∣ b ∧
      ∀ s : ℂ, (topZeta m).denom.IsRoot s → b.IsRoot s := by sorry

end OMA.S_strong_monodromy_conjecture_regular_functions
