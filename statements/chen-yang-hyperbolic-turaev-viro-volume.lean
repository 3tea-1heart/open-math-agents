import Mathlib

namespace OMA.S_chen_yang_hyperbolic_turaev_viro_volume

open Real

/-- 在 q = exp(2πi/r) 处取值的未归一化量子阶乘，因子为 q^k - q^(-k)。 -/
noncomputable def quantumFactorial (r n : ℕ) : ℂ :=
  let q := Complex.exp (↑(2 * π / (r : ℝ)) * Complex.I)
  ∏ k ∈ Finset.range n, (q ^ (k + 1) - (q ^ (k + 1))⁻¹)

/-- Lobachevsky 函数。 -/
noncomputable def lobachevsky (θ : ℝ) : ℝ :=
  -(∫ x in (0 : ℝ)..θ, log |2 * sin x|)

/-- 八字结补空间的 SO(3) 公式中的有限和，层级为 r = 2m+1。
取 Detcherry–Kalfagianni–Yang 的着色 Jones 平方和，代入 Habiro–Lê 展开。
量子维数已并入阶乘商，符号来自前 min(j,m-i) 对同号的正弦因子。 -/
noncomputable def figureEightSum (m : ℕ) : ℝ :=
  let r := 2 * m + 1
  (∑ i ∈ Finset.Icc 1 m, (∑ j ∈ Finset.range i,
    (-1 : ℝ) ^ min j (m - i) *
      (‖quantumFactorial r (i + j)‖ / ‖quantumFactorial r (i - j - 1)‖)) ^ 2) / r

open Filter Topology

/-- Chen–Yang 猜想在八字结补空间情形的解析部分。
证明显式和为正并给出其增长率，未形式化该和与拓扑不变量的等同及体积的几何计算。 -/
theorem main :
    (∀ m : ℕ, 0 < m → 0 < figureEightSum m) ∧
    Tendsto (fun m : ℕ => (2 * π / (↑(2 * m + 1 : ℕ) : ℝ)) * log (figureEightSum m))
      atTop (𝓝 (4 * lobachevsky (π / 6))) := by sorry

end OMA.S_chen_yang_hyperbolic_turaev_viro_volume
