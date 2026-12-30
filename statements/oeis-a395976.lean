import Mathlib

namespace OMA.S_oeis_a395976

open Filter Real
open scoped Nat Topology Asymptotics

/-- I₀(2z) 渐近展开的系数 bₙ = (1/2)ₙ² / (4ⁿ n!)。 -/
noncomputable def bessel (n : ℕ) : ℝ :=
  ((2 * n)! : ℝ) ^ 2 / (64 ^ n * (n ! : ℝ) ^ 3)

/-- 两个形式幂级数乘积的系数。 -/
noncomputable def cauchy (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

/-- A395976(n) / A395977(n) 猜想中的渐近主项。 -/
noncomputable def leading (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((n : ℝ) - 1 / 2) /
    (√π * (2 : ℝ) ^ (2 * (n : ℝ) - 3 / 2) * exp ((n : ℝ) - 2))

/-- Bessel 平方系数的渐近式，以及乘上 Stirling 修正级数后的传递定理。
在 A336293 的鞍点展开中，s 对应 Stirling 因子的平方，E 对应内层鞍点和。 -/
theorem main :
    (fun n => exp 2 * cauchy bessel bessel n) ~[atTop] leading ∧
    ∀ (s E : ℕ → ℝ) (A : ℝ), s 0 = 1 →
      (∀ n, |s n| ≤ A ^ n * √(n ! : ℝ)) →
      Tendsto (fun n => E n / cauchy bessel bessel n) atTop (𝓝 (exp 2)) →
      cauchy s E ~[atTop] leading := by sorry

end OMA.S_oeis_a395976
