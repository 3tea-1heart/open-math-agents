import Mathlib

namespace OMA.S_mo_77413

open CongruenceSubgroup

/-- 权 2 模符号算法中，施加关系前的 Manin 符号数为 Γ₀(N) 的指数。
给出每单位水平的符号数，并比较固定 N 时引入两个不同的新素因子：
较大的素因子使总数增加，但使每单位水平的符号数减少。 -/
theorem main :
    ∀ N : ℕ, N ≠ 0 →
      ((Gamma0 N).index : ℚ) / N = ∏ r ∈ N.primeFactors, (1 + 1 / (r : ℚ)) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p < q → ¬ p ∣ N → ¬ q ∣ N →
        (Gamma0 (p * N)).index < (Gamma0 (q * N)).index ∧
        ((Gamma0 (q * N)).index : ℚ) / (q * N : ℚ) <
          ((Gamma0 (p * N)).index : ℚ) / (p * N : ℚ) := by sorry

end OMA.S_mo_77413
