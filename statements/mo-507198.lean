import Mathlib

namespace OMA.S_mo_507198

/-- 当 K = ℚ 时，对所有不小于 2 的偶数 k，给出 ζ(1-k) 的既约分母。 -/
theorem main :
    ∀ k : ℕ, 2 ≤ k → Even k →
      ∃ q : ℚ, riemannZeta (1 - (k : ℂ)) = (q : ℂ) ∧
        q.den = ∏ p ∈ Finset.range (k + 2) with p.Prime ∧ p - 1 ∣ k,
          p ^ (k.factorization p + 1) := by sorry

end OMA.S_mo_507198
