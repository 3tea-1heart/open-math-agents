import FormalConjectures.Wikipedia.RudinsConjecture

/-!
用指数为 5/4 的整数 abc 估计控制等差数列中的平方项数。
第一步证明该指数下的例外集有限。第二步通过平方和的不同表示给出一致上界。
-/

namespace OMA.R_RudinsConjecture_rudins_conjecture_R2

open RudinsConjecture

/-- 指数 5/4 对应的例外集有限。 -/
def H1 : Prop :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧ (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1/4 : ℝ)) < c}.Finite

/-- 该有限性蕴含对所有首项及正公差的一致平方根界。 -/
def H2 : Prop :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧ (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1/4 : ℝ)) < c}.Finite →
    ∃ C : ℝ, ∀ N : ℕ, (Qmax N : ℝ) ≤ C * Real.sqrt N

theorem main : H1 → H2 → type_of% @RudinsConjecture.rudins_conjecture := by
  intro finite count
  obtain ⟨C, bound⟩ := count finite
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall ?_)
  intro N
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (Qmax N)),
    Real.norm_of_nonneg (Real.sqrt_nonneg (N : ℝ))] using bound N

end OMA.R_RudinsConjecture_rudins_conjecture_R2
