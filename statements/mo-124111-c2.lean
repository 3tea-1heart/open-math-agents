-- corrects: mo-124111
import Mathlib

/-!
# How often can a monic polynomial be small on [-1, 1]?

Source: https://mathoverflow.net/questions/124111
Credit: @yhay81

The question (Navin Goyal): let `p` run over the monic real polynomials of degree `n`, let
`0 <= eps <= 2^(1-n)`, and let `x` be uniformly distributed on `[-1, 1]`. What is
`sup_p Pr[|p(x)| <= eps]` as a function of `eps` and `n`?

The statement: for every `n >= 1` and every such `eps`, the supremum is
`2^(1 - 1/n) * eps^(1/n)`, and it is attained (`IsGreatest`). The source adds that a good upper
bound would also be useful; the exact value contains one.

The former edition stated only the lower bound `2^(1-n)` for the maximum of `|p|` on `[-1, 1]`,
which the source quotes as known, and only for `n = 1, 2, 3`; the probability did not occur in it.

Conventions: `volume[|Set.Icc (-1) 1]` is Lebesgue measure conditioned on `[-1, 1]`, the uniform
distribution. `n >= 1` is the range in which the source quotes the theorem on the maximum of `|p|`.
The powers with exponents `1 - 1/n` and `1/n` are real powers; for `eps = 0` the value is `0`.

The value is half of the length `2^(2 - 1/n) * eps^(1/n)` that Noam D. Elkies obtains in a comment
from a rescaled Chebyshev polynomial. In a further comment he says it might be natural to conjecture
that the Chebyshev polynomial maximizes the size of `{x : |p(x)| <= 1}` on the whole real line,
which would make this length optimal, and asks whether that is a known theorem. That statement on
the real line is not formalized here. The upper bound is a case of Polya's inequality; its proof
applies Lagrange interpolation at points of `{x : |p(x)| <= eps}` spread out like Chebyshev nodes.
-/

namespace OMA.S_mo_124111_c2

open MeasureTheory ProbabilityTheory

/-- `Pr[|p(x)| <= eps]` for `x` uniformly distributed on `[-1, 1]`. -/
noncomputable def probSmall (p : Polynomial ℝ) (ε : ℝ) : ℝ :=
  (volume[|Set.Icc (-1 : ℝ) 1]).real {x : ℝ | |p.eval x| ≤ ε}

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 ≤ ε → ε ≤ (2 : ℝ) ^ (1 - (n : ℝ)) →
    IsGreatest {q : ℝ | ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = n ∧ q = probSmall p ε}
      ((2 : ℝ) ^ (1 - 1 / (n : ℝ)) * ε ^ (1 / (n : ℝ))) := by
  sorry

end OMA.S_mo_124111_c2
