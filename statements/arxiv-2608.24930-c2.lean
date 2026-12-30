-- corrects: arxiv-2608.24930
import Mathlib

open Filter
open scoped BigOperators

namespace OMA.S_arxiv_2608_24930_c2

noncomputable def upperEndpoint (C x : ℝ) : ℝ :=
  x + C * Real.sqrt x * (Real.log x) ^ 2

noncomputable def windowSum (C x : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
    (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ x ≤ (n : ℝ)),
    (n.minFac : ℝ) / (n : ℝ)

/-- The unconditional uniform bound `μ_C(x) = 4C + O_C(1)` for the least-prime-factor window sum
(arXiv:2608.24930 v2, abstract (iii) and Theorem 1.7, there proved only under Hypothesis 1.5),
with the positive lower bound that Theorem 1.7 states with it: "in particular `μ_C(x)` is bounded
between two positive constants depending on `C`. Consequently the question of Erdős and Graham has
an affirmative answer".

Correction (second reading): the previous version stated Conjecture 1.8, `μ_C(x) → 4C`, which is
stronger than the bounded error asked; its failure would not answer the question.
Correction (third reading): `|μ_C(x) - 4C| ≤ B` alone does not give `μ_C(x) ≫ 1` when `B ≥ 4C`,
so it would not answer the Erdős–Graham question that the bound is meant to settle. This version
states Theorem 1.7 as printed: for every `C > 0` there are `B`, `c > 0` and `X₀` with
`|μ_C(x) - 4C| ≤ B` and `c ≤ μ_C(x)` for all `x ≥ X₀` (`X₀` is needed for the lower bound: for
small `x` the window may hold no composite). Only `main` changed. -/
theorem main :
    ∀ C : ℝ, 0 < C → ∃ B c X₀ : ℝ, 0 < c ∧
      ∀ x : ℝ, X₀ ≤ x → |windowSum C x - 4 * C| ≤ B ∧ c ≤ windowSum C x := by
  sorry

end OMA.S_arxiv_2608_24930_c2
