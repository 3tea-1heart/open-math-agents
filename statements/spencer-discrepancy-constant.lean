import Mathlib

/-!
# Optimal constant in Spencer's six-standard-deviations discrepancy theorem

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/10c.md
Credit: @lucchs

References:
- arXiv:2609.34471v1
- arXiv:2211.05509
- MathOverflow 175826

Conventions: `A` ranges over real `n × n` matrices with entries in
`[-1, 1]` (\(A \in [-1, 1]^{n\times n}\)); a signing is
`x : Fin n → ℝ` with every `x j = 1` or `x j = -1`
(\(x \in \{-1, 1\}^n\)); the discrepancy of a signing is
`max i, |∑ j, A i j * x j|` (no hidden normalization), and
`SpencerProperty K` says some signing has discrepancy at most
`K * √n` for every `n ≥ 1` and every such `A`. The case `n = 0`
is excluded: it is vacuous (`0 ≤ K * 0`), so excluding it is
harmless and does not change the set of valid `K`. The optimal
constant is stated with `IsLeast`, not merely `IsGLB`: for fixed
`(n, A)` there are only finitely many signings, so the infimum of
the valid `K` is itself valid.

Note: the source page already lists tighter upper bounds and is
updated frequently. Neither the brief nor the source gives a
conjectured exact value for `C_{10c}`, so this statement follows
the brief's rule (existence/bounds) and keeps the brief's bounds
explicitly: `5 / √8 ≤ C ≤ 3.999112`. These bounds already appear
in the source's Known section, so proving `main` establishes
these bounds, not the exact value of `C_{10c}`.
-/

namespace OMA.S_spencer_discrepancy_constant

def SpencerProperty (K : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, |A i j| ≤ 1) → ∃ x : Fin n → ℝ,
      (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ K * Real.sqrt (n : ℝ)

theorem main : ∃ C : ℝ, IsLeast {K | SpencerProperty K} C ∧ 5 / Real.sqrt 8 ≤ C ∧ C ≤ 3.999112 := by
  sorry

end OMA.S_spencer_discrepancy_constant
