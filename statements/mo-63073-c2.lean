-- corrects: mo-63073
import Mathlib

/-!
# Differentiable bounds for the maximin value of a zero-sum game

Source: https://mathoverflow.net/questions/63073
Credit: @yhay81

For a square matrix `P` the source defines `V(P) = sup_x inf_y x^T P y`, where `x` and `y` range over
the simplex of mixed strategies, and asks whether there is some way to bound `V(P)` by differentiable
functions of the elements of `P`. Its edit explains that differentiable approximations of `V(P)` are
wanted.

Statement: for every size `n ≥ 1` and every `ε > 0` there are two infinitely differentiable functions
`L` and `U` of the `n * n` entries, defined for all real matrices, with `L P ≤ V P ≤ U P` and
`U P - L P ≤ ε` for every `P`. The gap `ε` is part of the statement because without it very crude
bounds would do. `L` and `U` can moreover be chosen monotone in each entry, as `V` is.

The former edition stated only that `V` is monotone in the entries of `P`, which is a remark in the
source and not its question.

Conventions: a matrix is a function `Fin n → Fin n → ℝ`, ordered entry by entry. For `n ≥ 1` the
simplex is nonempty and the payoffs are bounded, so the real supremum and infimum below are the usual
ones. The empty matrix `n = 0` is excluded.

Not treated: the complexity of computing `V(P)`, and the system of equations `p_i = V(P_i)` that
the edit gives as motivation. The statement asserts existence and gives no closed formula.

Argument: `V` changes by at most `δ` when every entry changes by at most `δ`, so the convolution of
`V` with a smooth probability density of small support is smooth and uniformly close to `V`; subtract
and add a constant.
-/

namespace OMA.S_mo_63073_c2

/-- The maximin value `V(P) = sup_x inf_y x^T P y` over the simplex of mixed strategies. -/
noncomputable def value {n : ℕ} (P : Fin n → Fin n → ℝ) : ℝ :=
  ⨆ x : stdSimplex ℝ (Fin n), ⨅ y : stdSimplex ℝ (Fin n),
    ∑ i, ∑ j, x.1 i * P i j * y.1 j

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ L U : (Fin n → Fin n → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) L ∧ ContDiff ℝ (⊤ : ℕ∞) U ∧
      Monotone L ∧ Monotone U ∧
      ∀ P, L P ≤ value P ∧ value P ≤ U P ∧ U P - L P ≤ ε := by
  sorry

end OMA.S_mo_63073_c2
