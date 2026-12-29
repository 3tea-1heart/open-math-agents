-- corrects: mo-275818
import Mathlib

/-!
# Is the bound tr(U Vᵀ) ≥ 1/2 sharp for diagonally dominant matrices?

Source: https://mathoverflow.net/questions/275818 (asked by Astor)
Credit: @yhay81

The source takes a nonsymmetric diagonally dominant real `n × n` matrix `A` with positive diagonal
and negative off-diagonal entries and a singular value decomposition `A = U Σ Vᵀ`. It states that
the columns satisfy `uᵢ ⬝ vᵢ > 0`, derives `tr(U Vᵀ) ≥ 1/2`, and asks whether this bound is sharp.
The answer stated here is no, for every `n ≥ 2`: under these conditions the bound holds, but every
trace is larger than `1/√2`, so `1/2` is not the greatest lower bound.

Conventions. Dominance is weak dominance of the rows; the lower bound `1/√2` therefore also holds
for strictly dominant matrices. There is no nonsymmetric matrix of order one, hence `n ≥ 2`. The
order of the singular values is not prescribed. The relation `uᵢ ⬝ vᵢ > 0` is part of the
definition of `traces`, because the source uses it in its derivation, and its reason
`vᵢᵀ A vᵢ > 0` can fail when only the rows are dominant: for `A = !![1, -1/2; -9, 10]` and
`v = (3, 1)` the value is `-19/2`. The last clause of the theorem shows that the relation is
automatic for every nonzero singular value when the columns are dominant as well. Traces of
row dominant matrices that violate the relation are not treated.

The former edition refuted the bound with a singular matrix of order two whose null singular vector
was reversed, against `uᵢ ⬝ vᵢ > 0`, and otherwise treated only nonsingular matrices of order two.

The proof follows the derivation in the source; the factor `2` there becomes `√2`, because a row `r`
with dominant diagonal entry `rᵢ` satisfies `‖r‖₂ ≤ √2 rᵢ`. The exact infimum for each `n`, and the remark in the source that
experiments suggest a bound depending on the rank of `A`, are not treated.
-/

namespace OMA.S_mo_275818_c2

open Matrix Finset

/-- Nonsymmetric, positive diagonal, negative off-diagonal entries, (weakly) dominant rows. -/
def Admissible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ¬ A.IsSymm ∧ (∀ i, 0 < A i i) ∧ (∀ i j, i ≠ j → A i j < 0) ∧
    ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ A i i

/-- `A = U Σ Vᵀ` with `U`, `V` orthogonal and `Σ` diagonal with nonnegative entries `σ`. -/
def IsSVD {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ) : Prop :=
  U ∈ orthogonalGroup (Fin n) ℝ ∧ V ∈ orthogonalGroup (Fin n) ℝ ∧ (∀ i, 0 ≤ σ i) ∧
    A = U * diagonal σ * Vᵀ

/-- The values `tr(U Vᵀ)` over all admissible matrices of order `n` and all their singular value
decompositions with `uᵢ ⬝ vᵢ > 0` for all `i`; here `uᵢ = U.col i` and `vᵢ = V.col i`. -/
def traces (n : ℕ) : Set ℝ :=
  {t | ∃ (A U V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ), Admissible A ∧ IsSVD A U V σ ∧
    (∀ i, 0 < U.col i ⬝ᵥ V.col i) ∧ t = (U * Vᵀ).trace}

theorem main : ∀ n : ℕ, 2 ≤ n →
    (traces n).Nonempty ∧
    (1 / 2 : ℝ) ∈ lowerBounds (traces n) ∧
    ¬ IsGLB (traces n) (1 / 2) ∧
    (∀ t ∈ traces n, 1 / √2 < t) ∧
    (∀ (A U V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ), Admissible A →
      (∀ j, ∑ i ∈ univ.erase j, |A i j| ≤ A j j) → IsSVD A U V σ →
      ∀ i, 0 < σ i → 0 < U.col i ⬝ᵥ V.col i) := by
  sorry

end OMA.S_mo_275818_c2
