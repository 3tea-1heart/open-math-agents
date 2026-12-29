-- corrects: mo-4672
import Mathlib

/-!
# Sublevel sets of polynomials on the unit cube: is the number of components O(d)?

Source: https://mathoverflow.net/questions/4672
Credit: @yhay81

The source takes a real polynomial `p` of degree at most `d` in `n` variables with mean value zero on
the unit cube `Q = [0,1]^n`, sets `E_α = {x ∈ Q : |p(x)| ≤ α}` for `α > 0`, and asks for many
variables: can we say that the set `E_α` has `O(d)` connected components?

The theorem answers this question: no, in every dimension `n ≥ 2`, even when the constant may depend
on `n`. There is no `C` such that `E_α` has at most `C * d` components for all `d ≥ 1`, all such `p`
and all `α > 0`.

The former edition bounds the number of points where `|p| = a` for a polynomial in one variable. That
is the case `n = 1`, which the source itself calls easy, and not the question about many variables.

Conventions: the components are counted in `ℕ∞`, so an infinite number of them would count as
infinite. The case `d = 0` is left out, because there `p = 0` and `E_α = Q` has one component.

The idea is from the answer of Reid Barton (a sum of squares of one-variable polynomials, which is
small only near a grid) and from his comment below it (multiply by a linear function to get mean value
zero).

Not treated: the other question of the source, an estimate for the measure of the boundary of `E_α`
in terms of `α`, `d` and `n` when the `L^1` norm of `p` on `Q` is 1.
-/

namespace OMA.S_mo_4672_c2

/-- The unit cube `[0,1]^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The sublevel set `E_α = {x ∈ Q : |p(x)| ≤ α}`. -/
def sublevel {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (α : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ unitCube n ∧ |MvPolynomial.eval x p| ≤ α}

theorem main : ∀ n : ℕ, 2 ≤ n →
    ¬ ∃ C : ℕ, ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (α : ℝ),
      1 ≤ d → p.totalDegree ≤ d → ∫ x in unitCube n, MvPolynomial.eval x p = 0 → 0 < α →
        ENat.card (ConnectedComponents (sublevel p α)) ≤ (C * d : ℕ) := by
  sorry

end OMA.S_mo_4672_c2
