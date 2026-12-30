-- corrects: mo-311595
import Mathlib

/-!
# Minimum of an SDP over a Hurwitz matrix

Source: https://mathoverflow.net/questions/311595

The source conjectures that for every n and every Hurwitz matrix `A ∈ ℝ^{n×n}` (all eigenvalues
have negative real part) with `trace A = -1`,
  min { trace (A X) : X ∈ ℝ^{n×n}, X ⪰ 0, A X + X Aᵀ ⪯ 0, X - I/2 ⪯ 0 } = -1/2,
where ⪰ 0 and ⪯ 0 are the positive and negative semidefinite orders (so X is symmetric).
The catalogue reads the conjecture as stated for every n ≥ 2; the case n = 1 is immediate
(A = [-1], X = [1/2]), so the range of n does not matter.

The statement on main only checks the explicit 2 × 2 example given in the post.

Stated here without a `min`: -1/2 is a lower bound for `trace (A X)` on the feasible set, and it
is attained. The feasible set is closed and bounded (0 ⪯ X ⪯ I/2), so the minimum is attained
whenever the set is nonempty; if it were empty the attainment clause fails, so the statement is
not vacuously true.
-/

namespace OMA.S_mo_311595_c2

/-- `A` is Hurwitz: every complex root of its characteristic polynomial has negative real part. -/
def IsHurwitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0

/-- The feasible set: `X ⪰ 0`, `A X + X Aᵀ ⪯ 0` and `X - I/2 ⪯ 0`. -/
def Feasible {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ (-(A * X + X * A.transpose)).PosSemidef ∧
    ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    IsHurwitz A → A.trace = -1 →
    (∀ X : Matrix (Fin n) (Fin n) ℝ, Feasible A X → -1 / 2 ≤ (A * X).trace) ∧
    (∃ X : Matrix (Fin n) (Fin n) ℝ, Feasible A X ∧ (A * X).trace = -1 / 2) := by
  sorry

end OMA.S_mo_311595_c2
