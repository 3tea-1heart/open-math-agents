import FormalConjectures.Paper.RiemannHypothesisEquivalents

-- Reduction RiemannHypothesis.robin_criterion_rhs.R3 of Robin's inequality
-- Credit: @laurilehtinen
/-!
Splits Robin's unconditional inequality into:
- `H1`: the Riemann Hypothesis (`RiemannHypothesis`).
- `H2`: the forward direction of Robin's criterion (adapted from merged `proofs/RiemannHypothesis.robin_criterion.lean` by @GusEllerm).
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R3

open Real
open scoped ArithmeticFunction.sigma

def H1 : Prop := RiemannHypothesis

def H2 : Prop :=
  RiemannHypothesis → ∀ n : ℕ, n > 5040 →
    σ 1 n < exp eulerMascheroniConstant * n * log (log n)

theorem main : H1 → H2 → type_of% @RiemannHypothesis.robin_criterion_rhs := by
  intro h1 h2 n hn
  exact h2 h1 n hn

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R3
