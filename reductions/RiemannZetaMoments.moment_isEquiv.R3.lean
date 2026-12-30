import FormalConjectures.Paper.RiemannZetaMoments

-- Reduction RiemannZetaMoments.moment_isEquiv.R3 of Moments of the Riemann zeta function on the critical line — moment isEquiv
-- Credit: @adavidzh

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R3
open RiemannZetaMoments
open Complex Filter Real
open scoped Asymptotics Nat

/-- Even residues. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → ∃ c > (0 : ℝ),
    moment k ~[atTop] fun T ↦ c * T.log ^ (k ^ 2)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → ∃ c > (0 : ℝ),
    moment k ~[atTop] fun T ↦ c * T.log ^ (k ^ 2)

theorem main : H1 → H2 →
    type_of% @RiemannZetaMoments.moment_isEquiv := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_RiemannZetaMoments_moment_isEquiv_R3
